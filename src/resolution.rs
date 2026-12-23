//! A resolution of BP_* over BP_*BP, one internal degree after the other.
//!
//! W_s = L⊗X_s has the basis l^E x. A map of cofree comodules is given by its values delta_y(t^E x), y a
//! generator of the target, x one of the source, and on primitives by the additive map
//!     d(l^E x) = sum_y delta_y(eta_R(l)^E x) y,   W_{s-1} -> W_s,
//! and dd = 0 for one if and only if for the other (README, section 2). In degree t the terms with F = 1 in
//! eta_R(l)^E = t^E + sum c l^F t^G contribute delta_y(t^E x); all others are values from lower degrees.
//! So for each y one linear equation is solved, over the integers modulo p^R:
//!     d_{s-1} (N_y + delta_y) = 0,  N_y known, delta_y with values in A.
use crate::{
    mono::{add, length, Monos},
    ring::{Poly, Ring, Term},
};

/// A dense matrix, by rows.
#[derive(Clone, Default)]
pub struct Matrix {
    pub rows: usize,
    pub cols: usize,
    pub a: Vec<u64>,
}

impl Matrix {
    pub fn new(rows: usize, cols: usize) -> Self {
        Self { rows, cols, a: vec![0; rows * cols] }
    }
    pub fn row(&self, i: usize) -> &[u64] {
        &self.a[i * self.cols..(i + 1) * self.cols]
    }
    pub fn times(&self, ring: Ring, b: &Matrix) -> Matrix {
        assert_eq!(self.cols, b.rows);
        let mut c = Matrix::new(self.rows, b.cols);
        let mut sum = vec![0u128; b.cols];
        for i in 0..self.rows {
            sum.fill(0);
            for (j, &x) in self.row(i).iter().enumerate() {
                if x != 0 {
                    for (z, &y) in sum.iter_mut().zip(b.row(j)) {
                        *z += x as u128 * y as u128;
                    }
                }
            }
            for (z, s) in c.a[i * b.cols..(i + 1) * b.cols].iter_mut().zip(&sum) {
                *z = (s % ring.m as u128) as u64;
            }
        }
        c
    }
}

/// a - c b
pub fn subtract(ring: Ring, a: &mut [u64], c: u64, b: &[u64]) {
    if c == 0 {
        return;
    }
    let c = ring.neg(c);
    for (x, &y) in a.iter_mut().zip(b) {
        if y != 0 {
            *x = ((*x as u128 + c as u128 * y as u128) % ring.m as u128) as u64;
        }
    }
}

/// The image of d_s in degree t, a direct summand: a basis with 1 in the column pivots[i] and 0 in the others.
#[derive(Default)]
struct Image {
    pivots: Vec<usize>,
    /// The columns that are no pivots.
    free: Vec<usize>,
    /// Row i: the entries in the columns `free`.
    rest: Matrix,
}

pub struct Resolution {
    pub top: usize,
    /// By s: the degrees of the generators, ascending.
    pub gens: Vec<Vec<usize>>,
    /// By s and t: d: W_{s-1} -> W_s, in the bases l^E x (s = 0: empty).
    pub d: Vec<Vec<Matrix>>,
}

impl Resolution {
    /// The position in W_s, degree t, at which each generator starts, and the dimension.
    pub fn offsets(&self, monos: &Monos, s: usize, t: usize) -> (Vec<usize>, usize) {
        offsets(monos, &self.gens[s], t)
    }

    pub fn new(ring: Ring, monos: &Monos, unit: &[Vec<Vec<Term>>], to_q: &[Vec<Poly>], top: usize) -> Self {
        // Ext^s starts in degree about sp/2; the assertion below checks that this is enough.
        let last = 2 * top / ring.p as usize + 3;
        let mut gens = vec![Vec::new(); last + 1];
        gens[0].push(0);
        let mut d: Vec<Vec<Matrix>> = vec![Vec::new(); last + 1];
        // By s, generator and degree t (from that of the generator on): delta_y on W_{s-1}.
        let mut delta: Vec<Vec<Vec<Matrix>>> = (0..=last).map(|_| Vec::new()).collect();
        for m in &mut d {
            m.push(Matrix::default());
        }
        for t in 1..=top {
            let mut image = Image { free: (0..monos.count(t)).collect(), ..Default::default() };
            d[0].push(Matrix::default());
            for s in 1..=last {
                let (source, height) = offsets(monos, &gens[s - 1], t);
                let mut columns = Vec::new();
                for (y, &g) in gens[s].iter().enumerate() {
                    let known = lower_terms(ring, monos, unit, &gens[s - 1], &delta[s][y], g, t, &source, height);
                    let (full, new) = correct(ring, monos, to_q, &image, known, t - g);
                    delta[s][y].push(new);
                    columns.push(full);
                }
                // The rows `free` are a basis of W_{s-1} modulo the image of d_{s-1}, on which d_s is injective.
                let width: usize = columns.iter().map(|c| c.cols).sum();
                let mut rows: Vec<Vec<u64>> = image
                    .free
                    .iter()
                    .map(|&n| columns.iter().flat_map(|c| c.row(n).iter().copied()).collect())
                    .collect();
                let mut pivots: Vec<usize> = Vec::new();
                let mut new = 0;
                for i in 0..rows.len() {
                    let (done, rest) = rows.split_at_mut(i);
                    let row = &mut rest[0];
                    row.resize(width + new, 0);
                    for (b, &c) in done.iter().zip(&pivots) {
                        let x = row[c];
                        subtract(ring, row, x, b);
                    }
                    let c = match row.iter().position(|x| x % ring.p != 0) {
                        Some(c) => c,
                        None => {
                            // A new generator: the functional 1 on this row, 0 on the others of `free`.
                            let mut f = Matrix::new(height, 1);
                            f.a[image.free[i]] = 1;
                            for (j, &c) in image.pivots.iter().enumerate() {
                                f.a[c] = ring.neg(image.rest.row(j)[i]);
                            }
                            gens[s].push(t);
                            columns.push(f.clone());
                            delta[s].push(vec![f]);
                            new += 1;
                            row.push(1);
                            width + new - 1
                        }
                    };
                    let inverse = ring.inv(row[c]);
                    for x in row.iter_mut() {
                        *x = ring.mul(*x, inverse);
                    }
                    pivots.push(c);
                }
                for row in &mut rows {
                    row.resize(width + new, 0);
                }
                for i in (0..rows.len()).rev() {
                    let (above, rest) = rows.split_at_mut(i);
                    for a in above {
                        let x = a[pivots[i]];
                        subtract(ring, a, x, &rest[0]);
                    }
                }
                let mut full = Matrix::new(height, width + new);
                let mut at = 0;
                for c in &columns {
                    for i in 0..height {
                        full.a[i * full.cols + at..][..c.cols].copy_from_slice(c.row(i));
                    }
                    at += c.cols;
                }
                if s > 1 {
                    let zero = d[s - 1][t].times(ring, &full);
                    assert!(zero.a.iter().all(|&x| x == 0), "dd is not 0 for s = {s}, t = {t}");
                }
                let mut is_pivot = vec![false; width + new];
                pivots.iter().for_each(|&c| is_pivot[c] = true);
                let free: Vec<usize> = (0..width + new).filter(|&c| !is_pivot[c]).collect();
                let mut rest = Matrix::new(rows.len(), free.len());
                for (i, r) in rows.iter().enumerate() {
                    for (j, &c) in free.iter().enumerate() {
                        rest.a[i * free.len() + j] = r[c];
                    }
                }
                image = Image { pivots, free, rest };
                d[s].push(full);
            }
            assert!(gens[last].is_empty() && image.free.is_empty(), "the resolution is longer than {last}");
        }
        Self { top, gens, d }
    }
}

fn offsets(monos: &Monos, gens: &[usize], t: usize) -> (Vec<usize>, usize) {
    let mut n = 0;
    let list = gens
        .iter()
        .take_while(|&&g| g <= t)
        .map(|&g| {
            n += monos.count(t - g);
            n - monos.count(t - g)
        })
        .collect();
    (list, n)
}

/// The part of d_y that comes from the values of delta_y in degrees below t.
#[allow(clippy::too_many_arguments)]
fn lower_terms(
    ring: Ring, monos: &Monos, unit: &[Vec<Vec<Term>>], source: &[usize], delta: &[Matrix], g: usize, t: usize,
    start: &[usize], height: usize,
) -> Matrix {
    let width = monos.count(t - g);
    let mut out = Matrix::new(height, width);
    let mut sum = vec![0u128; width];
    let starts: Vec<Vec<usize>> = (g..t).map(|u| offsets(monos, source, u).0).collect();
    for (x, &at) in start.iter().enumerate() {
        let e_degree = t - source[x];
        for e in 0..monos.count(e_degree) {
            sum.fill(0);
            for term in &unit[e_degree][e] {
                if t - term.f_degree < g {
                    break; // sorted by the degree of F
                }
                let u = t - term.f_degree;
                let values = &delta[u - g];
                let f = &monos.list[term.f_degree][term.f];
                for (h, &v) in values.row(starts[u - g][x] + term.g).iter().enumerate() {
                    if v != 0 {
                        let k = monos.find(t - g, &add(f, &monos.list[u - g][h]));
                        sum[k] += term.c as u128 * v as u128;
                    }
                }
            }
            for (z, v) in out.a[(at + e) * width..].iter_mut().zip(&sum) {
                *z = (v % ring.m as u128) as u64;
            }
        }
    }
    out
}

/// Solves d_{s-1}(N + delta) = 0 with delta = 0 on the rows `free`. Returns N + delta and delta.
fn correct(ring: Ring, monos: &Monos, to_q: &[Vec<Poly>], image: &Image, known: Matrix, degree: usize) -> (Matrix, Matrix) {
    let width = known.cols;
    let mut full = known;
    let mut delta = Matrix::new(full.rows, width);
    let mut sum = vec![0u128; width];
    for (i, &c) in image.pivots.iter().enumerate() {
        sum.fill(0);
        for (&a, &n) in image.rest.row(i).iter().zip(&image.free) {
            if a != 0 {
                for (z, &x) in sum.iter_mut().zip(full.row(n)) {
                    *z += a as u128 * x as u128;
                }
            }
        }
        for j in 0..width {
            let value = ring.neg((sum[j] % ring.m as u128) as u64);
            delta.a[c * width + j] = ring.add(value, ring.neg(full.a[c * width + j]));
            full.a[c * width + j] = value;
        }
        // The correction has values in A: the coefficient of q^J is divisible by p^|J|.
        let mut q = vec![0u64; width];
        for (j, &x) in delta.row(c).iter().enumerate() {
            if x != 0 {
                for (e, y) in &to_q[degree][j] {
                    let k = monos.find(degree, e);
                    q[k] = ring.add(q[k], ring.mul(x, *y));
                }
            }
        }
        for (k, &x) in q.iter().enumerate() {
            let l = length(&monos.list[degree][k]).min(ring.r as usize);
            assert!(ring.val(x) >= l, "a correction is not in A");
        }
    }
    (full, delta)
}
