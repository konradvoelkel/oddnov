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
    ring::{Poly, Ring, Unit},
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
    pub fn times_sparse(&self, ring: Ring, b: &Sparse) -> Matrix {
        Sparse::new(self).times(ring, b, 0, b.cols)
    }
    pub fn times(&self, ring: Ring, b: &Matrix) -> Matrix {
        assert_eq!(self.cols, b.rows);
        let mut c = Matrix::new(self.rows, b.cols);
        let mut sum = vec![0u128; b.cols];
        for i in 0..self.rows {
            for (j, &x) in self.row(i).iter().enumerate() {
                if x != 0 {
                    for (z, &y) in sum.iter_mut().zip(b.row(j)) {
                        *z += x as u128 * y as u128;
                    }
                }
            }
            ring.reduce(&mut sum, &mut c.a[i * b.cols..(i + 1) * b.cols]);
        }
        c
    }
}

/// The rows of a matrix without the zeros.
#[derive(Default)]
pub struct Sparse {
    pub cols: usize,
    start: Vec<u32>,
    entries: Vec<(u32, u64)>,
}

impl Sparse {
    fn new(m: &Matrix) -> Self {
        let mut out = Self { cols: m.cols, start: vec![0], entries: Vec::new() };
        for i in 0..m.rows {
            out.entries.extend(m.row(i).iter().enumerate().filter(|(_, &x)| x != 0).map(|(j, &x)| (j as u32, x)));
            out.start.push(out.entries.len() as u32);
        }
        out.entries.shrink_to_fit();
        out
    }
    pub fn row(&self, i: usize) -> &[(u32, u64)] {
        &self.entries[self.start[i] as usize..self.start[i + 1] as usize]
    }
    pub fn rows(&self) -> usize {
        self.start.len().saturating_sub(1)
    }
    /// The product with the columns from..to of b.
    fn times(&self, ring: Ring, b: &Sparse, from: usize, to: usize) -> Matrix {
        assert_eq!(self.cols, b.rows());
        let mut c = Matrix::new(self.rows(), to - from);
        let mut sum = vec![0u128; to - from];
        for i in 0..self.rows() {
            for &(j, x) in self.row(i) {
                for &(k, y) in b.row(j as usize) {
                    if (from..to).contains(&(k as usize)) {
                        sum[k as usize - from] += x as u128 * y as u128;
                    }
                }
            }
            ring.reduce(&mut sum, &mut c.a[i * (to - from)..(i + 1) * (to - from)]);
        }
        c
    }
}

/// f(0), .., f(n - 1), computed by several threads, the last ones first.
pub fn parallel<T: Send>(threads: usize, n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    if threads < 2 || n < 2 {
        return (0..n).map(f).collect();
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut all: Vec<(usize, T)> = std::thread::scope(|scope| {
        let work = || {
            let mut out = Vec::new();
            loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if i >= n {
                    return out;
                }
                out.push((n - 1 - i, f(n - 1 - i)));
            }
        };
        let list: Vec<_> = (0..threads.min(n)).map(|_| scope.spawn(work)).collect();
        list.into_iter().flat_map(|h| h.join().expect("a thread failed")).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

/// The number of threads for a step: 1 if the matrices are small.
fn few(threads: usize, work: &[(Matrix, Matrix)]) -> usize {
    if work.iter().map(|x| x.0.a.len()).sum::<usize>() < 100_000 { 1 } else { threads }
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
pub struct Image {
    pub pivots: Vec<usize>,
    /// The columns that are no pivots.
    pub free: Vec<usize>,
    /// Row i: the entries in the columns `free`.
    rest: Matrix,
    /// Row i as a combination of the rows `from` of d_s.
    combination: Matrix,
    from: Vec<usize>,
}

pub struct Resolution {
    pub top: usize,
    /// By s: the degrees of the generators, ascending.
    pub gens: Vec<Vec<usize>>,
    /// By s and t: d: W_{s-1} -> W_s, in the bases l^E x (s = 0: empty).
    pub d: Vec<Vec<Sparse>>,
    /// By s and t.
    images: Vec<Vec<Image>>,
}

impl Resolution {
    /// The position in W_s, degree t, at which each generator starts, and the dimension.
    pub fn offsets(&self, monos: &Monos, s: usize, t: usize) -> (Vec<usize>, usize) {
        offsets(monos, &self.gens[s], t)
    }

    pub fn new(ring: Ring, monos: &Monos, unit: &Unit, to_q: &[Vec<Poly>], top: usize, threads: usize) -> Self {
        // Ext^s starts in degree about sp/2; the assertion below checks that this is enough.
        let last = 2 * top / ring.p as usize + 3;
        let mut gens = vec![Vec::new(); last + 1];
        gens[0].push(0);
        let mut d: Vec<Vec<Sparse>> = (0..=last).map(|_| Vec::new()).collect();
        // By s, generator and degree t (from that of the generator on): delta_y on W_{s-1}, and the sums of
        // `lower_terms`.
        let mut delta: Vec<Vec<Vec<Value>>> = (0..=last).map(|_| Vec::new()).collect();
        for m in &mut d {
            m.push(Sparse::default());
        }
        let mut images: Vec<Vec<Image>> = (0..=last).map(|_| vec![Image::default()]).collect();
        images[0][0].free = vec![0];
        for t in 1..=top {
            let mut image = Image { free: (0..monos.count(t)).collect(), ..Default::default() };
            d[0].push(Sparse::default());
            // Only values from lower degrees are needed for this, so all s can be treated at once.
            let work: Vec<(usize, usize)> = (1..=last).flat_map(|s| (0..gens[s].len()).map(move |y| (s, y))).collect();
            let mut known = parallel(threads, work.len(), |i| {
                let (s, y) = work[i];
                let (source, height) = offsets(monos, &gens[s - 1], t);
                lower_terms(ring, monos, unit, &gens[s - 1], &delta[s][y], gens[s][y], 0, t, &source, height)
            })
            .into_iter();
            for s in 1..=last {
                let height = offsets(monos, &gens[s - 1], t).1;
                let mut columns = Vec::new();
                let known: Vec<(Matrix, Matrix)> = known.by_ref().take(gens[s].len()).collect();
                let solved = parallel(few(threads, &known), known.len(), |y| {
                    let (mut known, mut part) = known[y].clone();
                    // The generators of X_{s-1} found in degree t: there are no lower terms on them.
                    for m in [&mut known, &mut part] {
                        m.a.resize(height * m.cols, 0);
                        m.rows = height;
                    }
                    let (full, new) = correct(ring, monos, to_q, &image, known, None, t - gens[s][y]);
                    (full, Value::new(ring, part, &new))
                });
                for (y, (full, value)) in solved.into_iter().enumerate() {
                    delta[s][y].push(value);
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
                let mut u = Matrix::new(rows.len(), rows.len());
                for i in 0..rows.len() {
                    u.a[i * u.cols + i] = 1;
                    let (done, rest) = rows.split_at_mut(i);
                    let row = &mut rest[0];
                    row.resize(width + new, 0);
                    for (j, (b, &c)) in done.iter().zip(&pivots).enumerate() {
                        let x = row[c];
                        subtract(ring, row, x, b);
                        let (above, own) = u.a.split_at_mut(i * u.cols);
                        subtract(ring, &mut own[..u.cols], x, &above[j * u.cols..][..u.cols]);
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
                            delta[s].push(vec![Value::new(ring, Matrix::new(height, 1), &f)]);
                            new += 1;
                            row.push(1);
                            width + new - 1
                        }
                    };
                    let inverse = ring.inv(row[c]);
                    for x in row.iter_mut() {
                        *x = ring.mul(*x, inverse);
                    }
                    for x in &mut u.a[i * u.cols..(i + 1) * u.cols] {
                        *x = ring.mul(*x, inverse);
                    }
                    pivots.push(c);
                }
                for row in &mut rows {
                    row.resize(width + new, 0);
                }
                for i in (0..rows.len()).rev() {
                    let (above, rest) = rows.split_at_mut(i);
                    for (j, a) in above.iter_mut().enumerate() {
                        let x = a[pivots[i]];
                        subtract(ring, a, x, &rest[0]);
                        let (first, own) = u.a.split_at_mut(i * u.cols);
                        subtract(ring, &mut first[j * u.cols..][..u.cols], x, &own[..u.cols]);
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
                let sparse = Sparse::new(&full);
                if s > 1 {
                    let zero = d[s - 1][t].times(ring, &sparse, 0, sparse.cols);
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
                let next = Image { pivots, free, rest, combination: u, from: image.free.clone() };
                images[s - 1].push(std::mem::replace(&mut image, next));
                d[s].push(sparse);
            }
            assert!(gens[last].is_empty() && image.free.is_empty(), "the resolution is longer than {last}");
        }
        Self { top, gens, d, images }
    }

    /// The chain map W_s -> W_{s+a}, degree u -> u + b, that sends 1 to a cocycle of A⊗X_a of degree b (in the
    /// basis l^E x). By s and u, for u + b <= top.
    pub fn chain_map(
        &self, ring: Ring, monos: &Monos, unit: &Unit, to_q: &[Vec<Poly>], a: usize, b: usize,
        cocycle: &[u64], threads: usize,
    ) -> Vec<Vec<Sparse>> {
        let last = self.gens.len() - a - 1;
        let mut out: Vec<Vec<Sparse>> = (0..last).map(|_| Vec::new()).collect();
        // By s, generator of X_{s+a} and degree of the source, from degree g - b on.
        let mut values: Vec<Vec<Vec<Value>>> =
            (0..last).map(|s| self.gens[s + a].iter().map(|_| Vec::new()).collect()).collect();
        for u in 0..=self.top - b {
            let work: Vec<(usize, usize, usize)> = (0..last)
                .flat_map(|s| self.gens[s + a].iter().enumerate().take_while(|(_, &g)| g <= u + b).map(move |(y, &g)| (s, y, g)))
                .collect();
            // The source begins in degree 0; degrees below g - b have no values.
            let known = parallel(threads, work.len(), |i| {
                let (s, y, g) = work[i];
                let (start, height) = self.offsets(monos, s, u);
                let known = lower_terms(
                    ring, monos, unit, &self.gens[s], &values[s][y], g.saturating_sub(b), b.saturating_sub(g), u, &start, height,
                );
                known
            });
            let mut known = known.into_iter();
            for s in 0..last {
                let height = self.offsets(monos, s, u).1;
                let starts = self.offsets(monos, s + a, u + b).0;
                let mut columns = Vec::new();
                let known: Vec<(Matrix, Matrix)> = known.by_ref().take(starts.len()).collect();
                let solved = parallel(few(threads, &known), known.len(), |y| {
                    let (known, part) = known[y].clone();
                    let degree = u + b - self.gens[s + a][y];
                    let right = (s > 0 && u > 0)
                        .then(|| out[s - 1][u].times(ring, &self.d[s + a][u + b], starts[y], starts[y] + monos.count(degree)));
                    let (mut full, mut new) = correct(ring, monos, to_q, &self.images[s][u], known, right.as_ref(), degree);
                    if s == 0 && u == 0 {
                        full.a.copy_from_slice(&cocycle[starts[y]..starts[y] + full.cols]);
                        new.a.copy_from_slice(&full.a);
                    }
                    (full, Value::new(ring, part, &new))
                });
                for (y, (full, value)) in solved.into_iter().enumerate() {
                    values[s][y].push(value);
                    columns.push(full);
                }
                let width = columns.iter().map(|c| c.cols).sum();
                let mut full = Matrix::new(height, width);
                let mut at = 0;
                for c in &columns {
                    for i in 0..height {
                        full.a[i * width + at..][..c.cols].copy_from_slice(c.row(i));
                    }
                    at += c.cols;
                }
                let full = Sparse::new(&full);
                if s > 0 && u > 0 {
                    let one = self.d[s][u].times(ring, &full, 0, full.cols);
                    let two = out[s - 1][u].times(ring, &self.d[s + a][u + b], 0, full.cols);
                    assert!(one.a == two.a, "not a chain map for s = {s}, u = {u}");
                }
                out[s].push(full);
            }
        }
        out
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

/// delta_y in one degree, and the sums phi of `lower_terms`.
struct Value {
    delta: Sparse,
    phi: Sparse,
}

impl Value {
    fn new(ring: Ring, mut part: Matrix, delta: &Matrix) -> Self {
        for (x, &y) in part.a.iter_mut().zip(&delta.a) {
            *x = ring.add(*x, y);
        }
        Self { delta: Sparse::new(delta), phi: Sparse::new(&part) }
    }
}

/// The part of d_y that comes from the values of delta_y in degrees below t. delta: the values from degree g
/// on, those in degree u being of degree u - g + excess.
/// For E without l_1 let phi_a(E) be the sum of the c l^F delta_y(t_1^a t^G), over the terms c l^F t^G of
/// eta_R(l)^E. Then d_y(l_1^a l^E) = sum_i binomial(a, i) l_1^i phi_{a-i}(E), and phi_{a-i} was found in degree t - i.
/// The second result is the part of phi_a(E) without the term t^E, on which delta_y is not known yet.
#[allow(clippy::too_many_arguments)]
fn lower_terms(
    ring: Ring, monos: &Monos, unit: &Unit, source: &[usize], delta: &[Value], g: usize, excess: usize,
    t: usize, start: &[usize], height: usize,
) -> (Matrix, Matrix) {
    let width = monos.count(t - g + excess);
    let mut out = Matrix::new(height, width);
    let mut part = Matrix::new(height, width);
    let mut sum = vec![0u128; width];
    let starts: Vec<Vec<usize>> = (g..t).map(|u| offsets(monos, source, u).0).collect();
    for (x, &at) in start.iter().enumerate() {
        let e_degree = t - source[x];
        for (position, e) in monos.list[e_degree].iter().enumerate() {
            let a = e[0] as usize;
            let mut rest = *e;
            rest[0] = 0;
            let below = e_degree - a;
            for term in &unit.terms[below][monos.find(below, &rest)][1..] {
                let f_degree = term.f_degree as usize;
                if t - f_degree < g {
                    break; // sorted by the degree of F
                }
                let u = t - f_degree;
                let mut power = monos.list[below - f_degree][term.g as usize];
                power[0] += a as u16;
                let row = delta[u - g].delta.row(starts[u - g][x] + monos.find(e_degree - f_degree, &power));
                if row.is_empty() {
                    continue;
                }
                let f = &monos.list[f_degree][term.f as usize];
                let list = &monos.list[u - g + excess];
                for &(h, v) in row {
                    sum[monos.find(t - g + excess, &add(f, &list[h as usize]))] += term.c as u128 * v as u128;
                }
            }
            let place = (at + position) * width..(at + position + 1) * width;
            ring.reduce(&mut sum, &mut part.a[place.clone()]);
            for i in 1..=a.min(t - g) {
                let u = t - i;
                rest[0] = (a - i) as u16;
                let c = unit.binomial[a][i] as u128;
                let list = &monos.list[u - g + excess];
                for &(h, v) in delta[u - g].phi.row(starts[u - g][x] + monos.find(e_degree - i, &rest)) {
                    let mut f = list[h as usize];
                    f[0] += i as u16;
                    sum[monos.find(t - g + excess, &f)] += c * v as u128;
                }
            }
            for (z, &y) in sum.iter_mut().zip(&part.a[place.clone()]) {
                *z += y as u128;
            }
            ring.reduce(&mut sum, &mut out.a[place]);
        }
    }
    (out, part)
}

/// Solves d(N + delta) = right (0 if not given) with delta = 0 on the rows `free` of the image of d.
/// Returns N + delta and delta.
fn correct(
    ring: Ring, monos: &Monos, to_q: &[Vec<Poly>], image: &Image, known: Matrix, right: Option<&Matrix>, degree: usize,
) -> (Matrix, Matrix) {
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
            let mut value = ring.neg((sum[j] % ring.m as u128) as u64);
            if let Some(r) = right {
                for (&a, &n) in image.combination.row(i).iter().zip(&image.from) {
                    value = ring.add(value, ring.mul(a, r.a[n * width + j]));
                }
            }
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
