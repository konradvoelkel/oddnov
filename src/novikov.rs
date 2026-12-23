//! The algebraic Novikov spectral sequence and the groups Ext over BP_*BP, one degree (s, t) at a time.
use std::{collections::HashMap, sync::Arc};

use crate::{
    mono::{Monos, length},
    resolution::{Matrix, Resolution, Sparse, subtract},
    ring::{Int, Poly, Ring, zero},
};

/// The basis q^J x of W_s in degree t: the generator, the position of J, |J|.
pub fn basis(monos: &Monos, gens: &[usize], t: usize) -> Vec<(usize, usize, usize)> {
    let mut out = Vec::new();
    for (x, &g) in gens.iter().enumerate().take_while(|x| *x.1 <= t) {
        out.extend(monos.list[t - g].iter().enumerate().map(|(j, e)| (x, j, length(e))));
    }
    out
}

/// The block matrix of a change of coordinates.
fn change<const N: usize>(monos: &Monos, table: &[Vec<Poly<N>>], gens: &[usize], t: usize) -> Matrix<N> {
    let n = basis(monos, gens, t).len();
    let mut m = Matrix::new(n, n);
    let mut at = 0;
    for &g in gens.iter().take_while(|&&g| g <= t) {
        let u = t - g;
        for (i, p) in table[u].iter().enumerate() {
            for (e, &c) in p {
                m.a[(at + i) * n + at + monos.find(u, e)] = c;
            }
        }
        at += monos.count(u);
    }
    m
}

/// d: W_s -> W_{s+1} in the bases q^J x.
pub fn in_q<const N: usize>(
    ring: Ring<N>,
    monos: &Monos,
    res: &Resolution<N>,
    changes: &[Vec<Vec<Poly<N>>>; 2],
    s: usize,
    t: usize,
) -> Matrix<N> {
    let left = change(monos, &changes[0], &res.gens[s], t);
    let right = change(monos, &changes[1], &res.gens[s + 1], t);
    left.times_sparse(ring, &res.d[s + 1][t]).times(ring, &right)
}

/// A pair of a differential: filtrations and positions of the source and the target.
#[derive(Clone, Copy)]
pub struct Pair {
    pub k: usize,
    pub source: usize,
    pub to: usize,
    pub target: usize,
}

type Terms<const N: usize> = Vec<(u32, Int<N>)>;

fn terms<const N: usize>(v: &[Int<N>]) -> Terms<N> {
    v.iter().enumerate().filter(|(_, x)| !zero(x)).map(|(i, x)| (i as u32, *x)).collect()
}

/// a - c b
fn subtract_terms<const N: usize>(ring: Ring<N>, a: &mut [Int<N>], c: &Int<N>, b: &Terms<N>) {
    let c = ring.neg(c);
    for (i, y) in b {
        a[*i as usize] = ring.add(a[*i as usize], ring.mul(&c, y));
    }
}

/// The elements p^k z, whose p^k dz have their first term in the filtrations `to` from `low` to `high`,
/// k = to - shift. Multiplication by v_0 = p mostly does nothing else, so there are few of these.
struct Run<const N: usize> {
    low: usize,
    high: usize,
    shift: usize,
    z: Arc<Vec<Int<N>>>,
    dz: Arc<Vec<Int<N>>>,
    /// dz without the zeros, once `compress` has replaced it.
    terms: Terms<N>,
}

/// By the position of the first term.
struct Table<const N: usize>(Vec<Vec<Run<N>>>);

impl<const N: usize> Table<N> {
    fn get(&self, to: usize, c: usize) -> Option<&Run<N>> {
        self.0.get(c)?.iter().find(|r| r.low <= to && to <= r.high)
    }
    fn insert(&mut self, to: usize, c: usize, k: usize, z: Arc<Vec<Int<N>>>, dz: Arc<Vec<Int<N>>>) {
        let same = |r: &&mut Run<N>| {
            r.low == to + 1
                && r.shift == to - k
                && (Arc::ptr_eq(&r.dz, &dz) || r.dz == dz)
                && (Arc::ptr_eq(&r.z, &z) || r.z == z)
        };
        match self.0[c].iter_mut().find(same) {
            Some(r) => r.low = to,
            None => self.0[c].push(Run { low: to, high: to, shift: to - k, z, dz, terms: Vec::new() }),
        }
    }
}

/// d: W_s -> W_{s+1} in one degree, reduced.
pub struct Boundaries<const N: usize> {
    top: usize,
    /// By the first term of dz, for filtrations below `top`.
    table: Table<N>,
    /// By the position of the first term, for the filtrations from `top` on.
    echelon: Vec<Option<(Vec<Int<N>>, Vec<Int<N>>)>>,
    /// The second parts without the zeros, once `compress` has replaced them.
    last: Vec<Terms<N>>,
    /// Only those with to > k, i.e. d_r with r > 1.
    pub pairs: Vec<Pair>,
    /// Elements on which all differentials (of length <= R) vanish and that are no targets: filtration,
    /// position, and the cocycle p^k z.
    pub permanent: Vec<(usize, usize, Arc<Vec<Int<N>>>)>,
}

impl<const N: usize> Boundaries<N> {
    pub fn empty() -> Self {
        Self {
            top: 0,
            table: Table(Vec::new()),
            echelon: Vec::new(),
            last: Vec::new(),
            pairs: Vec::new(),
            permanent: Vec::new(),
        }
    }
    /// Bytes, roughly: shared vectors are counted once for each use.
    pub fn bytes(&self) -> usize {
        let v = |x: &Vec<Int<N>>| x.capacity() * size_of::<Int<N>>();
        let t = |x: &Terms<N>| x.capacity() * size_of::<(u32, Int<N>)>();
        self.table.0.iter().flatten().map(|r| v(&r.z) + v(&r.dz) + t(&r.terms) + 64).sum::<usize>()
            + self.echelon.iter().flatten().map(|(a, b)| v(a) + v(b)).sum::<usize>()
            + self.last.iter().map(t).sum::<usize>()
            + self.permanent.iter().map(|x| v(&x.2) + 32).sum::<usize>()
    }
    /// Keeps the classes only.
    pub fn forget(&mut self) {
        self.table = Table(Vec::new());
        self.last = Vec::new();
        self.echelon = Vec::new();
    }
    /// What `class_of` needs of d: W_{s-1} -> W_s, in less space. `differentials` has to be done with it.
    pub fn compress(&mut self) {
        for r in self.table.0.iter_mut().flatten() {
            r.terms = terms(&r.dz);
            r.dz = Arc::new(Vec::new());
        }
        self.last = self.echelon.iter().map(|x| x.as_ref().map_or(Vec::new(), |x| terms(&x.1))).collect();
        self.echelon = Vec::new();
    }
}

/// The first of the entries with the least valuation.
fn lead<const N: usize>(ring: Ring<N>, v: &[Int<N>]) -> Option<(usize, usize)> {
    let mut best = None;
    for (i, x) in v.iter().enumerate() {
        if !zero(x) {
            let a = ring.val(x);
            if best.is_none_or(|(b, _)| a < b) {
                best = Some((a, i));
                if a == 0 {
                    break;
                }
            }
        }
    }
    best
}

/// I^k (A⊗X_s) is the part of p^k W_s spanned by the p^a q^J x with a >= k, |J|. The elements p^k q^J x are
/// treated from large to small filtration k, and dz is reduced by its first term.
/// `before`: the same for W_{s-1} -> W_s.
pub fn differentials<const N: usize>(
    ring: Ring<N>,
    m: &Matrix<N>,
    length: &[usize],
    target_length: &[usize],
    top: usize,
    before: &Boundaries<N>,
) -> Boundaries<N> {
    // In filtrations >= top every p^k q^J x occurs, and the pattern is that of the matrix modulo p.
    let mut echelon: Vec<Option<(Vec<Int<N>>, Vec<Int<N>>)>> = vec![None; m.cols];
    let unit_vector =
        |j: usize| (0..m.rows).map(|i| if i == j { ring.one } else { [0; N] }).collect::<Vec<_>>();
    for i in 0..m.rows {
        let mut row = m.row(i).to_vec();
        let mut z = unit_vector(i);
        for c in 0..m.cols {
            if !ring.unit(&row[c]) {
                continue;
            }
            match &echelon[c] {
                Some((bz, b)) => {
                    let x = row[c];
                    subtract(ring, &mut row, &x, b);
                    subtract(ring, &mut z, &x, bz);
                }
                None => {
                    let x = ring.inv(&row[c]);
                    row.iter_mut().chain(&mut z).for_each(|y| *y = ring.mul(y, &x));
                    echelon[c] = Some((z, row));
                    break;
                }
            }
        }
    }
    let mut table = Table((0..m.cols).map(|_| Vec::new()).collect());
    let mut pairs = Vec::new();
    let mut permanent = Vec::new();
    // By position: the element z found in filtration k + 1, dz, the first term of dz, and the least filtration in
    // which z is allowed. If k is not below it, the reduction in filtration k starts there; mostly nothing has to
    // be done.
    type Found<const N: usize> = (Arc<Vec<Int<N>>>, Arc<Vec<Int<N>>>, Option<(usize, usize)>, usize);
    let mut above: Vec<Option<Found<N>>> = vec![None; m.rows];
    let least = |z: &[Int<N>]| {
        z.iter()
            .zip(length)
            .filter(|(x, _)| !zero(x))
            .map(|(x, &l)| l.saturating_sub(ring.val(x)))
            .max()
            .unwrap_or(0)
    };
    for k in (0..top).rev() {
        for j in (0..m.rows).rev() {
            if length[j] > k || before.table.get(k, j).is_some() {
                continue;
            }
            let start = above[j].take().filter(|x| x.3 <= k);
            let (mut z, mut dz, mut first, mut from) = start.unwrap_or_else(|| {
                let dz = m.row(j).to_vec();
                let first = lead(ring, &dz);
                (Arc::new(unit_vector(j)), Arc::new(dz), first, length[j])
            });
            let mut changed = false;
            loop {
                if changed {
                    first = lead(ring, &dz);
                }
                let Some((v, c)) = first else {
                    if changed {
                        from = least(&z);
                    }
                    above[j] = Some((z.clone(), dz, first, from));
                    permanent.push((k, j, z));
                    break;
                };
                let to = k + v;
                if to >= top {
                    let (bz, b) = echelon[c].as_ref().expect("the complex is exact modulo p");
                    let x = dz[c];
                    subtract(ring, Arc::make_mut(&mut dz).as_mut_slice(), &x, b);
                    subtract(ring, Arc::make_mut(&mut z).as_mut_slice(), &x, bz);
                } else if let Some(b) = table.get(to, c) {
                    // p^k dz and p^(to - shift) b.dz have the same first term up to a unit.
                    let shift = ring.pow(to - b.shift - k);
                    let unit = {
                        let x = ring.divide(&dz[c], v);
                        let y = ring.divide(&b.dz[c], b.shift);
                        ring.mul(&x, &ring.inv(&y))
                    };
                    subtract(ring, Arc::make_mut(&mut dz).as_mut_slice(), &ring.mul(&unit, &shift), &b.dz);
                    subtract(ring, Arc::make_mut(&mut z).as_mut_slice(), &ring.mul(&unit, &shift), &b.z);
                } else {
                    assert!(target_length[c] <= to, "a target that is not in I^k");
                    if v > 0 {
                        pairs.push(Pair { k, source: j, to, target: c });
                    }
                    if changed {
                        from = least(&z);
                    }
                    above[j] = Some((z.clone(), dz.clone(), first, from));
                    table.insert(to, c, k, z, dz);
                    break;
                }
                changed = true;
            }
        }
    }
    // Only the boundaries are needed from here on.
    let none = Arc::new(Vec::new());
    table.0.iter_mut().flatten().for_each(|x| x.z = none.clone());
    echelon.iter_mut().flatten().for_each(|x| x.0 = Vec::new());
    Boundaries { top, table, echelon, last: Vec::new(), pairs, permanent }
}

/// The class of the cocycle p^k v of W_s, as a combination of the classes `cycles.permanent`;
/// `before`: d on W_{s-1}, compressed. The coefficients are integers modulo p^R.
pub fn class_of<const N: usize>(
    ring: Ring<N>,
    before: &Boundaries<N>,
    cycles: &Boundaries<N>,
    k: usize,
    mut v: Vec<Int<N>>,
) -> Vec<Int<N>> {
    let index: HashMap<(usize, usize), usize> =
        cycles.permanent.iter().enumerate().map(|(i, x)| ((x.0, x.1), i)).collect();
    let mut out = vec![[0; N]; cycles.permanent.len()];
    // v is a cocycle modulo p^R, but it equals one in A only up to p^(k+R) W, which is not in A. An element that
    // supports d_r is seen as a cocycle in the last r - 1 digits, so these are not read; a division by p^e
    // costs e more. No class may lie there.
    let longest = cycles.pairs.iter().map(|x| x.to - x.k).max().unwrap_or(0);
    let mut digits = ring.r as usize - longest;
    while let Some((a, c)) = lead(ring, &v) {
        if a >= digits {
            break;
        }
        let to = k + a;
        if to >= before.top {
            let b = &before.last[c];
            assert!(!b.is_empty(), "a cocycle in high filtration is a coboundary");
            let x = v[c];
            subtract_terms(ring, &mut v, &x, b);
            continue;
        }
        let of_cycle;
        let (low, b, i) = match before.table.get(to, c) {
            Some(b) => (to - b.shift, &b.terms, None),
            None => {
                let i = *index.get(&(to, c)).expect("the first term of a cocycle");
                of_cycle = terms(&cycles.permanent[i].2);
                (to, &of_cycle, Some(i))
            }
        };
        // p^k v and p^low b have the same first term up to a unit; low >= k is not needed: v is divisible then.
        let first = b.iter().find(|x| x.0 as usize == c).expect("the first term").1;
        let unit = ring.mul(&ring.divide(&v[c], a), &ring.inv(&ring.divide(&first, to - low)));
        if low >= k {
            subtract_terms(ring, &mut v, &ring.mul(&unit, &ring.pow(low - k)), b);
        } else {
            digits = digits.min((ring.r as usize - longest).checked_sub(k - low).expect("R is too small"));
            let w: Terms<N> = b
                .iter()
                .map(|(i, x)| {
                    assert!(ring.val(x) >= k - low);
                    (*i, ring.divide(x, k - low))
                })
                .collect();
            subtract_terms(ring, &mut v, &unit, &w);
        }
        if let Some(i) = i {
            out[i] = ring.add(out[i], unit);
        }
    }
    assert!(cycles.permanent.iter().all(|x| x.0 < k + digits), "R is too small");
    out
}

/// The exponents of the group with the generators `permanent` and the relations p x_i = sum.
pub fn structure<const N: usize>(ring: Ring<N>, times_p: &[Vec<Int<N>>]) -> Vec<usize> {
    let n = times_p.len();
    let mut m = Matrix::new(n, n);
    for (i, r) in times_p.iter().enumerate() {
        for (j, x) in r.iter().enumerate() {
            m.a[i * n + j] = ring.add(ring.neg(x), if i == j { ring.pow(1) } else { [0; N] });
        }
    }
    groups(ring, &m, &vec![0; n], &vec![0; n]).unwrap().0
}

/// The exponents e of the summands Z/p^e of the cohomology in W_{s+1}: the elementary divisors of
/// d: A⊗X_s -> A⊗X_{s+1} in the bases v^J x, modulo p^digits. Those with e >= digits
/// are not seen; the second result is `digits`. Rationally the complex is exact for t > 0.
pub fn groups<const N: usize>(
    ring: Ring<N>,
    m: &Matrix<N>,
    length: &[usize],
    target_length: &[usize],
) -> Option<(Vec<usize>, usize)> {
    let most = target_length.iter().copied().max().unwrap_or(0);
    let digits = (ring.r as usize).checked_sub(most).filter(|&d| d >= 4)?;
    let small = ring.smaller(digits);
    let mut rows: Vec<Vec<Int<N>>> = (0..m.rows)
        .map(|i| {
            m.row(i)
                .iter()
                .zip(target_length)
                .map(|(x, &l)| {
                    let y = ring.mul(x, &ring.pow(length[i]));
                    if length[i] < ring.r as usize {
                        assert!(ring.val(&y) >= l, "d does not preserve A");
                    }
                    small.restrict(&ring.divide(&y, l))
                })
                .collect()
        })
        .collect();
    let mut out = Vec::new();
    while !rows.is_empty() {
        let mut best: Option<(usize, usize, usize)> = None;
        for (i, r) in rows.iter().enumerate() {
            if let Some((v, c)) = lead(small, r) {
                if best.is_none_or(|b| v < b.0) {
                    best = Some((v, i, c));
                }
                if v == 0 {
                    break;
                }
            }
        }
        let Some((v, i, c)) = best else { break };
        let row = rows.swap_remove(i);
        let inverse = small.inv(&small.divide(&row[c], v));
        for r in &mut rows {
            let x = small.mul(&small.divide(&r[c], v), &inverse);
            subtract(small, r, &x, &row);
        }
        if v > 0 {
            out.push(v);
        }
    }
    out.sort_unstable();
    Some((out, digits))
}

/// A map W_s -> W_{s'} between two degrees (s, t), given in the bases l^E x, in the bases q^J x.
pub fn map_in_q<const N: usize>(
    ring: Ring<N>,
    monos: &Monos,
    res: &Resolution<N>,
    changes: &[Vec<Vec<Poly<N>>>; 2],
    m: &Sparse<N>,
    from: (usize, usize),
    to: (usize, usize),
) -> Matrix<N> {
    let left = change(monos, &changes[0], &res.gens[from.0], from.1);
    let right = change(monos, &changes[1], &res.gens[to.0], to.1);
    left.times_sparse(ring, m).times(ring, &right)
}

/// An element of W_s given in the basis q^J x, in the basis l^E x.
pub fn in_l<const N: usize>(
    ring: Ring<N>,
    monos: &Monos,
    res: &Resolution<N>,
    changes: &[Vec<Vec<Poly<N>>>; 2],
    v: &[Int<N>],
    s: usize,
    t: usize,
) -> Vec<Int<N>> {
    let m = Matrix { rows: 1, cols: v.len(), a: v.to_vec() };
    m.times(ring, &change(monos, &changes[0], &res.gens[s], t)).a
}
