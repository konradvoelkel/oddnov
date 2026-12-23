//! The algebraic Novikov spectral sequence and the groups Ext over BP_*BP, one degree (s, t) at a time.
use std::collections::HashMap;

use crate::{
    mono::{length, Monos},
    resolution::{subtract, Matrix, Resolution},
    ring::{Poly, Ring},
};

/// The basis q^J x of W_s in degree t: the generator, the position of J, |J|.
pub fn basis(monos: &Monos, gens: &[usize], t: usize) -> Vec<(usize, usize, usize)> {
    let mut out = Vec::new();
    for (x, &g) in gens.iter().enumerate().take_while(|(_, &g)| g <= t) {
        out.extend(monos.list[t - g].iter().enumerate().map(|(j, e)| (x, j, length(e))));
    }
    out
}

/// The block matrix of a change of coordinates.
fn change(monos: &Monos, table: &[Vec<Poly>], gens: &[usize], t: usize) -> Matrix {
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
pub fn in_q(ring: Ring, monos: &Monos, res: &Resolution, changes: &[Vec<Vec<Poly>>; 2], s: usize, t: usize) -> Matrix {
    let left = change(monos, &changes[0], &res.gens[s], t);
    let right = change(monos, &changes[1], &res.gens[s + 1], t);
    left.times(ring, &res.d[s + 1][t]).times(ring, &right)
}

/// A pair of a differential: filtrations and positions of the source and the target.
#[derive(Clone, Copy)]
pub struct Pair {
    pub k: usize,
    pub source: usize,
    pub to: usize,
    pub target: usize,
}

/// p^k z and p^k dz.
struct Reduced {
    k: usize,
    dz: Vec<u64>,
}

/// The first of the entries with the least valuation.
fn lead(ring: Ring, v: &[u64]) -> Option<(usize, usize)> {
    let mut best = None;
    for (i, &x) in v.iter().enumerate() {
        if x != 0 {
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
/// treated from large to small filtration k, and dz is reduced by its first term. Returns the pairs, and the
/// elements on which all differentials (of length <= R) vanish and that are no targets.
/// `targets`: the first terms of the boundaries from W_{s-1}, by filtration and position, for filtrations
/// below `top`; from there on `stable` gives the positions.
pub fn differentials(
    ring: Ring, m: &Matrix, length: &[usize], target_length: &[usize], top: usize,
    targets: &HashMap<(usize, usize), ()>,
) -> (Vec<Pair>, Vec<(usize, usize)>) {
    // In filtrations >= top every p^k q^J x occurs, and the pattern is that of the matrix modulo p.
    let mut echelon: Vec<Option<Vec<u64>>> = vec![None; m.cols];
    for i in 0..m.rows {
        let mut row = m.row(i).to_vec();
        for c in 0..m.cols {
            if row[c] % ring.p == 0 {
                continue;
            }
            match &echelon[c] {
                Some(b) => {
                    let x = row[c];
                    subtract(ring, &mut row, x, b);
                }
                None => {
                    let x = ring.inv(row[c]);
                    row.iter_mut().for_each(|y| *y = ring.mul(*y, x));
                    echelon[c] = Some(row);
                    break;
                }
            }
        }
    }
    let mut table: HashMap<(usize, usize), Reduced> = HashMap::new();
    let mut pairs = Vec::new();
    let mut permanent = Vec::new();
    for k in (0..top).rev() {
        for j in (0..m.rows).rev() {
            if length[j] > k || targets.contains_key(&(k, j)) {
                continue;
            }
            let mut dz = m.row(j).to_vec();
            loop {
                let Some((v, c)) = lead(ring, &dz) else {
                    permanent.push((k, j));
                    break;
                };
                let to = k + v;
                if to >= top {
                    let b = echelon[c].as_ref().expect("the complex is exact modulo p");
                    let x = dz[c];
                    subtract(ring, &mut dz, x, b);
                } else if let Some(b) = table.get(&(to, c)) {
                    // p^k dz and p^b.k b.dz have the same first term up to a unit.
                    let shift = ring.pow(b.k - k);
                    let unit = {
                        let x = dz[c] / ring.pow(v);
                        let y = b.dz[c] / ring.pow(to - b.k);
                        ring.mul(x, ring.inv(y))
                    };
                    subtract(ring, &mut dz, ring.mul(unit, shift), &b.dz);
                } else {
                    assert!(target_length[c] <= to, "a target that is not in I^k");
                    pairs.push(Pair { k, source: j, to, target: c });
                    table.insert((to, c), Reduced { k, dz });
                    break;
                }
            }
        }
    }
    (pairs, permanent)
}

/// The exponents e of the summands Z/p^e of the cohomology in W_{s+1}: the elementary divisors of
/// d: A⊗X_s -> A⊗X_{s+1} in the bases v^J x, modulo p^digits. Rationally the complex is exact for t > 0.
pub fn groups(ring: Ring, m: &Matrix, length: &[usize], target_length: &[usize]) -> Option<Vec<usize>> {
    let most = target_length.iter().copied().max().unwrap_or(0);
    let digits = (ring.r as usize).checked_sub(most).filter(|&d| d >= 4)?;
    let small = Ring::new(ring.p, digits as u32);
    let mut rows: Vec<Vec<u64>> = (0..m.rows)
        .map(|i| {
            m.row(i)
                .iter()
                .zip(target_length)
                .map(|(&x, &l)| {
                    let y = ring.mul(x, ring.pow(length[i]));
                    if length[i] < ring.r as usize {
                        assert!(y % ring.pow(l) == 0, "d does not preserve A");
                    }
                    y / ring.pow(l) % small.m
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
        let inverse = small.inv(row[c] / small.pow(v));
        for r in &mut rows {
            let x = small.mul(r[c] / small.pow(v), inverse);
            subtract(small, r, x, &row);
        }
        if v > 0 {
            out.push(v);
        }
    }
    out.sort_unstable();
    Some(out)
}
