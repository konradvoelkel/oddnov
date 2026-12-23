//! Integers modulo p^R, and the change of coordinates in L = Z_(p)[l_1, l_2, ...].
use std::collections::HashMap;

use crate::mono::{add, Exp, Monos, VARS};

#[derive(Clone, Copy)]
pub struct Ring {
    pub p: u64,
    pub r: u32,
    pub m: u64,
}

impl Ring {
    pub fn new(p: u64, r: u32) -> Self {
        let m = p.checked_pow(r).expect("p^R too large");
        assert!(m < 1 << 56, "p^R must be below 2^56");
        Self { p, r, m }
    }
    pub fn mul(&self, a: u64, b: u64) -> u64 {
        (a as u128 * b as u128 % self.m as u128) as u64
    }
    pub fn add(&self, a: u64, b: u64) -> u64 {
        (a + b) % self.m
    }
    pub fn neg(&self, a: u64) -> u64 {
        (self.m - a) % self.m
    }
    /// p^e, zero for e >= R.
    pub fn pow(&self, e: usize) -> u64 {
        if e >= self.r as usize { 0 } else { self.p.pow(e as u32) }
    }
    /// The valuation, R for zero.
    pub fn val(&self, mut a: u64) -> usize {
        if a == 0 {
            return self.r as usize;
        }
        let mut v = 0;
        while a % self.p == 0 {
            a /= self.p;
            v += 1;
        }
        v
    }
    /// The inverse of a unit.
    pub fn inv(&self, a: u64) -> u64 {
        let (mut r0, mut r1, mut s0, mut s1) = (self.m as i128, a as i128, 0i128, 1i128);
        while r1 != 0 {
            let q = r0 / r1;
            (r0, r1) = (r1, r0 - q * r1);
            (s0, s1) = (s1, s0 - q * s1);
        }
        assert_eq!(r0, 1, "not a unit");
        s0.rem_euclid(self.m as i128) as u64
    }
}

pub type Poly = HashMap<Exp, u64>;

fn times(ring: Ring, a: &Poly, b: &Poly) -> Poly {
    let mut c = Poly::new();
    for (e, x) in a {
        for (f, y) in b {
            let z = c.entry(add(e, f)).or_insert(0);
            *z = ring.add(*z, ring.mul(*x, *y));
        }
    }
    c.retain(|_, x| *x != 0);
    c
}

fn unit(i: usize, k: usize) -> Exp {
    let mut e = [0; VARS];
    e[i] = k as u16;
    e
}

/// Images of the monomials of all degrees under x_n -> gens[n-1].
fn substitute(ring: Ring, monos: &Monos, top: usize, gens: &[Poly; VARS]) -> Vec<Vec<Poly>> {
    let mut out: Vec<Vec<Poly>> = Vec::new();
    for d in 0..=top {
        let row = monos.list[d]
            .iter()
            .map(|e| match (0..VARS).find(|&i| e[i] > 0) {
                None => Poly::from([([0; VARS], 1)]),
                Some(i) => {
                    let mut f = *e;
                    f[i] -= 1;
                    let below = d - monos.deg[i];
                    times(ring, &gens[i], &out[below][monos.find(below, &f)])
                }
            })
            .collect();
        out.push(row);
    }
    out
}

/// By degree and monomial: q^J in terms of the l (first) and l^J in terms of the q (second).
/// p l_n = sum_{i<n} l_i v_{n-i}^{p^i} (Hazewinkel) and q_n = v_n / p give
/// l_n = q_n + sum_{0<i<n} p^{p^i - 1} l_i q_{n-i}^{p^i}.
pub fn base_changes(ring: Ring, monos: &Monos, top: usize) -> [Vec<Vec<Poly>>; 2] {
    let p = ring.p as usize;
    let mut q: [Poly; VARS] = Default::default();
    let mut l: [Poly; VARS] = Default::default();
    for n in 1..=VARS {
        q[n - 1].insert(unit(n - 1, 1), 1);
        l[n - 1].insert(unit(n - 1, 1), 1);
        for i in 1..n {
            let c = ring.pow(p.pow(i as u32) - 1);
            // The terms with c = 0 modulo p^R are not needed.
            if c == 0 || monos.deg[n - 1] > top {
                continue;
            }
            let mut a = Poly::from([(unit(i - 1, 1), ring.neg(c))]);
            for _ in 0..p.pow(i as u32) {
                a = times(ring, &a, &q[n - i - 1]);
            }
            for (e, x) in a {
                let z = q[n - 1].entry(e).or_insert(0);
                *z = ring.add(*z, x);
            }
            let mut b = l[i - 1].clone();
            for x in b.values_mut() {
                *x = ring.mul(*x, c);
            }
            let b = times(ring, &b, &Poly::from([(unit(n - i - 1, p.pow(i as u32)), 1)]));
            for (e, x) in b {
                let z = l[n - 1].entry(e).or_insert(0);
                *z = ring.add(*z, x);
            }
        }
    }
    [substitute(ring, monos, top, &q), substitute(ring, monos, top, &l)]
}

/// A term c l^F t^G of eta_R(l)^E: the degree of F, the positions of F and G, c.
pub struct Term {
    pub f_degree: usize,
    pub f: usize,
    pub g: usize,
    pub c: u64,
}

/// eta_R(l_n) = sum_{0<=i<=n} l_i t_{n-i}^{p^i}. By degree and monomial E: the terms of eta_R(l)^E
/// other than t^E; in all of them F has positive degree.
pub fn right_unit(ring: Ring, monos: &Monos, top: usize) -> Vec<Vec<Vec<Term>>> {
    let p = ring.p as usize;
    type Two = HashMap<(Exp, Exp), u64>;
    let one = [0u16; VARS];
    let mut gens: Vec<Two> = Vec::new();
    for n in 1..=VARS {
        let mut g = Two::new();
        g.insert((one, unit(n - 1, 1)), 1);
        g.insert((unit(n - 1, 1), one), 1);
        for i in 1..n {
            if monos.deg[n - 1] <= top {
                g.insert((unit(i - 1, 1), unit(n - i - 1, p.pow(i as u32))), 1);
            }
        }
        gens.push(g);
    }
    let mut all: Vec<Vec<Two>> = Vec::new();
    for d in 0..=top {
        let mut row = Vec::new();
        for e in &monos.list[d] {
            row.push(match (0..VARS).find(|&i| e[i] > 0) {
                None => Two::from([((one, one), 1)]),
                Some(i) => {
                    let mut f = *e;
                    f[i] -= 1;
                    let below = d - monos.deg[i];
                    let mut c = Two::new();
                    for ((a, b), x) in &all[below][monos.find(below, &f)] {
                        for ((a2, b2), y) in &gens[i] {
                            let z = c.entry((add(a, a2), add(b, b2))).or_insert(0);
                            *z = ring.add(*z, ring.mul(*x, *y));
                        }
                    }
                    c.retain(|_, x| *x != 0);
                    c
                }
            });
        }
        all.push(row);
    }
    all.into_iter()
        .enumerate()
        .map(|(d, row)| {
            row.into_iter()
                .enumerate()
                .map(|(i, two)| {
                    let mut terms = Vec::new();
                    for ((a, b), c) in two {
                        let f_degree = monos.degree(&a);
                        let g = monos.find(d - f_degree, &b);
                        if f_degree == 0 {
                            assert!(g == i && c == 1);
                            continue;
                        }
                        terms.push(Term { f_degree, f: monos.find(f_degree, &a), g, c });
                    }
                    terms.sort_by_key(|t| (t.f_degree, t.f, t.g));
                    terms
                })
                .collect()
        })
        .collect()
}
