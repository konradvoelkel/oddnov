//! Integers modulo p^R, and the change of coordinates in L = Z_(p)[l_1, l_2, ...].
use std::collections::HashMap;

use crate::mono::{Exp, Monos, VARS, add};

/// An integer modulo p^R in Montgomery form, x 2^(64 N) mod p^R, the lowest word first. The valuation and the
/// exact division by a power of p can be read off this form as well as off x.
pub type Int<const N: usize> = [u64; N];

/// A sum of products, below 2^(128 N): the lower and the upper half.
#[derive(Clone, Copy)]
pub struct Sum<const N: usize>(Int<N>, Int<N>);

pub const fn zero<const N: usize>(x: &Int<N>) -> bool {
    let mut i = 0;
    while i < N {
        if x[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

impl<const N: usize> Sum<N> {
    pub const ZERO: Self = Self([0; N], [0; N]);
    /// Adds a b.
    #[inline(always)]
    pub fn add(&mut self, a: &Int<N>, b: &Int<N>) {
        for i in 0..N {
            let mut carry = 0u64;
            for j in 0..N {
                let at = if i + j < N { &mut self.0[i + j] } else { &mut self.1[i + j - N] };
                let x = a[i] as u128 * b[j] as u128 + *at as u128 + carry as u128;
                *at = x as u64;
                carry = (x >> 64) as u64;
            }
            let mut k = i;
            while carry != 0 {
                let (x, over) = self.1[k].overflowing_add(carry);
                self.1[k] = x;
                carry = over as u64;
                k += 1;
            }
        }
    }
}

/// The integers modulo p^R, p^R < 2^(64 N - 16), so that a sum of 2^16 products can be reduced at once.
#[derive(Clone, Copy)]
pub struct Ring<const N: usize> {
    pub p: u64,
    pub r: u32,
    m: Int<N>,
    /// -1/m modulo 2^64.
    negative: u64,
    /// 1 and 2^(128 N) modulo p^R: the forms of 1 and of 2^(64 N).
    pub one: Int<N>,
    square: Int<N>,
    /// 2^(128 N) modulo p, and 2^64 modulo p.
    square_mod_p: u64,
    word_mod_p: u64,
    /// By e: the form of p^e, and 1/p^e modulo 2^(64 N).
    powers: &'static [Int<N>],
    /// By e: p^e as an integer, and the number of bytes of a number below p^(R - e).
    plain_powers: &'static [Int<N>],
    pub bytes_below: &'static [u8],
    inverses: &'static [Int<N>],
    /// The integers modulo p, p^2, ..
    smaller: &'static [Ring<N>],
}

fn less<const N: usize>(a: &Int<N>, b: &Int<N>) -> bool {
    (0..N).rev().find(|&i| a[i] != b[i]).is_some_and(|i| a[i] < b[i])
}

/// The product modulo 2^(64 N).
fn low_product<const N: usize>(a: &Int<N>, b: &Int<N>) -> Int<N> {
    let mut out = [0; N];
    for i in 0..N {
        let mut carry = 0u64;
        for j in 0..N - i {
            let x = a[i] as u128 * b[j] as u128 + out[i + j] as u128 + carry as u128;
            out[i + j] = x as u64;
            carry = (x >> 64) as u64;
        }
    }
    out
}

impl<const N: usize> Ring<N> {
    /// The largest R that fits.
    pub fn most(p: u64) -> u32 {
        ((64 * N - 16) as f64 / (p as f64).log2()) as u32
    }
    pub fn new(p: u64, r: u32) -> Self {
        assert!(r > 0 && r <= Self::most(p), "p^R is too large");
        let mut smaller: Vec<Ring<N>> = Vec::new();
        let mut m = [0; N];
        m[0] = 1;
        let mut base = [0; N];
        base[0] = p;
        // 1/p modulo 2^(64 N), by Newton's iteration.
        let mut inverse = [0; N];
        inverse[0] = 1;
        for _ in 0..(64 * N).ilog2() + 2 {
            let mut two = low_product(&inverse, &base).map(|x| !x);
            for (i, x) in two.iter_mut().enumerate() {
                // 2 - x = !x + 3
                *x = x.wrapping_add(if i == 0 { 3 } else { 0 });
            }
            if N > 1 && two[0] < 3 {
                for x in &mut two[1..] {
                    *x = x.wrapping_add(1);
                    if *x != 0 {
                        break;
                    }
                }
            }
            inverse = low_product(&inverse, &two);
        }
        let mut unit = [0; N];
        unit[0] = 1;
        assert!(low_product(&inverse, &base) == unit);
        let mut inverses = vec![unit];
        for e in 1..=r as usize {
            inverses.push(low_product(&inverses[e - 1], &inverse));
        }
        let inverses: &'static [Int<N>] = inverses.leak();
        for r in 1..=r {
            m = low_product(&m, &base);
            let mut n = 1u64;
            for _ in 0..6 {
                n = n.wrapping_mul(2u64.wrapping_sub(m[0].wrapping_mul(n)));
            }
            let mut ring = Self {
                p,
                r,
                m,
                negative: n.wrapping_neg(),
                one: unit,
                square: unit,
                square_mod_p: 0,
                word_mod_p: ((1u128 << 64) % p as u128) as u64,
                powers: &[],
                plain_powers: &[],
                bytes_below: &[],
                inverses,
                smaller: &[],
            };
            for i in 0..128 * N {
                if i == 64 * N {
                    ring.one = ring.square;
                }
                ring.square = ring.add(ring.square, ring.square);
            }
            ring.square_mod_p = ring.rest(&ring.square);
            let step = ring.of(p);
            let mut powers = vec![ring.one];
            for e in 1..r as usize {
                powers.push(ring.mul(&powers[e - 1], &step));
            }
            ring.powers = powers.leak();
            let mut plain = vec![unit];
            for e in 1..r as usize {
                plain.push(low_product(&plain[e - 1], &base));
            }
            ring.bytes_below = (0..=r)
                .map(|e| ((r - e) as f64 * (p as f64).log2() / 8.0).ceil().min((8 * N) as f64) as u8)
                .collect::<Vec<u8>>()
                .leak();
            ring.plain_powers = plain.leak();
            smaller.push(ring);
        }
        let smaller: &'static [Ring<N>] = smaller.leak();
        Self { smaller, ..smaller[r as usize - 1] }
    }
    /// The integers modulo p^r, for r <= R.
    pub fn smaller(&self, r: usize) -> Self {
        self.smaller[r - 1]
    }
    /// The class modulo p^r of a number modulo p^R.
    pub fn restrict(&self, x: &Int<N>) -> Int<N> {
        self.mul(&self.value(&Sum(*x, [0; N])), &self.square)
    }
    /// The integer as an element.
    pub fn of(&self, x: u64) -> Int<N> {
        let mut y = [0; N];
        y[0] = x;
        self.mul(&y, &self.square)
    }
    /// The element modulo a small number n that divides p^R.
    pub fn plain(&self, x: &Int<N>, n: u64) -> u64 {
        self.value(&Sum(*x, [0; N])).iter().rev().fold(0u128, |a, &w| ((a << 64) + w as u128) % n as u128)
            as u64
    }
    /// The form of a sum of products of forms.
    #[inline(always)]
    pub fn value(&self, sum: &Sum<N>) -> Int<N> {
        let Sum(mut low, mut high) = *sum;
        for i in 0..N {
            let q = low[i].wrapping_mul(self.negative);
            let mut carry = 0u64;
            for j in 0..N {
                let at = if i + j < N { &mut low[i + j] } else { &mut high[i + j - N] };
                let x = q as u128 * self.m[j] as u128 + *at as u128 + carry as u128;
                *at = x as u64;
                carry = (x >> 64) as u64;
            }
            let mut k = i;
            while carry != 0 {
                let (x, over) = high[k].overflowing_add(carry);
                high[k] = x;
                carry = over as u64;
                k += 1;
            }
        }
        self.once(high)
    }
    /// x or x - m
    #[inline(always)]
    fn once(&self, mut x: Int<N>) -> Int<N> {
        if !less(&x, &self.m) {
            let mut borrow = false;
            for i in 0..N {
                let (a, b) = x[i].overflowing_sub(self.m[i]);
                let (a, c) = a.overflowing_sub(borrow as u64);
                x[i] = a;
                borrow = b | c;
            }
        }
        x
    }
    #[inline(always)]
    pub fn mul(&self, a: &Int<N>, b: &Int<N>) -> Int<N> {
        let mut sum = Sum::ZERO;
        sum.add(a, b);
        self.value(&sum)
    }
    #[inline(always)]
    pub fn add(&self, mut a: Int<N>, b: Int<N>) -> Int<N> {
        let mut carry = false;
        for i in 0..N {
            let (x, c) = a[i].overflowing_add(b[i]);
            let (x, d) = x.overflowing_add(carry as u64);
            a[i] = x;
            carry = c | d;
        }
        self.once(a)
    }
    pub fn neg(&self, a: &Int<N>) -> Int<N> {
        if zero(a) {
            return *a;
        }
        let mut x = self.m;
        let mut borrow = false;
        for i in 0..N {
            let (y, b) = x[i].overflowing_sub(a[i]);
            let (y, c) = y.overflowing_sub(borrow as u64);
            x[i] = y;
            borrow = b | c;
        }
        x
    }
    /// Writes the values of the sums to `to` and sets them to 0.
    pub fn reduce(&self, sum: &mut [Sum<N>], to: &mut [Int<N>]) {
        for (s, z) in sum.iter_mut().zip(to) {
            if zero(&s.0) && zero(&s.1) {
                *z = [0; N];
            } else {
                *z = self.value(s);
                *s = Sum::ZERO;
            }
        }
    }
    /// p^e, zero for e >= R.
    pub fn pow(&self, e: usize) -> Int<N> {
        self.powers.get(e).copied().unwrap_or([0; N])
    }
    /// The form modulo p.
    #[inline(always)]
    fn rest(&self, a: &Int<N>) -> u64 {
        let mut x = 0u64;
        for &w in a.iter().rev() {
            x = (x * self.word_mod_p + w % self.p) % self.p;
        }
        x
    }
    #[inline(always)]
    pub fn unit(&self, a: &Int<N>) -> bool {
        self.rest(a) != 0
    }
    /// The valuation, R for zero.
    pub fn val(&self, a: &Int<N>) -> usize {
        if zero(a) {
            return self.r as usize;
        }
        let mut a = *a;
        let mut v = 0;
        while !self.unit(&a) {
            a = low_product(&a, &self.inverses[1]);
            v += 1;
        }
        v
    }
    /// a / p^e, for e at most the valuation of a.
    pub fn divide(&self, a: &Int<N>, e: usize) -> Int<N> {
        if e >= self.r as usize {
            assert!(zero(a));
            return *a;
        }
        low_product(a, &self.inverses[e])
    }
    /// a = p^v w with w < p^(R - v), for a != 0: (v, w). The form of a number is divisible by p^v as an integer
    /// if the number is, so w is short where v is large (`Packed`).
    pub fn split(&self, a: &Int<N>) -> (usize, Int<N>) {
        let v = self.val(a);
        (v, self.divide(a, v))
    }
    /// The inverse of `split`, for w of `words` words.
    #[inline(always)]
    pub fn join(&self, v: usize, w: &Int<N>, words: usize) -> Int<N> {
        if v == 0 {
            return *w;
        }
        let a = &self.plain_powers[v];
        let mut out = [0; N];
        for i in 0..words {
            let mut carry = 0u64;
            for j in 0..N - i {
                let x = w[i] as u128 * a[j] as u128 + out[i + j] as u128 + carry as u128;
                out[i + j] = x as u64;
                carry = (x >> 64) as u64;
            }
        }
        out
    }
    /// The inverse of a unit.
    pub fn inv(&self, a: &Int<N>) -> Int<N> {
        let first = self.rest(a);
        assert!(first != 0, "not a unit");
        let (mut power, mut base, mut e) = (1, first, self.p - 2);
        while e > 0 {
            if e & 1 == 1 {
                power = power * base % self.p;
            }
            base = base * base % self.p;
            e >>= 1;
        }
        let mut x = [0; N];
        x[0] = power * self.square_mod_p % self.p;
        let two = self.add(self.one, self.one);
        let mut digits = 1;
        while digits < self.r {
            x = self.mul(&x, &self.add(two, self.neg(&self.mul(a, &x))));
            digits *= 2;
        }
        x
    }
}

pub type Poly<const N: usize> = HashMap<Exp, Int<N>>;

fn times<const N: usize>(ring: Ring<N>, a: &Poly<N>, b: &Poly<N>) -> Poly<N> {
    let mut c = Poly::new();
    for (e, x) in a {
        for (f, y) in b {
            let z = c.entry(add(e, f)).or_insert([0; N]);
            *z = ring.add(*z, ring.mul(x, y));
        }
    }
    c.retain(|_, x| !zero(x));
    c
}

fn unit(i: usize, k: usize) -> Exp {
    let mut e = [0; VARS];
    e[i] = k as u16;
    e
}

/// Images of the monomials of all degrees under x_n -> gens[n-1].
fn substitute<const N: usize>(
    ring: Ring<N>,
    monos: &Monos,
    top: usize,
    gens: &[Poly<N>; VARS],
) -> Vec<Vec<Poly<N>>> {
    let mut out: Vec<Vec<Poly<N>>> = Vec::new();
    for d in 0..=top {
        let row = monos.list[d]
            .iter()
            .map(|e| match (0..VARS).find(|&i| e[i] > 0) {
                None => Poly::from([([0; VARS], ring.one)]),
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
pub fn base_changes<const N: usize>(ring: Ring<N>, monos: &Monos, top: usize) -> [Vec<Vec<Poly<N>>>; 2] {
    let p = ring.p as usize;
    let mut q: [Poly<N>; VARS] = Default::default();
    let mut l: [Poly<N>; VARS] = Default::default();
    for n in 1..=VARS {
        q[n - 1].insert(unit(n - 1, 1), ring.one);
        l[n - 1].insert(unit(n - 1, 1), ring.one);
        for i in 1..n {
            let c = ring.pow(p.pow(i as u32) - 1);
            // The terms with c = 0 modulo p^R are not needed.
            if zero(&c) || monos.deg[n - 1] > top {
                continue;
            }
            let mut a = Poly::from([(unit(i - 1, 1), ring.neg(&c))]);
            for _ in 0..p.pow(i as u32) {
                a = times(ring, &a, &q[n - i - 1]);
            }
            for (e, x) in a {
                let z = q[n - 1].entry(e).or_insert([0; N]);
                *z = ring.add(*z, x);
            }
            let mut b = l[i - 1].clone();
            for x in b.values_mut() {
                *x = ring.mul(x, &c);
            }
            let b = times(ring, &b, &Poly::from([(unit(n - i - 1, p.pow(i as u32)), ring.one)]));
            for (e, x) in b {
                let z = l[n - 1].entry(e).or_insert([0; N]);
                *z = ring.add(*z, x);
            }
        }
    }
    [substitute(ring, monos, top, &q), substitute(ring, monos, top, &l)]
}

/// A term c l^F t^G of eta_R(l)^E: the degree of F, the positions of F and G, c.
#[derive(Clone, Copy)]
pub struct Term<const N: usize> {
    pub f_degree: u16,
    pub f: u16,
    pub g: u16,
    pub c: Int<N>,
}

pub struct Unit<const N: usize> {
    /// By degree and monomial E without l_1: the terms of eta_R(l)^E, sorted, the first being t^E. (Empty for the
    /// other monomials: eta_R(l_1)^a = (l_1 + t_1)^a.)
    pub terms: Vec<Vec<Vec<Term<N>>>>,
    /// The binomial coefficients modulo p^R.
    pub binomial: Vec<Vec<Int<N>>>,
}

/// eta_R(l_n) = sum_{0<=i<=n} l_i t_{n-i}^{p^i}.
pub fn right_unit<const N: usize>(ring: Ring<N>, monos: &Monos, top: usize) -> Unit<N> {
    let mut binomial: Vec<Vec<Int<N>>> = vec![vec![ring.one]];
    for a in 1..=top {
        let old = &binomial[a - 1];
        binomial.push(
            (0..=a)
                .map(|i| {
                    ring.add(if i > 0 { old[i - 1] } else { [0; N] }, if i < a { old[i] } else { [0; N] })
                })
                .collect(),
        );
    }
    let p = ring.p as usize;
    assert!(top < 1 << 16 && (0..=top).all(|d| monos.count(d) < 1 << 16));
    let one = [0u16; VARS];
    let mut gens: Vec<Vec<(Exp, Exp)>> = Vec::new();
    for n in 1..=VARS {
        let mut g = vec![(one, unit(n - 1, 1)), (unit(n - 1, 1), one)];
        for i in 1..n {
            if monos.deg[n - 1] <= top {
                g.push((unit(i - 1, 1), unit(n - i - 1, p.pow(i as u32))));
            }
        }
        gens.push(g);
    }
    let mut all: Vec<Vec<Vec<Term<N>>>> = vec![vec![vec![Term { f_degree: 0, f: 0, g: 0, c: ring.one }]]];
    for d in 1..=top {
        let mut row = Vec::new();
        for (position, e) in monos.list[d].iter().enumerate() {
            if e[0] > 0 {
                row.push(Vec::new());
                continue;
            }
            let i = (0..VARS).find(|&i| e[i] > 0).unwrap();
            let mut f = *e;
            f[i] -= 1;
            let below = d - monos.deg[i];
            let factor = &all[below][monos.find(below, &f)];
            let mut terms = Vec::with_capacity(factor.len() * gens[i].len());
            for (a, b) in &gens[i] {
                let more = monos.degree(a);
                for x in factor {
                    let old = x.f_degree as usize;
                    let f = monos.find(old + more, &add(a, &monos.list[old][x.f as usize]));
                    let g = monos.find(d - old - more, &add(b, &monos.list[below - old][x.g as usize]));
                    terms.push(Term { f_degree: (old + more) as u16, f: f as u16, g: g as u16, c: x.c });
                }
            }
            terms.sort_unstable_by_key(|t| (t.f_degree, t.f, t.g));
            terms.dedup_by(|b, a| {
                let same = (a.f_degree, a.f, a.g) == (b.f_degree, b.f, b.g);
                if same {
                    a.c = ring.add(a.c, b.c);
                }
                same
            });
            terms.retain(|t| !zero(&t.c));
            terms.shrink_to_fit();
            // So many products can be summed up before a reduction.
            assert!(terms.len() + top < 1 << 16);
            assert!(terms[0].f_degree == 0 && terms[0].g as usize == position && terms[0].c == ring.one);
            row.push(terms);
        }
        all.push(row);
    }
    Unit { terms: all, binomial }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Against arithmetic with u128, for p^R < 2^63.
    fn small<const N: usize>(p: u64, r: u32) {
        let ring = Ring::<N>::new(p, r);
        let m = (p as u128).pow(r);
        let back = |x: &Int<N>| {
            let y = ring.value(&Sum(*x, [0; N]));
            assert!(y[1..].iter().all(|&w| w == 0));
            y[0] as u128
        };
        // A few numbers of every valuation.
        let mut x = 12345u128;
        let mut list = vec![0, 1, m - 1];
        for e in 0..r {
            for _ in 0..3 {
                x = (x * 6364136223846793005 + 1442695040888963407) % (1 << 62);
                list.push(x % m * (p as u128).pow(e) % m);
            }
        }
        for &a in &list {
            let fa = ring.of(a as u64);
            assert_eq!(back(&fa), a);
            assert_eq!(back(&ring.neg(&fa)), (m - a) % m);
            assert_eq!(ring.plain(&fa, p * p), (a % (p * p) as u128) as u64);
            assert_eq!(ring.unit(&fa), !a.is_multiple_of(p as u128));
            if a > 0 {
                let v = ring.val(&fa);
                let power = (p as u128).pow(v as u32);
                assert!(a.is_multiple_of(power) && !(a / power).is_multiple_of(p as u128));
                assert_eq!(back(&ring.divide(&fa, v)) % (m / power), a / power);
                if v == 0 {
                    assert_eq!(back(&ring.mul(&fa, &ring.inv(&fa))), 1);
                }
            }
            for &b in &list {
                let fb = ring.of(b as u64);
                assert_eq!(back(&ring.add(fa, fb)), (a + b) % m);
                assert_eq!(back(&ring.mul(&fa, &fb)), a * b % m);
            }
        }
    }

    #[test]
    fn small_numbers() {
        small::<1>(3, 30);
        small::<1>(23, 10);
        small::<2>(5, 26);
        small::<3>(7, 22);
        small::<4>(23, 13);
    }

    /// (1 + p) has the inverse 1 - p + p^2 - .. modulo p^R, with numbers that need all words.
    fn series<const N: usize>(p: u64) {
        let ring = Ring::<N>::new(p, Ring::<N>::most(p));
        let mut sum = [0; N];
        for e in 0..ring.r as usize {
            let x = ring.pow(e);
            assert_eq!(ring.val(&x), e);
            assert!(
                ring.divide(&x, e) == ring.one
                    || ring.val(&ring.add(ring.divide(&x, e), ring.neg(&ring.one))) >= ring.r as usize - e
            );
            sum = ring.add(sum, if e % 2 == 0 { x } else { ring.neg(&x) });
        }
        assert!(sum == ring.inv(&ring.of(p + 1)));
        assert!(ring.mul(&sum, &ring.of(p + 1)) == ring.one);
    }

    #[test]
    fn large_numbers() {
        series::<1>(3);
        series::<2>(7);
        series::<3>(19);
        series::<4>(23);
        series::<8>(3);
    }

    /// Every number is p^v w with w short (`split`), and `join` gives it back.
    fn split_join<const N: usize>(p: u64) {
        let ring = Ring::<N>::new(p, Ring::<N>::most(p));
        let mut x = ring.of(12345);
        for e in 0..ring.r as usize {
            for _ in 0..20 {
                x = ring.add(ring.mul(&x, &x), ring.of(7));
                let y = ring.mul(&x, &ring.pow(e));
                if zero(&y) {
                    continue;
                }
                let (v, w) = ring.split(&y);
                let length = ring.bytes_below[v] as usize;
                let bytes: Vec<u8> = w.iter().flat_map(|x| x.to_le_bytes()).collect();
                assert!(v >= e && bytes[length..].iter().all(|&b| b == 0));
                assert!(ring.join(v, &w, length.div_ceil(8)) == y);
            }
        }
    }

    #[test]
    fn short_numbers() {
        split_join::<1>(3);
        split_join::<2>(5);
        split_join::<3>(17);
        split_join::<4>(23);
        split_join::<8>(3);
    }

    #[test]
    fn base_changes_are_inverse() {
        let (p, top) = (3, 30);
        let ring = Ring::<1>::new(p, 20);
        let monos = Monos::new(p, top);
        let [one, two] = base_changes(ring, &monos, top);
        for t in 0..=top {
            for i in 0..monos.count(t) {
                let mut sum: HashMap<Exp, Int<1>> = HashMap::new();
                for (e, c) in &one[t][i] {
                    for (f, d) in &two[t][monos.find(t, e)] {
                        let x = sum.entry(*f).or_insert([0]);
                        *x = ring.add(*x, ring.mul(c, d));
                    }
                }
                sum.retain(|_, x| !zero(x));
                assert!(sum.len() == 1 && sum[&monos.list[t][i]] == ring.one);
            }
        }
    }
}
