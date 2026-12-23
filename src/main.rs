//! oddnov P T [R [STEM.S ...]]: the algebraic Novikov spectral sequence at an odd prime P up to internal degree 2(P-1)T,
//! and Ext over BP_*BP with multiplication by P, alpha_1, beta_1 and the classes in the given stems and lines
//! (all elements of the basis there). The integers are taken modulo P^R; R = 0 stands for the largest R
//! for which the numbers have as many words as for R = 2P + 2. The program stops if R is too small.
//! ODDNOV_THREADS: the number of threads (1 if not given). The output does not depend on it.
//! Output, one line each:
//!   E s t k stem filtration name [r k' name']   an element of E_2, and its differential d_r if it has one
//!   G s t stem exponents                        Ext^{s,2(P-1)t} = sum of Z/P^e
//!   P s t name : c name + ...                   P times an element of E_infinity, in Ext
//!   M by s t name : c name + ...                the same for the class `by`
mod mono;
mod novikov;
mod resolution;
mod ring;

use std::{fmt::Write, time::Instant};

use novikov::Boundaries;

fn main() {
    let text: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<u64> = text.iter().take(3).map(|a| a.parse().expect("a number")).collect();
    let p = args[0];
    // The number of words for an integer.
    let r = args.get(2).map_or(0, |&r| r as u32);
    macro_rules! try_words {
        ($($n:literal)*) => {$({
            let most = ring::Ring::<$n>::most(p);
            if r.max(if r == 0 { 2 * p as u32 + 2 } else { 0 }) <= most {
                return run(ring::Ring::<$n>::new(p, if r == 0 { most } else { r }), &text);
            }
        })*};
    }
    try_words!(1 2 3 4 5 6 8);
    panic!("R is too large");
}

fn run<const N: usize>(ring: ring::Ring<N>, text: &[String]) {
    let (p, top) = (ring.p, text[1].parse::<usize>().unwrap());
    let q = 2 * (p as usize - 1);
    let threads = std::env::var("ODDNOV_THREADS").map_or(1, |n| n.parse().expect("a number"));
    let clock = Instant::now();
    // The time since the start and the largest memory so far (Linux).
    let peak = || {
        let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
        status.lines().find_map(|l| l.strip_prefix("VmHWM:")?.trim().strip_suffix(" kB")?.parse::<u64>().ok()).unwrap_or(0) / 1000
    };
    let time = |what: &str| eprintln!("{:8.1}s {:6} MB {what}", clock.elapsed().as_secs_f64(), peak());
    let monos = mono::Monos::new(p, top);
    let changes = ring::base_changes(ring, &monos, top);
    let unit = ring::right_unit(ring, &monos, top);
    time("tables");
    let res = resolution::Resolution::new(ring, &monos, &unit, &changes[1], top, threads);
    time(&format!("resolution, {} generators", res.gens.iter().map(Vec::len).sum::<usize>()));
    println!("# p={p} T={top} R={}", ring.r);
    let name = |s: usize, t: usize, k: usize, (x, j, l): (usize, usize, usize)| {
        let g = res.gens[s][x];
        let mut v = String::new();
        if k > l {
            v += &format!("v0^{}.", k - l);
        }
        for (i, a) in monos.list[t - g][j].iter().enumerate().filter(|(_, a)| **a > 0) {
            v += &format!("v{}^{a}.", i + 1);
        }
        let first = res.gens[s].iter().position(|&h| h == g).unwrap();
        format!("{v}[{s};{g};{}]", x - first)
    };
    let last = res.gens.len() - 1;
    let bases: Vec<Vec<_>> = (0..=last).map(|s| (0..=top).map(|t| novikov::basis(&monos, &res.gens[s], t)).collect()).collect();
    // By t and s: d on W_s.
    let mut all: Vec<Vec<Boundaries<N>>> = vec![Vec::new()];
    let empty = Boundaries::empty();
    let done = resolution::parallel(threads, top, |t| {
        let t = t + 1;
        let mut text = String::new();
        let mut row: Vec<Boundaries<N>> = Vec::new();
        for s in 0..last {
            let (source, target) = (&bases[s][t], &bases[s + 1][t]);
            let m = novikov::in_q(ring, &monos, &res, &changes, s, t);
            let a: Vec<usize> = source.iter().map(|b| b.2).collect();
            let b: Vec<usize> = target.iter().map(|b| b.2).collect();
            // t + 1 is more than the length of any monomial.
            let new = novikov::differentials(ring, &m, &a, &b, t + 1, row.last().unwrap_or(&empty));
            if let Some(before) = row.last_mut() {
                before.compress();
            }
            for x in &new.pairs {
                let _ = writeln!(
                    text, "E {s} {t} {} {} {} {} {} {} {}", x.k, q * t - s, s + x.k, name(s, t, x.k, source[x.source]),
                    x.to - x.k + 1, x.to, name(s + 1, t, x.to, target[x.target])
                );
            }
            for &(k, j, _) in &new.permanent {
                let _ = writeln!(text, "E {s} {t} {k} {} {} {}", q * t - s, s + k, name(s, t, k, source[j]));
            }
            if s > 0 {
                let times_p: Vec<Vec<ring::Int<N>>> = new
                    .permanent
                    .iter()
                    .map(|(k, _, z)| novikov::class_of(ring, &row[s - 1], &new, k + 1, z.to_vec()))
                    .collect();
                for (x, y) in new.permanent.iter().zip(&times_p) {
                    print(&mut text, ring, "P", s, t, &name(s, t, x.0, source[x.1]), y, |i| name(s, t, new.permanent[i].0, source[new.permanent[i].1]));
                }
                let g = novikov::structure(ring, &times_p);
                if !g.is_empty() {
                    let _ = writeln!(text, "G {s} {t} {} {}", q * t - s, g.iter().map(|e| e.to_string()).collect::<Vec<_>>().join(","));
                }
                // The same groups as elementary divisors of a matrix, where the digits suffice.
                if let Some((h, digits)) = novikov::groups(ring, &novikov::in_q(ring, &monos, &res, &changes, s - 1, t), &bases[s - 1][t].iter().map(|b| b.2).collect::<Vec<_>>(), &a) {
                    let g: Vec<usize> = g.into_iter().filter(|&e| e < digits).collect();
                    assert_eq!(g, h, "two ways to the group s = {s}, t = {t}");
                }
            }
            row.push(new);
        }
        if let Some(x) = row.last_mut() {
            x.compress();
        }
        // A differential d_r with r > R is not seen. Its source and target would then both be listed as classes, the
        // target at least R filtrations above the source. If there is no such pair, nothing was missed.
        for (s, pair) in row.windows(2).enumerate() {
            let low = pair[0].permanent.iter().map(|x| x.0).min();
            let high = pair[1].permanent.iter().map(|x| x.0).max();
            if let (Some(low), Some(high)) = (low, high) {
                assert!(high < low + ring.r as usize, "R is too small: a differential from s = {s}, t = {t} may be missed");
            }
        }
        (row, text)
    });
    for (row, text) in done {
        print!("{text}");
        all.push(row);
    }
    time("spectral sequence and groups");
    let mut by = vec![(1, 1), (2, p as usize)];
    for x in text.iter().skip(3) {
        let (n, s) = x.split_once('.').expect("STEM.S");
        let (n, s): (usize, usize) = (n.parse().unwrap(), s.parse().unwrap());
        assert!((n + s) % q == 0, "no class in this degree");
        by.push((s, (n + s) / q));
    }
    for (a, b) in by {
        for (i, (k, j, z)) in all[b][a].permanent.iter().enumerate() {
            if z.is_empty() || i > 0 && a == 1 {
                continue;
            }
            let letter = format!("M {}", name(a, b, *k, bases[a][b][*j]));
            let cocycle: Vec<ring::Int<N>> = z.iter().map(|x| ring.mul(x, &ring.pow(*k))).collect();
            let cocycle = novikov::in_l(ring, &monos, &res, &changes, &cocycle, a, b);
            let map = res.chain_map(ring, &monos, &unit, &changes[1], a, b, &cocycle, threads);
            let lines = resolution::parallel(threads, top - b, |t| {
                let t = t + 1;
                let mut text = String::new();
                for s in 1..map.len() {
                    let from = &all[t][s];
                    if from.permanent.is_empty() {
                        continue;
                    }
                    let m = novikov::map_in_q(ring, &monos, &res, &changes, &map[s][t], (s, t), (s + a, t + b));
                    for (k, j, z) in &from.permanent {
                        let v = resolution::Matrix { rows: 1, cols: z.len(), a: z.to_vec() }.times(ring, &m).a;
                        let y = novikov::class_of(ring, &all[t + b][s + a - 1], &all[t + b][s + a], *k, v);
                        let to = &all[t + b][s + a].permanent;
                        print(&mut text, ring, &letter, s, t, &name(s, t, *k, bases[s][t][*j]), &y, |i| name(s + a, t + b, to[i].0, bases[s + a][t + b][to[i].1]));
                    }
                }
                text
            });
            print!("{}", lines.concat());
            time(&letter);
        }
    }
}

fn print<const N: usize>(out: &mut String, ring: ring::Ring<N>, letter: &str, s: usize, t: usize, x: &str, y: &[ring::Int<N>], name: impl Fn(usize) -> String) {
    let sum: Vec<String> = y.iter().enumerate().filter(|(_, c)| !ring::zero(c)).map(|(i, c)| format!("{} {}", ring.plain(c, ring.p.pow(3)), name(i))).collect();
    if !sum.is_empty() {
        let _ = writeln!(out, "{letter} {s} {t} {x} : {}", sum.join(" + "));
    }
}
