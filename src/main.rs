//! oddnov P T [R [STEM.S ...]]: the algebraic Novikov spectral sequence at an odd prime P up to internal degree 2(P-1)T,
//! and Ext over BP_*BP with multiplication by P, alpha_1, beta_1 and the classes in the given stems and lines
//! (all elements of the basis there). The integers are taken modulo P^R; R = 0 stands for the largest R
//! for which the numbers have as many words as for R = 2P + 2. The program stops if R is too small.
//! ODDNOV_THREADS: the number of threads (1 if not given). The output does not depend on it.
//! ODDNOV_PRODUCTS: which products, e.g. 0 (alpha_1 only) or 1 (beta_1 only); all if not given.
//! ODDNOV_MEMORY: report what is kept in memory after each batch of degrees.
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
        status
            .lines()
            .find_map(|l| l.strip_prefix("VmHWM:")?.trim().strip_suffix(" kB")?.parse::<u64>().ok())
            .unwrap_or(0)
            / 1000
    };
    let time = |what: &str| eprintln!("{:8.1}s {:6} MB {what}", clock.elapsed().as_secs_f64(), peak());
    let monos = mono::Monos::new(p, top);
    let changes = ring::base_changes(ring, &monos, top);
    let unit = ring::right_unit(ring, &monos, top);
    time("tables");
    println!("# p={p} T={top} R={}", ring.r);
    let mut by = vec![(1, 1), (2, p as usize)];
    for x in text.iter().skip(3) {
        let (n, s) = x.split_once('.').expect("STEM.S");
        let (n, s): (usize, usize) = (n.parse().unwrap(), s.parse().unwrap());
        assert!((n + s) % q == 0, "no class in this degree");
        by.push((s, (n + s) / q));
    }
    // ODDNOV_PRODUCTS: the products to compute, as positions in this list (0: alpha_1, 1: beta_1, 2.. the classes
    // given); all if not given. The window is as long as the largest of their degrees, so alpha_1 alone needs
    // much less memory. Runs with other products differ only in the lines M.
    if let Ok(list) = std::env::var("ODDNOV_PRODUCTS") {
        let chosen: Vec<usize> =
            list.split(',').map(|x| x.trim().parse().expect("ODDNOV_PRODUCTS: numbers")).collect();
        assert!(chosen.iter().all(|&i| i < by.len()), "ODDNOV_PRODUCTS: no such product");
        by = chosen.iter().map(|&i| by[i]).collect();
    }
    let context = Context { ring, monos: &monos, changes: &changes, q };
    let mut res = resolution::Resolution::new(ring, top);
    // One sweep over the degrees, `batch` of them at a time: the resolution, the spectral sequence, the products
    // into these degrees. A product by a class of degree b needs the degrees t and t - b, so what is kept from the
    // degrees before is a window as long as the largest b, and the values that define the resolution and the maps.
    let window = by.iter().map(|x| x.1).max().unwrap_or(1);
    let batch = threads.max(1);
    let mut rows: Vec<Row<N>> = vec![Row::default()];
    let mut maps: Vec<Vec<Product<N>>> = by.iter().map(|_| Vec::new()).collect();
    let mut spent = [0.; 3];
    let mut begin = 1;
    while begin <= top {
        let degrees: Vec<usize> = (begin..=top.min(begin + batch - 1)).collect();
        let now = Instant::now();
        for &t in &degrees {
            res.step(ring, &monos, &unit, &changes[1], t, threads);
        }
        spent[0] += now.elapsed().as_secs_f64();
        let now = Instant::now();
        for (row, text) in resolution::parallel(threads, degrees.len(), |i| context.degree(&res, degrees[i]))
        {
            print!("{text}");
            rows.push(row);
        }
        spent[1] += now.elapsed().as_secs_f64();
        let now = Instant::now();
        for (&(a, b), products) in by.iter().zip(&mut maps) {
            for &t in &degrees {
                if t == b {
                    // The classes to multiply by are known from here on.
                    for (i, (k, j, z)) in rows[b].all[a].permanent.iter().enumerate() {
                        if z.is_empty() || i > 0 && a == 1 {
                            continue;
                        }
                        let letter = format!("M {}", context.name(&res, a, b, *k, rows[b].bases[a][*j]));
                        let cocycle: Vec<ring::Int<N>> =
                            z.iter().map(|x| ring.mul(x, &ring.pow(*k))).collect();
                        let cocycle = novikov::in_l(ring, &monos, &res, &changes, &cocycle, a, b);
                        products.push(Product {
                            letter,
                            map: resolution::ChainMap::new(&res, a, b, cocycle),
                            text: String::new(),
                        });
                    }
                }
                if t >= b {
                    for x in products.iter_mut() {
                        x.map.step(&res, ring, &monos, &unit, &changes[1], t - b, threads);
                    }
                }
            }
            for x in products {
                let lines = resolution::parallel(threads, degrees.len(), |i| match degrees[i] {
                    t if t > b => context.products(&res, &x.letter, &x.map, &rows[t - b], &rows[t], t - b),
                    _ => String::new(),
                });
                x.text += &lines.concat();
                degrees.iter().filter(|&&t| t >= b).for_each(|&t| x.map.forget(t - b));
            }
        }
        spent[2] += now.elapsed().as_secs_f64();
        for &t in &degrees {
            rows[t].all.iter_mut().for_each(Boundaries::forget);
        }
        if std::env::var_os("ODDNOV_MEMORY").is_some() {
            let mb = |x: usize| x / 1_000_000;
            let [d, images, delta, phi] = res.bytes();
            let maps: Vec<[usize; 3]> = maps.iter().flatten().map(|x| x.map.bytes()).collect();
            let sum = |i: usize| mb(maps.iter().map(|x| x[i]).sum());
            let rows: usize = rows.iter().flat_map(|r| &r.all).map(Boundaries::bytes).sum();
            eprintln!(
                "memory t={} MB: now {} d {} images {} delta {} phi {} | maps out {} delta {} phi {} | boundaries {}",
                degrees[degrees.len() - 1],
                std::fs::read_to_string("/proc/self/status")
                    .unwrap_or_default()
                    .lines()
                    .find_map(|l| l.strip_prefix("VmRSS:")?.trim().strip_suffix(" kB")?.parse::<usize>().ok())
                    .unwrap_or(0)
                    / 1000,
                mb(d),
                mb(images),
                mb(delta),
                mb(phi),
                sum(0),
                sum(1),
                sum(2),
                mb(rows)
            );
        }
        begin += degrees.len();
        for t in (begin - degrees.len()).saturating_sub(window)..begin.saturating_sub(window) {
            res.forget(t);
            rows[t] = Row::default();
        }
    }
    for x in maps.iter().flatten() {
        print!("{}", x.text);
    }
    time(&format!(
        "{} generators; resolution {:.1} s, spectral sequence {:.1} s, products {:.1} s",
        res.gens.iter().map(Vec::len).sum::<usize>(),
        spent[0],
        spent[1],
        spent[2]
    ));
}

/// By s: the bases of W_s and d on W_s, in one degree.
struct Row<const N: usize> {
    bases: Vec<Vec<(usize, usize, usize)>>,
    all: Vec<Boundaries<N>>,
}

impl<const N: usize> Default for Row<N> {
    fn default() -> Self {
        Self { bases: Vec::new(), all: Vec::new() }
    }
}

struct Product<const N: usize> {
    letter: String,
    map: resolution::ChainMap<N>,
    text: String,
}

struct Context<'a, const N: usize> {
    ring: ring::Ring<N>,
    monos: &'a mono::Monos,
    changes: &'a [Vec<Vec<ring::Poly<N>>>; 2],
    q: usize,
}

impl<const N: usize> Context<'_, N> {
    fn name(
        &self,
        res: &resolution::Resolution<N>,
        s: usize,
        t: usize,
        k: usize,
        (x, j, l): (usize, usize, usize),
    ) -> String {
        let g = res.gens[s][x];
        let mut v = String::new();
        if k > l {
            v += &format!("v0^{}.", k - l);
        }
        for (i, a) in self.monos.list[t - g][j].iter().enumerate().filter(|(_, a)| **a > 0) {
            v += &format!("v{}^{a}.", i + 1);
        }
        let first = res.gens[s].iter().position(|&h| h == g).unwrap();
        format!("{v}[{s};{g};{}]", x - first)
    }

    /// The spectral sequence and the groups in degree t.
    fn degree(&self, res: &resolution::Resolution<N>, t: usize) -> (Row<N>, String) {
        let Self { ring, monos, changes, q } = *self;
        let name = |s, t, k, x| self.name(res, s, t, k, x);
        let last = res.gens.len() - 1;
        let bases: Vec<Vec<_>> = (0..=last).map(|s| novikov::basis(monos, &res.gens[s], t)).collect();
        let empty = Boundaries::empty();
        let mut text = String::new();
        let mut row: Vec<Boundaries<N>> = Vec::new();
        for s in 0..last {
            let (source, target) = (&bases[s], &bases[s + 1]);
            let m = novikov::in_q(ring, monos, res, changes, s, t);
            let a: Vec<usize> = source.iter().map(|b| b.2).collect();
            let b: Vec<usize> = target.iter().map(|b| b.2).collect();
            // t + 1 is more than the length of any monomial.
            let new = novikov::differentials(ring, &m, &a, &b, t + 1, row.last().unwrap_or(&empty));
            if let Some(before) = row.last_mut() {
                before.compress();
            }
            for x in &new.pairs {
                let _ = writeln!(
                    text,
                    "E {s} {t} {} {} {} {} {} {} {}",
                    x.k,
                    q * t - s,
                    s + x.k,
                    name(s, t, x.k, source[x.source]),
                    x.to - x.k + 1,
                    x.to,
                    name(s + 1, t, x.to, target[x.target])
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
                    print(&mut text, ring, "P", s, t, &name(s, t, x.0, source[x.1]), y, |i| {
                        name(s, t, new.permanent[i].0, source[new.permanent[i].1])
                    });
                }
                let g = novikov::structure(ring, &times_p);
                if !g.is_empty() {
                    let _ = writeln!(
                        text,
                        "G {s} {t} {} {}",
                        q * t - s,
                        g.iter().map(|e| e.to_string()).collect::<Vec<_>>().join(",")
                    );
                }
                // The same groups as elementary divisors of a matrix, where the digits suffice.
                if let Some((h, digits)) = novikov::groups(
                    ring,
                    &novikov::in_q(ring, monos, res, changes, s - 1, t),
                    &bases[s - 1].iter().map(|b| b.2).collect::<Vec<_>>(),
                    &a,
                ) {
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
                assert!(
                    high < low + ring.r as usize,
                    "R is too small: a differential from s = {s}, t = {t} may be missed"
                );
            }
        }
        (Row { bases, all: row }, text)
    }

    /// The products of the classes of degree t (`from`) with that of the map, in degree t + b (`to`).
    fn products(
        &self,
        res: &resolution::Resolution<N>,
        letter: &str,
        map: &resolution::ChainMap<N>,
        from: &Row<N>,
        to: &Row<N>,
        t: usize,
    ) -> String {
        let Self { ring, monos, changes, .. } = *self;
        let (a, b) = (map.a, map.b);
        let mut text = String::new();
        for s in 1..map.out.len() {
            if from.all[s].permanent.is_empty() {
                continue;
            }
            let m = novikov::map_in_q(ring, monos, res, changes, &map.out[s][t], (s, t), (s + a, t + b));
            for (k, j, z) in &from.all[s].permanent {
                let v = resolution::Matrix { rows: 1, cols: z.len(), a: z.to_vec() }.times(ring, &m).a;
                let y = novikov::class_of(ring, &to.all[s + a - 1], &to.all[s + a], *k, v);
                let classes = &to.all[s + a].permanent;
                print(&mut text, ring, letter, s, t, &self.name(res, s, t, *k, from.bases[s][*j]), &y, |i| {
                    self.name(res, s + a, t + b, classes[i].0, to.bases[s + a][classes[i].1])
                });
            }
        }
        text
    }
}

fn print<const N: usize>(
    out: &mut String,
    ring: ring::Ring<N>,
    letter: &str,
    s: usize,
    t: usize,
    x: &str,
    y: &[ring::Int<N>],
    name: impl Fn(usize) -> String,
) {
    let sum: Vec<String> = y
        .iter()
        .enumerate()
        .filter(|(_, c)| !ring::zero(c))
        .map(|(i, c)| format!("{} {}", ring.plain(c, ring.p.pow(3)), name(i)))
        .collect();
    if !sum.is_empty() {
        let _ = writeln!(out, "{letter} {s} {t} {x} : {}", sum.join(" + "));
    }
}
