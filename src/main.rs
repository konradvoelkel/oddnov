//! oddnov P T [R]: the algebraic Novikov spectral sequence at an odd prime P up to internal degree 2(P-1)T.
//! Output: lines "E ..." (E_2 and its differentials) and "G ..." (Ext over BP_*BP).
mod mono;
mod novikov;
mod resolution;
mod ring;

use std::{collections::HashMap, time::Instant};

fn main() {
    let args: Vec<u64> = std::env::args().skip(1).map(|a| a.parse().expect("a number")).collect();
    let (p, top) = (args[0], args[1] as usize);
    let most = (1..).take_while(|&r| p.checked_pow(r).is_some_and(|m| m < 1 << 56)).last().unwrap();
    let ring = ring::Ring::new(p, args.get(2).map_or(most, |&r| r as u32));
    let q = 2 * (p as usize - 1);
    let clock = Instant::now();
    let monos = mono::Monos::new(p, top);
    let changes = ring::base_changes(ring, &monos, top);
    let unit = ring::right_unit(ring, &monos, top);
    eprintln!("tables {:.1}s, {} terms", clock.elapsed().as_secs_f64(), unit.iter().flatten().map(Vec::len).sum::<usize>());
    let res = resolution::Resolution::new(ring, &monos, &unit, &changes[1], top);
    eprintln!("resolution {:.1}s, {} generators", clock.elapsed().as_secs_f64(), res.gens.iter().map(Vec::len).sum::<usize>());
    println!("# p={p} T={top} R={} ; E s t k stem filtration name [r target] ; G s t stem exponents", ring.r);
    let name = |s: usize, t: usize, k: usize, (x, j, l): (usize, usize, usize)| {
        let g = res.gens[s][x];
        let e = &monos.list[t - g][j];
        let mut v = format!("v0^{}", k - l);
        for (i, a) in e.iter().enumerate().filter(|(_, a)| **a > 0) {
            v += &format!(".v{}^{a}", i + 1);
        }
        let first = res.gens[s].iter().position(|&h| h == g).unwrap();
        format!("{v}[{s};{g};{}]", x - first)
    };
    for t in 1..=top {
        // More than the length of any monomial.
        let bound = t + 1;
        let mut targets: HashMap<(usize, usize), ()> = HashMap::new();
        for s in 0..res.gens.len() - 1 {
            let source = novikov::basis(&monos, &res.gens[s], t);
            let target = novikov::basis(&monos, &res.gens[s + 1], t);
            if source.is_empty() {
                break;
            }
            let m = novikov::in_q(ring, &monos, &res, &changes, s, t);
            let a: Vec<usize> = source.iter().map(|b| b.2).collect();
            let b: Vec<usize> = target.iter().map(|b| b.2).collect();
            let (pairs, permanent) = novikov::differentials(ring, &m, &a, &b, bound, &targets);
            targets = pairs.iter().map(|x| ((x.to, x.target), ())).collect();
            for x in pairs.iter().filter(|x| x.to > x.k) {
                println!(
                    "E {s} {t} {} {} {} {} {} {} {}", x.k, q * t - s, s + x.k, name(s, t, x.k, source[x.source]),
                    x.to - x.k + 1, x.to, name(s + 1, t, x.to, target[x.target])
                );
            }
            for (k, j) in permanent {
                println!("E {s} {t} {k} {} {} {}", q * t - s, s + k, name(s, t, k, source[j]));
            }
            match novikov::groups(ring, &m, &a, &b) {
                Some(g) if g.is_empty() => {}
                Some(g) => println!("G {} {t} {} {}", s + 1, q * t - s - 1, g.iter().map(|e| e.to_string()).collect::<Vec<_>>().join(",")),
                None => println!("G {} {t} {} ?", s + 1, q * t - s - 1),
            }
        }
    }
    eprintln!("total {:.1}s", clock.elapsed().as_secs_f64());
}
