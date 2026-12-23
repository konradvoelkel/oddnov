//! Small runs of the program against theorems that hold at every odd prime.
use std::{collections::BTreeMap, process::Command};

fn run(p: usize, top: usize, r: usize, threads: usize) -> (bool, String, String) {
    run_with(p, top, r, threads, None)
}

fn run_with(
    p: usize,
    top: usize,
    r: usize,
    threads: usize,
    products: Option<&str>,
) -> (bool, String, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_oddnov"));
    command.args([p, top, r].map(|x| x.to_string())).env("ODDNOV_THREADS", threads.to_string());
    if let Some(x) = products {
        command.env("ODDNOV_PRODUCTS", x);
    }
    let out = command.output().unwrap();
    (out.status.success(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
}

/// The exponents of the groups, sorted, by s and t.
fn groups(text: &str) -> BTreeMap<(usize, usize), Vec<usize>> {
    text.lines()
        .filter(|l| l.starts_with("G "))
        .map(|l| {
            let w: Vec<&str> = l.split(' ').collect();
            let mut e: Vec<usize> = w[4].split(',').map(|x| x.parse().unwrap()).collect();
            e.sort_unstable();
            ((w[1].parse().unwrap(), w[2].parse().unwrap()), e)
        })
        .collect()
}

fn valuation(p: usize, mut n: usize) -> usize {
    let mut v = 0;
    while n.is_multiple_of(p) {
        n /= p;
        v += 1;
    }
    v
}

/// Miller, Ravenel, Wilson, Periodic phenomena in the Adams-Novikov spectral sequence, Theorem 2.6: the orders
/// p^(i+1) of beta_{s p^n / j, i+1} in degree s p^n (p + 1) - j.
fn line_2(p: usize, top: usize) -> BTreeMap<usize, Vec<usize>> {
    let a = |n: usize| if n == 0 { 1 } else { p.pow(n as u32) + p.pow(n as u32 - 1) - 1 };
    let mut out: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for m in 1..=2 * top {
        let n = valuation(p, m);
        for i in 0..=n {
            for j in (1..=a(n - i)).filter(|j| j % p.pow(i as u32) == 0) {
                let next = j % p.pow(i as u32 + 1) == 0;
                if (m == p.pow(n as u32) && j > m) || (next && i < n && j <= a(n - i - 1)) {
                    continue;
                }
                let t = m * (p + 1) - j;
                if t <= top {
                    out.entry(t).or_default().push(i + 1);
                }
            }
        }
    }
    out.values_mut().for_each(|e| e.sort_unstable());
    out
}

fn check(p: usize, top: usize) {
    let (good, text, error) = run(p, top, 0, 2);
    assert!(good, "{error}");
    let groups = groups(&text);
    for t in 1..=top {
        // The image of J.
        assert_eq!(groups[&(1, t)], [1 + valuation(p, t)], "p = {p}, line 1, t = {t}");
    }
    let two: BTreeMap<usize, Vec<usize>> =
        groups.iter().filter(|x| x.0.0 == 2).map(|(k, e)| (k.1, e.clone())).collect();
    assert_eq!(two, line_2(p, top), "p = {p}, line 2");
}

#[test]
fn at_3() {
    check(3, 36);
}
#[test]
fn at_5() {
    check(5, 60);
}
#[test]
fn at_7() {
    check(7, 80);
}
#[test]
fn at_11() {
    check(11, 140);
}
#[test]
fn at_23() {
    check(23, 300);
}

#[test]
fn threads_do_not_matter() {
    let one = run(5, 50, 20, 1);
    assert!(one.0);
    for n in [2, 5] {
        assert!(run(5, 50, 20, n).1 == one.1);
    }
}

/// The first differential of length p is in degree t = p^2 + 3p + 1. With too few digits the program must stop there, not
/// list its ends as classes.
#[test]
fn too_few_digits() {
    let (good, _, error) = run(7, 71, 7, 1);
    assert!(!good && error.contains("R is too small"), "{error}");
    assert!(run(7, 70, 7, 1).0);
}

/// The products with alpha_1 and with beta_1 in two runs give the same lines as one run.
#[test]
fn products_in_two_runs() {
    for (p, top) in [(3, 30), (7, 70)] {
        let all = run(p, top, 0, 2);
        let one = run_with(p, top, 0, 2, Some("0"));
        let two = run_with(p, top, 0, 2, Some("1"));
        assert!(all.0 && one.0 && two.0);
        let merged = one.1
            + &two.1.lines().filter(|l| l.starts_with("M ")).map(|l| format!("{l}\n")).collect::<String>();
        assert!(merged == all.1, "p = {p}");
    }
}
