"""Compares the groups of an output of oddnov with what is proved for every odd prime.

check_formulas.py OUTPUT [OUTPUT ..]     (.gz is allowed)

- Ext^1 in degree qt is Z/p^(1 + v(t)): Ravenel, Complex Cobordism, 2nd ed., Theorem 5.2.6 (a).
- Ext^2 is the sum of the groups Z/p^(i+1) of beta_{s p^n / j, i+1}, with p not dividing s >= 1, j >= 1, i >= 0, and
  p^i | j <= a_{n-i}; a_{n-i-1} < j if p^(i+1) | j; j <= p^n if s = 1; a_0 = 1, a_n = p^n + p^(n-1) - 1
  (Miller, Ravenel, Wilson; Ravenel, Theorem 5.4.1 and Lemma 5.4.3).
- Ext^s for s >= 2 and t - s <= (p^2 + p) q: Ravenel, Theorem 4.4.20. At p = 3 the last degree, s = 4 in stem 48, is left out: there
  the theorem disagrees with p. 279 f. of the same book, and with this program.
"""
import gzip
import re
import sys
from collections import defaultdict


def valuation(p, n):
    v = 0
    while n % p == 0:
        n, v = n // p, v + 1
    return v


def check(path):
    lines = gzip.open(path, "rt") if path.endswith(".gz") else open(path)
    p, top = map(int, re.match(r"# p=(\d+) T=(\d+)", next(lines)).groups())
    q = 2 * p - 2
    got = {}
    for line in lines:
        if line[0] == "G":
            _, s, t, _, e = line.split()
            got[int(s), int(t)] = sorted(map(int, e.split(",")))

    def compare(name, want, places):
        bad = [x for x in places if sorted(want.get(x, [])) != got.get(x, [])]
        print(f"p={p} {name}: {len(places)} degrees, {sum(len(want.get(x, [])) for x in places)} summands, {len(bad)} differ", bad[:5])
        return len(bad)

    bad = compare("Ext^1", {(1, t): [1 + valuation(p, t)] for t in range(1, top + 1)}, [(1, t) for t in range(1, top + 1)])

    a = [1] + [p**n + p ** (n - 1) - 1 for n in range(1, 9)]
    two = defaultdict(list)
    for m in range(1, 2 * top):  # m = s p^n; the degree is m (p + 1) - j
        n = valuation(p, m)
        for i in range(n + 1):
            for j in range(p**i, a[n - i] + 1, p**i):
                if j % p ** (i + 1) == 0 and (n == i or j <= a[n - i - 1]) or m == p**n and j > p**n:
                    continue
                two[2, m * (p + 1) - j].append(i + 1)
    bad += compare("Ext^2", two, [(2, t) for t in range(1, top + 1)])

    low = defaultdict(list)
    x = [(2, i * (p + 1) - 1, 1) for i in range(1, p)] + [(3, i * (p + 1), 1) for i in range(1, p)]
    x += [(2, p * p + i, 1) for i in range(p)] + [(3, p * p + i + 1, 1) for i in range(p - 2)] + [(3, p * p + p, 2)]
    for s, t, e in x:
        for j in range(2 * top):
            low[s + 2 * j, t + p * j].append(e)
    places = [(s, t) for t in range(1, top + 1) for s in range(2, 2 * top) if q * t - s <= (p * p + p) * q and (p, s, t) != (3, 4, 13)]
    return bad + compare("all s >= 2 to stem (p^2+p)q", low, places)


sys.exit(sum(map(check, sys.argv[1:])) > 0)
