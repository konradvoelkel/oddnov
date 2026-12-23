"""Upper bounds for the p-primary stable stems from the output of oddnov and a list of known differentials.

stems.py OUTPUT SEEDS [TABLE]

SEEDS "toda" stands for Toda's differential d_{2p-1}(beta_{p/p}) = alpha_1 beta_1^p (up to a unit) alone.

SEEDS: lines "r stem.s:v -> stem.s:w  # source", v and w vectors "1,0,.." in the basis in which OUTPUT lists the
elements (order of the E lines). A line "r stem.s:v ->? stem.s:w" is counted once and not multiplied by anything.
Each differential is multiplied by all products of the classes of OUTPUT ("M" lines); these are permanent
cycles, so d_r(m x) = m d_r(x). If m x = 0 on E_r, then m d_r(x) must be 0 on E_r: this is checked.
TABLE: lines "stem length" with the known length of coker J."""
import re
import sys
from collections import defaultdict


def lattice(rows, n):
    """A basis in echelon form of the lattice spanned by the rows (of full rank n)."""
    rows = [r[:] for r in rows if any(r)]
    out = []
    for c in range(n):
        while True:
            live = sorted((r for r in rows if r[c]), key=lambda r: abs(r[c]))
            if len(live) <= 1:
                break
            a = live[0]
            for b in live[1:]:
                m = b[c] // a[c]
                for i in range(n):
                    b[i] -= m * a[i]
        a = next(r for r in rows if r[c])
        rows = [r for r in rows if r is not a and any(r)]
        out.append(a)
    return out


def main():
    text = open(sys.argv[1]).read().splitlines()
    p, top = map(int, re.match(r"# p=(\d+) T=(\d+)", text[0]).groups())
    q = 2 * p - 2
    basis, relations, maps = defaultdict(list), {}, defaultdict(dict)
    for line in text:
        w = line.split()
        if w[0] == "E" and len(w) == 7:
            basis[int(w[1]), int(w[2])].append(w[6])

    def vector(to, words):
        v = [0] * len(basis.get(to, []))
        for x in " ".join(words).split(" + "):
            c, name = x.split()
            v[basis.get(to, []).index(name)] += int(c)
        return v

    basis = {d: x for d, x in basis.items()}
    degree = {}
    for line in text:
        w = line.split()
        if w[0] == "P":
            relations[int(w[1]), int(w[2]), w[3]] = vector((int(w[1]), int(w[2])), w[5:])
        if w[0] == "M":
            a, b = next(k for k, v in basis.items() if w[1] in v)
            degree[w[1]] = (a, b)
            s, t = int(w[2]), int(w[3])
            maps[w[1]][s, t, w[4]] = vector((s + a, t + b), w[6:])

    def zero(d):
        n = len(basis[d])
        rows = []
        for i, x in enumerate(basis[d]):
            r = [-c for c in relations.get((*d, x), [0] * n)]
            r[i] += p
            rows.append(r)
        return lattice(rows, n)

    def length(rows):
        det, v = 1, 0
        for i, r in enumerate(rows):
            det *= next(x for x in r if x)
        while det % p == 0:
            det //= p
            v += 1
        return v

    def inside(rows, v):
        return length(lattice(rows + [v], len(v))) == length(rows) if v else True

    # The subgroup of what is zero on E_r, and the length that has been lost to outgoing differentials.
    dead = {d: zero(d) for d in basis}
    lost = defaultdict(int)
    full = {d: length(dead[d]) for d in basis}
    killed = defaultdict(int)
    seeds = defaultdict(list)
    n = q * p * p - 2
    toda = [f"{q + 1} {n}.2:1 -> {n - 1}.{q + 3}:1"]
    for line in toda if sys.argv[2] == "toda" else open(sys.argv[2]):
        line = line.split("#")[0].strip()
        if line:
            r, x, arrow, y = line.split()
            ends = []
            for z in (x, y):
                n, s, v = re.match(r"(\d+)\.(\d+):(.*)", z).groups()
                d = (int(s), (int(n) + int(s)) // q)
                v = [int(c) for c in v.split(",")]
                assert len(v) == len(basis[d]), (z, basis[d])
                ends.append((d, v))
            seeds[int(r)].append((*ends, arrow == "->"))
    problems = 0
    for r in sorted(seeds):
        found, todo, seen = defaultdict(list), list(seeds[r]), set()
        while todo:
            (d, v), (e, w), spread = todo.pop()
            key = (d, tuple(v), e, tuple(w))
            if key in seen:
                continue
            seen.add(key)
            found[d, e].append((v, w))
            for m, (a, b) in degree.items() if spread else ():
                d2, e2 = (d[0] + a, d[1] + b), (e[0] + a, e[1] + b)
                if d2[1] > top:
                    continue
                move = lambda z, u, to: [
                    sum(c * maps[m].get((*z, basis[z][i]), [0] * len(basis.get(to, [])))[j] for i, c in enumerate(u))
                    for j in range(len(basis.get(to, [])))
                ]
                v2, w2 = move(d, v, d2), move(e, w, e2)
                v2, w2 = [c % p**4 for c in v2], [c % p**4 for c in w2]
                if any(v2) or any(w2):
                    todo.append(((d2, v2), (e2, w2), True))
        new = {}
        for (d, e), pairs in found.items():
            n, m = len(basis.get(d, [])), len(basis.get(e, []))
            # The graph: the lattice of all (x, y) with y = d_r(x) modulo what is zero.
            a, b = dead.get(d, []), dead.get(e, [])
            if m == 0:
                continue
            graph = lattice([[*v, *w] for v, w in pairs] + [[*x, *[0] * m] for x in a] + [[*[0] * n, *y] for y in b], n + m)
            below = [x[n:] for x in graph if not any(x[:n])]
            if length(below) != length(b):
                problems += 1
                print(f"PROBLEM d_{r}: {q*d[1]-d[0]}.{d[0]} -> {q*e[1]-e[0]}.{e[0]} is not well defined on E_{r}")
            image = lattice([w for _, w in pairs] + b, m)
            rank = length(b) - length(image)
            lost[d] += rank
            killed[e] += rank
            new[e] = lattice(new.get(e, []) + image, m)
        dead.update(new)
    print(f"# p={p}, checks that failed: {problems}")
    known = {}
    if len(sys.argv) > 3:
        for line in open(sys.argv[3]):
            line = line.split("#")[0].split()
            if line:
                known[int(line[0])] = int(line[1])
    rest = defaultdict(list)
    raw = defaultdict(int)
    for d in basis:
        n = q * d[1] - d[0]
        if d[0] > 1:
            raw[n] += full[d]
            left = full[d] - lost[d] - killed[d]
            assert left >= 0
            if left:
                rest[n].append((d[0], left))
    # Stem n is complete if no class of it, or of the stems next to it, lies above degree T.
    edge = min(q * top - s for s in range(2, 200) if any(k[0] >= s for k in basis)) - 1
    differ = 0
    for n in range(1, edge + 1):
        total = sum(x for _, x in rest[n])
        note = ""
        if n in known or known and n <= max(known):
            k = known.get(n, 0)
            note = "" if k == total else f"   KNOWN {k}"
            differ += k != total
        if raw[n] or note:
            print(n, "E2", raw[n], "left", total, " ".join(f"s={s}:{x}" for s, x in sorted(rest[n])), note)
    if known:
        print(f"# compared with the table in stems 1 to {max(known)}: {differ} differ")


main()
