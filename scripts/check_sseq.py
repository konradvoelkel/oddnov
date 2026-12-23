"""Ranks of the Adams E_2 term: oddnov against the program num_gens of sseq (lines n,s,rank).

At odd p, Ext over the Steenrod algebra is the sum over k of the E_2 term of the algebraic Novikov spectral
sequence, in filtration s + k (Ravenel, Theorem 4.4.3 (d) and 4.4.4)."""
import re, sys
from collections import Counter
text = open(sys.argv[1]).read().splitlines()
p, top = map(int, re.match(r"# p=(\d+) T=(\d+)", text[0]).groups()); q = 2 * p - 2
mine = Counter()
for l in text:
    w = l.split()
    if w[0] == "E":
        n, f = int(w[4]), int(w[5]); mine[n, f] += 1
        if len(w) > 7: mine[n - 1, f + int(w[7])] += 1
other = {}
for l in open(sys.argv[2]):
    if re.fullmatch(r"\d+,\d+,\d+\n?", l):
        n, f, r = map(int, l.split(",")); other[n, f] = r
# (n, f) is complete if every s <= f has t = (n + s)/q <= T; s = 0, t = 0 is not in the output of oddnov.
ok = [d for d in other if d[0] > 0 and d[0] + d[1] <= q * top]
bad = [(d, mine[d], other[d]) for d in ok if mine[d] != other[d]]
print(f"p={p}: {len(ok)} bidegrees to stem {max(d[0] for d in ok)}, filtration {max(d[1] for d in ok)}, total rank {sum(other[d] for d in ok)}; different: {len(bad)}", bad[:10])
