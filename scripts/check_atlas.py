"""The p-parts of the stable stems in data/atlas.yaml against im J (line 1) plus what stems.py leaves.

check_atlas.py ATLAS OUTPUT STEMS: the length of the p-part of every integral cell of classical_stable."""
import re, sys
from collections import defaultdict
import yaml
atlas = yaml.load(open(sys.argv[1]), Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
text = open(sys.argv[2]).read().splitlines()
p = int(re.match(r"# p=(\d+)", text[0])[1])
line1 = {}
for l in text:
    w = l.split()
    if w[0] == "G" and w[1] == "1":
        line1[int(w[3])] = int(w[4])
        t, e = int(w[2]), 1
        while t % p == 0: t //= p; e += 1
        assert e == int(w[4]), "line 1 is not the image of J"
left = {int(l.split()[0]): int(l.split()[4]) for l in open(sys.argv[3]) if re.match(r"\d+ E2", l)}
seen, bad = {}, []
def cells():
    for e in atlas["entries"] + atlas["tables"]:
        if e.get("atlas") != "classical_stable" or (e.get("base") or {}).get("id", "integral") != "integral": continue
        loc = (e.get("localization") or {}).get("at")
        for c in e.get("cells") or [e]:
            k, v = (c.get("source") or {}).get("k"), (c.get("value") or {}).get("latex")
            if isinstance(k, int) and v and "?" not in v and k > 0 and loc in (None, p): yield e["id"], k, v
for i, k, v in cells():
    n = 0
    for order, power in re.findall(r"\\mathbb\{Z\}/(\d+)(?:\)\^\{?(\d+))?", v):
        o = int(order)
        while o % p == 0: o //= p; n += int(power or 1)
    mine = line1.get(k, 0) + left.get(k, 0)
    seen[k] = 1
    if mine != n: bad.append((i, k, v, mine))
print(f"p={p}: {len(seen)} stems ({min(seen)} to {max(seen)}) compared, different: {len(bad)}", bad[:8])
