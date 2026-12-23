# Tables

One file for each prime, the output of `oddnov P T`, packed with gzip.

| File | t ≤ T | Complete to stem |
|---|---|---|
| `3.txt.gz` | 69 | 231 |
| `5.txt.gz` | 113 | 864 |
| `7.txt.gz` | 185 | 2,176 |
| `11.txt.gz` | 329 | 6,538 |
| `13.txt.gz` | 432 | 10,322 |
| `17.txt.gz` | 573 | 18,298 |
| `19.txt.gz` | 659 | 23,688 |
| `23.txt.gz` | 812 | 35,698 |

They were computed on 2026-12-23 by an earlier version (commit `fea9dff`). The present version gives the same files for p = 3 and p = 11;
`scripts/check.sh data` compares it with all of them in a shorter range; README, section "Checks", says how
far the two were compared at all.

The first line has p, T and the precision R. The degree t is the internal degree divided by 2p - 2, so the stem is (2p - 2) t - s. The other lines:

| Line | |
|---|---|
| `E s t k stem filtration name` | an element of E_2 of the algebraic Novikov spectral sequence, in I^k/I^(k+1), with Adams filtration s + k |
| `E s t k stem filtration name r k' name'` | the same with its differential d_r and the target, up to a unit |
| `G s t stem exponents` | Ext^{s,(2p-2)t} over BP_*BP is the sum of the groups Z/p^e |
| `P s t name : c name + ...` | p times an element of E_infinity, in Ext |
| `M by s t name : c name + ...` | the same for the product with the class `by`; the tables have α_1 and β_1 |

The case t = 0 is left out. A name `v^J[s;t;i]` is an address in the resolution of this run, not an invariant.
**These are E_2-terms.** Nothing here says which classes survive in the Adams-Novikov spectral sequence.

Licence: CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>.
