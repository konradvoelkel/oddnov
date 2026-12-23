# oddnov

A program for the **algebraic Novikov spectral sequence at any odd prime p, with all its differentials**, and for what it converges to: the E₂-term of the
Adams-Novikov spectral sequence of the sphere, Ext over BP_\*BP, with its products by p, α₁, β₁ and other chosen classes. The method is Guozhen Wang's.

Tables for the primes 3 to 23 are in [`data/`](data/README.md). Each took between one and three minutes and at most 3.3 GB.

The program computes no Adams-Novikov differential, so **it does not give the stable stems**.

## Where the ideas come from

**The method is Guozhen Wang's**: take a minimal resolution over P = BP_\*BP/I, lift it to BP_\*BP, filter by powers of I = (p, v₁, v₂, …), and read off E₂ and all
differentials with the Curtis algorithm. This is his paper [Wang] and his program [MinimalResolution](https://github.com/pouiyter/MinimalResolution). Eva Belmont and he ran it at p = 3;
their [data](https://github.com/ebelmont/ANSS_data), described in [BS, section 3], are used here as a check. If you use this program, please cite [Wang].

**The lift by integer matrices** modulo p^R, in the coordinates of the logarithm, is that of [algnov](https://github.com/konradvoelkel/algnov), the program for p = 2; its
[NOTE.md](https://github.com/konradvoelkel/algnov/blob/main/NOTE.md) has the statements and proofs, and says who else had parts of it.

**What is done differently here.** The resolution, its lift and the matrices of the spectral sequence are found in one pass; and the powers of ℓ₁ are treated by the binomial formula. Both are explained
below. We have not searched the literature for them and do not claim that they are new. If you know them from somewhere, please tell us, and we will cite it.

**Code.** All code was written for this repository. None was copied from Wang's program, from algnov or from sseq.

**Who wrote it.** The program and this text were written by Claude (Anthropic) for Konrad Völkel, who set the task and is responsible for the repository. It grew out of the
[Atlas of Spheres](https://spheres.konradvoelkel.com), whose [pages for the odd primes](https://spheres.konradvoelkel.com/ext/odd/) show the tables. No expert has reviewed it; what
supports the results are the assertions and comparisons below.

## Use

Needs a current stable Rust and nothing else. The scripts need Python 3.

```bash
cargo build --release
```

```bash
ODDNOV_THREADS=4 target/release/oddnov 5 100 > 5.txt
```

This is p = 5 with internal degree at most 100 (2p - 2). `ODDNOV_THREADS` is the number of threads (1 if not given); the output does not depend on it. The lines are described in
[`data/README.md`](data/README.md). A third argument is the precision R, 0 for the program's own choice; after it come further classes to multiply by, as `STEM.S`:

```bash
target/release/oddnov 3 48 0 26.2 74.2 82.2 > 3.txt
```

```bash
python3 scripts/stems.py 3.txt scripts/seeds-3.txt scripts/known-3.txt
```

The second command takes the published differentials of `scripts/seeds-3.txt`, multiplies them by permanent classes, and lists upper bounds for the 3-primary stable stems next to
Ravenel's table. It finds no differential of its own.

### Time and memory

The tables were computed by a version that kept everything in memory. The present one drops what is no longer needed. Its output was the same in every case compared, and its processor time too:

| p | t ≤ | Before | Now |
|---|---|---|---|
| 11 | 220 | 190 MB | 75 MB |
| 11 | 329 | 2.2 GB | 698 MB |
| 3 | 69 | 1.5 GB | 824 MB |
| 7 | 185 | 2.6 GB | 1.1 GB |
| 13 | 312 | 443 MB | 158 MB |
| 13 | 369 | 1198 MB | 354 MB |

**Less memory for large p.** Two options cut the memory about in half, for about 1.8 times the processor time:

- `ODDNOV_PRODUCTS=0` computes only the products with α₁ and `ODDNOV_PRODUCTS=1` only those with β₁. The two outputs differ only in their lines `M`, and
  `cat A.txt; grep '^M' B.txt` gives the output of one run with both. With α₁ alone only one degree of the resolution is kept beside the values, instead of p.
- The kept values are stored as p^v and the bytes of the rest; most are divisible by a high power of p. This is always on.

`ODDNOV_MEMORY=1` reports after each batch of degrees what is in memory.

| p | t ≤ | Before | α₁ only | β₁ only |
|---|---|---|---|---|
| 17 | 540 | 592 MB | 222 MB | 311 MB |
| 17 | 573 | 792 MB | 291 MB | 416 MB |
| 23 | 697 | 281 MB | 104 MB | 141 MB |

(One thread each, on a machine with other work; the same output in every case.)

`python3 scripts/far.py P FIRST_T --minutes 60 --gigabytes 32` looks for the largest range within limits: short runs, a fit, then the long one, each limited by the system (Linux with systemd).

## How it works

### Degrees

All degrees of v_i and t_i are divided by q = 2(p-1): |v_i| = |t_i| = (p^i - 1)/(p - 1), so 1, 4, 13, 40 at p = 3 and 1, 6, 31, 156
at p = 5. A class in Ext^s, degree t has stem qt - s; a class of the algebraic Novikov spectral sequence in I^k/I^(k+1) has Adams
filtration s + k. d_r raises k by r - 1. The output for t <= T is complete in the stems n with n + s <= qT for all s that occur.

### Resolution, lift and spectral sequence

L = Z_(p)[l_1, l_2, ...] = Z_(p)[q_1, q_2, ...], q_i = v_i/p, contains A = BP_*, and I^k = A ∩ p^k L: a sum of c_J v^J lies in p^k L iff
val(c_J) + |J| >= k for all J. l_n = q_n + sum_{0<i<n} p^(p^i - 1) l_i q_{n-i}^(p^i) and eta_R(l_n) = sum_{0<=i<=n} l_i t_{n-i}^(p^i).

A map of cofree comodules is given by its values delta_y(t^E x) in A, and on primitives by d(l^E x) = sum_y delta_y(eta_R(l)^E x) y; D'D = 0 iff
d'd = 0. In eta_R(l)^E = t^E + sum c l^F t^G every other term has |G| < |E|. So if delta_y is known below degree t, then in degree t

   d_y = N_y + delta_y,    N_y known,    and d_{s-1} (N_y + delta_y) = 0

is one linear equation. The complex L⊗X is split exact for t > 0, and N_y contributes values in A, so elimination with unit pivots modulo p^R
gives delta_y with values in A (asserted). Modulo p, the matrix of d in degree t is that of the resolution over P = BP_*BP/I. Where its kernel is
larger than the image of d_{s-1}, a generator is added. **So the minimal resolution over P, its lift and the matrices are found in one
pass, and no product or coproduct of the reduced powers is computed.** Chain maps (products) solve the same equation with a right side.

The filtration of A⊗X by I^k is the p-adic one of L⊗X, and the spectral sequence is found by reducing the elements p^k q^J x, from large to
small k, by the first term of their boundary. The digits modulo p^R decide all d_r with r <= R. Ext is read off the classes with no
differentials and p times each of them.

With eta_R(l_1) = l_1 + t_1 one has d(l_1^a E) = sum_i binom(a, i) l_1^i phi_{a-i}(E), so only the monomials without l_1 need the right unit. Boundaries are
stored as runs under multiplication by v_0 = p, and only their entries that are not 0.

### Digits

d_r is seen only if R > r, and from t = p^2 + 3p + 1 on there are differentials of length p. So R is at least 2p + 2 if it is not given, and integers have
as many 64-bit words as p^R needs. The program stops ("R is too small") if classes in s and s + 1 of the same degree are R or more filtrations apart.

### One sweep

The program goes through the degrees once: the resolution, the spectral sequence and the products into degree t. A product by a class of degree b needs the
degrees t and t - b only, so d, the images, the boundaries and the maps are kept for a window as long as the largest b (p, if no other class is given). To the end stay only the
values delta and phi of the resolution and of each map.

### What is asserted

dd = 0 and that chain maps commute with d, modulo p^R; corrections have values in A; the filtration is preserved; line 1 is the image of J
(`check_atlas.py`); where the digits suffice, the groups are computed a second time as elementary divisors of d on A⊗X.

## How it was checked

| Check | Result |
|---|---|
| Line 1, line 2, and all lines to stem (p² + p)(2p - 2), against theorems (`check_formulas.py`: [Ravenel], 5.2.6, 5.4.1 with [MRW], and 4.4.20) | equal in every table, but for one degree at p = 3, stem 48, s = 4, where 4.4.20 disagrees with p. 279 f. of the same book |
| Ranks of the Adams E₂-term, against the independent program [sseq](https://github.com/SpectralSequences/sseq) (`check_sseq.py`) | no difference, in the ranges below |
| p = 3, against the data of Belmont and Wang: classes and differentials by stem, filtration, s and r (`check_belmont_wang.py`) | equal for t ≤ 39; from there on the other data stop at filtration 38 to 40 |
| Two values of R | the same output: p = 3, t ≤ 36, R = 24 and 35; p = 5, t ≤ 70, R = 18 and 24 |
| Stable stems, with the published differentials in `scripts/seeds-*.txt` | p = 3: [Ravenel], Table A3.4, in every stem to 108 but 107; p = 5: Table A3.5 in every stem to 404 |

The ranges of the comparison with `sseq` (at p ≥ 5 in its Adem basis; its Milnor basis failed for us at p ≥ 7):

| p | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 |
|---|---|---|---|---|---|---|---|---|
| stem ≤ | 120 | 700 | 1530 | 3300 | 5200 | 1700 | 2200 | 3200 |
| filtration ≤ | 45 | 80 | 60 | 30 | 32 | 45 | 45 | 45 |

**What was not checked.** At every prime the tables go further than the comparison with `sseq`. That comparison counts classes; it says nothing about products or about the order of the groups. Outside the
theorems above and, at p = 3, the data of Belmont and Wang, there are for these only the assertions of the program.

`cargo test --release` runs small cases against the theorems for lines 1 and 2, and `scripts/check.sh data` compares short runs with the tables.

## Limits

The case t = 0 is left out. The names `v^J[s;t;i]` are addresses in this resolution, not invariants: another choice of generators gives other names.

## References

- [BS] E. Belmont, K. Shimomura, *Beta families arising from a v₂⁹ self map on S/(3,v₁⁸)*, [arXiv:2109.01059](https://arxiv.org/abs/2109.01059).
- [MRW] H. R. Miller, D. C. Ravenel, W. S. Wilson, *Periodic phenomena in the Adams-Novikov spectral sequence*, Ann. of Math. 106 (1977), 469–516.
- [Ravenel] D. C. Ravenel, *Complex cobordism and stable homotopy groups of spheres*, 2nd ed., AMS Chelsea, 2004.
- [Wang] G. Wang, *Computations of the Adams-Novikov E₂-term*, Chinese Ann. Math. Ser. B 42 (2021), 551–560, [doi:10.1007/s11401-021-0277-2](https://doi.org/10.1007/s11401-021-0277-2).

## Licence

Code and texts: Apache License 2.0 ([`LICENSE`](LICENSE)). Tables in `data/`: CC BY 4.0.
