# oddnov

The algebraic Novikov spectral sequence and Ext over BP_*BP at an odd prime p, with multiplication by p and by any
permanent class. A prototype. The method is that of [algnov](https://github.com/konradvoelkel/algnov) (its NOTE.md),
written anew without anything special to p = 2; no code is shared. No dependencies. `ODDNOV_THREADS` sets the number of threads (1 if not given); the output
does not depend on it.

    cargo build --release
    target/release/oddnov 3 48 0 26.2 74.2 82.2 > 3-48.txt      # p = 3, t <= 48, products by beta_2, beta_5, beta_{6/3}
    python3 scripts/stems.py 3-48.txt scripts/seeds-3.txt scripts/known-3.txt

## 1. Degrees

All degrees of v_i and t_i are divided by q = 2(p-1): |v_i| = |t_i| = (p^i - 1)/(p - 1), so 1, 4, 13, 40 at p = 3 and 1, 6, 31, 156
at p = 5. A class in Ext^s, degree t has stem qt - s; a class of the algebraic Novikov spectral sequence in I^k/I^(k+1) has Adams
filtration s + k. d_r raises k by r - 1. The output for t <= T is complete in the stems n with n + s <= qT for all s that occur.

## 2. Method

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

**The digits.** d_r is seen only if R > r, and from t = p^2 + 3p + 1 on there are differentials of length p. So R is at least 2p + 2 if it is not given, and integers have
as many 64-bit words as p^R needs. The program stops ("R is too small") if classes in s and s + 1 of the same degree are R or more filtrations apart.
Older versions, with one word and without this test, missed differentials at p = 17, 19 and 23 silently.

**One sweep.** The program goes through the degrees once: the resolution, the spectral sequence and the products into degree t. A product by a class of degree b needs the
degrees t and t - b only, so d, the images, the boundaries and the maps are kept for a window as long as the largest b (p, if no other class is given). To the end stay only the
values delta and phi of the resolution and of each map. This takes about a third of the memory of the version before (branch point a1e9893), with the same output and
processor time.

## 3. What is asserted

dd = 0 and that chain maps commute with d, modulo p^R; corrections have values in A; the filtration is preserved; line 1 is the image of J
(`check_atlas.py`); where the digits suffice, the groups are computed a second time as elementary divisors of d on A⊗X.

## 4. Checks

| Check | Result |
|---|---|
| Adams E_2, ranks, against `sseq` | p = 3 to stem 120, filtration 45: 5520 bidegrees; p = 5 to stem 200, filtration 40: 8200; no difference (`check_sseq.py`) |
| the same in the Adem basis of `sseq` (its Milnor basis fails with an index error at p >= 7) | see the table below; no difference |
| Lines 1 and 2, and all lines to stem (p^2 + p)q, against Ravenel's Theorems 5.2.6, 5.4.1 and 4.4.20 (`check_formulas.py`) | equal at every prime from 3 to 23, but for the last degree of Theorem 4.4.20 at p = 3, where the book contradicts itself (p. 279 f.) |
| p = 3 against Belmont and Wang's data (`ebelmont/ANSS_data`), classes and differentials by stem, filtration, s and r | equal for t <= 39; from there on the other data stop at filtration 38 to 40 |
| two values of R | the same output: p = 3, T = 36, R = 24 and 35; p = 5, T = 70, R = 18 and 24 |
| Stable stems, with the published differentials of `scripts/seeds-*.txt` | p = 3: Ravenel's Table A3.4 in every stem to 108 but 107; p = 5: Table A3.5 in every stem to 404 |

## 5. Time and memory

`scripts/far.py P FIRST_T --minutes 60 --gigabytes 32` finds the largest range within limits: short runs, a fit, then the long one, each limited by the system.

| p | T | R | processor time | memory | memory before the one sweep |
|---|---|---|---|---|---|
| 11 | 220 | 32 | 7.1 s | 75 MB | 190 MB |
| 13 | 312 | 30 | | 158 MB | 443 MB |
| 13 | 369 | 30 | | 354 MB | 1198 MB |

## 6. Limits

The case t = 0 is left out. The names v^J[s;t;i] are addresses in this
resolution, not invariants. `scripts/stems.py` computes no differential: it takes published ones and multiplies them by permanent classes.
