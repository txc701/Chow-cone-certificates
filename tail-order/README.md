# Central tail order for Chow polynomials: Lean library and exact checks

Status: added in release `v1.3` (3 December 2026). The manuscript in this repository is the one
of release `v1.2` and does not yet contain the corresponding sections.

## The statements

For a loopless matroid `M` of positive rank `r`, normalize the coefficients of its Chow polynomial (and of
its augmented Chow polynomial) to a probability distribution. The *tail order* holds for `M` if,
for both polynomials, every central tail probability `Pr(|X - centre| >= k/2)` is at most the
corresponding one for the Boolean matroid of rank `r`. It implies the comparison of `E f(X)` for
every convex `f`, hence Conjecture 3.14 of Cheng and Lin for `M` and every `k`.

The tail order is proved, in every positive rank, for uniform matroids, paving matroids, direct sums of
rank-two uniform matroids and coloops, and direct sums of a simple rank-three matroid and coloops
(so for every loopless matroid of rank one, two, or three). Whether it holds for every loopless
matroid of positive rank is open. The written proofs are in the manuscript sections in preparation.

## What Lean checks (`lean/ChowTail`, 26 modules, 527 theorems)

Lean 4 `v4.32.2` with the Mathlib pinned in `../lean`. No `sorry`, no `native_decide`.
`lean/BuildLog.txt` is the output of the last full build: no error, no warning, and 149 axiom
reports that list only `propext`, `Classical.choice`, `Quot.sound`.

The library contains no matroid, lattice of flats or Chow ring. It proves the comparisons between
the explicit polynomials to which the four classes reduce (`Narrower p q D`: `p` has smaller
central tail fractions than `q` for ambient degree `D`):

| Class | Lean statements |
|---|---|
| Uniform | `uniform_tail_ordinary_eul`, `uniform_tail_augmented_ref` |
| Paving | `paving_tail_ordinary_blocks_eul`, `paving_tail_augmented_blocks_ref` (for every family of blocks with the incidence properties of the hyperplanes of a paving matroid) |
| Sums of lines | `sumLinesOrd_tail`, `sumLinesAug_tail`, and `_monotone`, `_balance`, `_one_line`, `_balanced` |
| Rank-three core | `core_tail_ordinary`, `core_tail_augmented_ref` |
| From tails to expectations and even moments | `Narrower.expect_le`, `Narrower.moment_le` |

No real-rootedness or interlacing is used.

Outside Lean, proved in the text only: that these explicit polynomials are the Chow polynomials
of the matroids in question (the formulas of Ferroni, Matherne, Stevens and Vecchi, the
semi-small decomposition of Braden, Huh, Matherne, Proudfoot and Wang, and the identities derived
from them), and that the polynomials defined in the library by recurrences are the Eulerian and
derangement polynomials. The comparison between uniform matroids on `n + 1` and `n` points is
formal only in an abstract form, for rank at least 3 (`uniform_tail_family`).

**Review.** A separate AI system (Codex) rebuilt the library, scanned the axioms of all its
theorems, compared the main formal statements with the text and tested the matroid identities
on finite examples with separately written programs. No person has compared the Lean statements
with the text, and the proofs have not been refereed.

Build (about 10 minutes, after `lake exe cache get` in `../lean`):

```
sh tail-order/lean/build.sh lean Skeleton MixedTerms RankThree PolyTail Unimodal Geom Chain Mixed Family Phi Families Checks Weights KIdentity PavingPoly Corollaries SetSystem Hyperplanes CoreOrd BinEul CoreAug Reference Transform LinesAug LinesOrd LinesWeights
```

## Exact checks (`checks/`, Python 3, standard library only)

These are tests, not proofs. Run from inside `checks/`.

* `text_checks.py [RMAX] [SEED]`: 205 statements and formulas of the text, tagged by statement,
  and 8 deliberately false variants that must be detected. Matroid statements are tested against
  Chow polynomials computed from lattices of flats. Logs for seeds 1 and 2: 85,508 and 85,254
  checks, no failure.
* `semismall_check.py`: the semi-small recursions, the line lemma and the deletion increments on
  30 matroids (1,218 checks, no failure); uses `indep.py`.
* `run2.py SEED COUNT`: tests both polynomials on a sample that includes matroids outside the
  four classes. With `python3 run2.py 1 1500` (log included) the sample has 1,400 random entries
  on at most ten points and thirteen named examples, two of them on eleven points. The 1,413
  entries have ranks 3 to 6; 1,073 are not paving, which is not the same as lying outside all
  four classes. All 2,826 comparisons pass. The sample is not a list up to isomorphism.
