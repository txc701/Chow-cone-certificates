import Mathlib
import ChowTail.KIdentity

/-!
# Layer 3, last part: the statement for paving matroids, explicit polynomials

For a paving matroid `M` of rank `r = ρ + 3` on `n` points with hyperplanes `H`, put
`J_s = ∑_H C(|H|, s)`.  The decomposition of the Chow polynomial (outside Lean) reads

  `H_M = ∑_{s ≤ r-2} C(n, s) q_s + ∑_{s ≤ r-3} J_s g_s`,

with `q_s = d_s S_{r-s}`, `g_s = X d_s S_{r-2-s}` in the ordinary case and
`q_0 = S_{r+1}`, `q_s = X A_s S_{r-s}`, `g_0 = X S_{r-1}`, `g_s = X (X A_s) S_{r-2-s}` in the
augmented case; for the Boolean matroid of rank `r` it is `∑_{s<r} C(r, s) q_s`.

`paving_tail_ordinary`, `paving_tail_augmented`: for every `n ≥ r` and every sequence `J` with
* `J_s ≥ (s + 1) C(n, s + 1)` for `s ≤ r - 3`, and
* `J_s C(r-1, s+1) ≤ J_{s+1} C(r-1, s)` for `s + 1 ≤ r - 3`,
the polynomial above is at least as concentrated as the Boolean one.  No hypothesis on the
polynomials is left: both families, their masses, the comparisons, the mixed-term steps
(including the exceptional step at rank 6) and the K-identities are proved in the library.
-/

open Finset Polynomial

namespace ChowTail

/-- **Paving matroids, ordinary Chow polynomial, rank `r = ρ + 3`.** -/
theorem paving_tail_ordinary (ρ n : ℕ) (hn : ρ + 3 ≤ n) (J : ℕ → ℝ)
    (hJ : ∀ s < ρ + 1, ((s : ℝ) + 1) * (n.choose (s + 1) : ℝ) ≤ J s)
    (hu : ∀ s, s + 1 < ρ + 1 →
      J s * ((ρ + 2).choose (s + 1) : ℝ) ≤ J (s + 1) * ((ρ + 2).choose s : ℝ)) :
    Narrower
      (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qOrd (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gOrd (ρ + 3) s)
      (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qOrd (ρ + 3) s) (ρ + 2) :=
  paving_tail_family der_fam (terms_ord ρ) n hn J (qOrd_nonneg (ρ + 3)) (gOrd_nonneg (ρ + 3))
    (hK_ord ρ) (hPreg_ord ρ) hJ hu

/-- **Paving matroids, augmented Chow polynomial, rank `r = ρ + 3`.** -/
theorem paving_tail_augmented (ρ n : ℕ) (hn : ρ + 3 ≤ n) (J : ℕ → ℝ)
    (hJ : ∀ s < ρ + 1, ((s : ℝ) + 1) * (n.choose (s + 1) : ℝ) ≤ J s)
    (hu : ∀ s, s + 1 < ρ + 1 →
      J s * ((ρ + 2).choose (s + 1) : ℝ) ≤ J (s + 1) * ((ρ + 2).choose s : ℝ)) :
    Narrower
      (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qAug (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gAug (ρ + 3) s)
      (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qAug (ρ + 3) s) (ρ + 3) :=
  paving_tail_family eulA_fam (terms_aug ρ) n hn J (qAug_nonneg (ρ + 3)) (gAug_nonneg (ρ + 3))
    (hK_aug ρ) (hPreg_aug ρ) hJ hu

end ChowTail

#print axioms ChowTail.paving_tail_ordinary
#print axioms ChowTail.paving_tail_augmented
