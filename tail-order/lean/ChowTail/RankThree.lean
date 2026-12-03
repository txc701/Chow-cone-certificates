import Mathlib

/-!
Rank-three core plus coloops: the deduction of the tail inequality from the deletion formula
and the orderings of the components (second follow-up, section 3, "complete the deletion proof").

A component is a pair (mass `m`, tail mass `t`) for a fixed cutoff; it may come from a signed
polynomial.  "`X` is at least as concentrated as `Y`" is `tX * mY ≤ tY * mX`.
-/

open Finset

namespace ChowTail

/-- Transitivity through a component of positive mass. -/
theorem conc_trans (m1 t1 m2 t2 m3 t3 : ℝ) (h2 : 0 < m2) (h1 : 0 ≤ m1) (h3 : 0 ≤ m3)
    (a : t1 * m2 ≤ t2 * m1) (b : t2 * m3 ≤ t3 * m2) : t1 * m3 ≤ t3 * m1 := by
  have h : m2 * (t1 * m3) ≤ m2 * (t3 * m1) := by
    nlinarith [mul_le_mul_of_nonneg_right a h3, mul_le_mul_of_nonneg_right b h1]
  exact le_of_mul_le_mul_left h h2

/-- **Deletion increment.**  `Δ = D + (c - 2) J + (j₀ - c + 1) T` with `c ≥ 2` lines through the
deleted point.  If `D` and `J` are at least as concentrated as `T`, so is `Δ`
(no sign condition on the coefficient of `T`: subtracting a multiple of `T` keeps the bound). -/
theorem increment_conc (mD tD mJ tJ mT tT c j0 : ℝ) (hc : 2 ≤ c)
    (hD : tD * mT ≤ tT * mD) (hJ : tJ * mT ≤ tT * mJ) :
    (tD + (c - 2) * tJ + (j0 - c + 1) * tT) * mT
      ≤ tT * (mD + (c - 2) * mJ + (j0 - c + 1) * mT) := by
  have h := mul_le_mul_of_nonneg_left hJ (by linarith : (0 : ℝ) ≤ c - 2)
  nlinarith [h, hD]

/-- **Assembly over the deletions.**  Start from the Boolean polynomial (mass `MB > 0`, tail mass
`TB`) and add increments `i ∈ s` of mass `m i ≥ 0` and tail mass `t i`.  If every increment is at
least as concentrated as a reference component `T` of positive mass, and `T` is at least as
concentrated as the Boolean polynomial, the sum is at least as concentrated as the Boolean one. -/
theorem core_assembly {ι : Type*} (s : Finset ι) (m t : ι → ℝ) (MB TB mT tT : ℝ)
    (hmT : 0 < mT) (hMB : 0 ≤ MB) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hinc : ∀ i ∈ s, t i * mT ≤ tT * m i) (hT : tT * MB ≤ TB * mT) :
    (TB + ∑ i ∈ s, t i) * MB ≤ TB * (MB + ∑ i ∈ s, m i) := by
  have h : ∀ i ∈ s, t i * MB ≤ TB * m i := fun i hi =>
    conc_trans (m i) (t i) mT tT MB TB hmT (hm i hi) hMB (hinc i hi) hT
  have hs : (∑ i ∈ s, t i) * MB ≤ TB * ∑ i ∈ s, m i := by
    rw [sum_mul, mul_sum]; exact sum_le_sum h
  linarith

/-- Strict version: if moreover one increment has positive mass and `T` is strictly more
concentrated than the Boolean polynomial, the inequality is strict. -/
theorem core_assembly_strict {ι : Type*} (s : Finset ι) (m t : ι → ℝ) (MB TB mT tT : ℝ)
    (hmT : 0 < mT) (hMB : 0 < MB) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hinc : ∀ i ∈ s, t i * mT ≤ tT * m i) (hT : tT * MB < TB * mT)
    (hpos : ∃ i ∈ s, 0 < m i) :
    (TB + ∑ i ∈ s, t i) * MB < TB * (MB + ∑ i ∈ s, m i) := by
  have hle : ∀ i ∈ s, t i * MB ≤ TB * m i := fun i hi =>
    conc_trans (m i) (t i) mT tT MB TB hmT (hm i hi) hMB.le (hinc i hi) hT.le
  obtain ⟨i0, hi0, hm0⟩ := hpos
  have hlt : t i0 * MB < TB * m i0 := by
    have a := hinc i0 hi0
    have h : mT * (t i0 * MB) < mT * (TB * m i0) := by
      nlinarith [mul_le_mul_of_nonneg_right a hMB.le, mul_lt_mul_of_pos_right hT hm0]
    exact lt_of_mul_lt_mul_left h hmT.le
  have hs : (∑ i ∈ s, t i) * MB < TB * ∑ i ∈ s, m i := by
    rw [sum_mul, mul_sum]; exact sum_lt_sum hle ⟨i0, hi0, hlt⟩
  linarith

end ChowTail

#print axioms ChowTail.conc_trans
#print axioms ChowTail.increment_conc
#print axioms ChowTail.core_assembly
#print axioms ChowTail.core_assembly_strict
