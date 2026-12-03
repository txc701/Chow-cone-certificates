import Mathlib

/-!
The mixed-term lemma (`P_s = q_s + s g_{s-1}` becomes more concentrated with `s`):
its three ingredients, as statements about real numbers and polynomials.

* `mixture_step`: the comparison of the two mixtures.
* `weight_condition`: `β (L-1) ≤ (1 + 2β')(L-2)` is the inequality `1 - w ≥ a (1 - w')`.
* `geom_identity`: `(1 + X) S_{L-1} = S_L + X S_{L-2}`, the identity behind
  `F + U_{L-1} = a U_L + (1-a) U_{L-2}`.
* `weight_augmented`, `weight_ordinary`, `weight_ordinary_three`: the condition holds
  in the augmented case, in the ordinary case for `s ≥ 4`, and for `s = 3`, `L ≥ 4`.
-/

open Finset Polynomial

namespace ChowTail

/-- Tail fractions: `x = τ(q_s)`, `y = τ(g_s)`, `gp = τ(g_{s-1})`, `qn = τ(q_{s+1})`.
`w`, `w'` are the mass shares of the `g`-part in `P_s`, `P_{s+1}`.
Then `τ(P_{s+1}) ≤ τ(P_s)`. -/
theorem mixture_step (x y gp qn a w w' : ℝ)
    (hyx : y ≤ x) (hgp : y ≤ gp) (hqn : qn ≤ a * x + (1 - a) * y)
    (hw0 : 0 ≤ w) (hw'1 : w' ≤ 1) (hweights : a * (1 - w') ≤ 1 - w) :
    (1 - w') * qn + w' * y ≤ (1 - w) * x + w * gp := by
  have h1 : (1 - w') * qn ≤ (1 - w') * (a * x + (1 - a) * y) :=
    mul_le_mul_of_nonneg_left hqn (by linarith)
  have h2 : w * y ≤ w * gp := mul_le_mul_of_nonneg_left hgp hw0
  nlinarith [mul_nonneg (sub_nonneg.mpr hweights) (sub_nonneg.mpr hyx)]

/-- With `1 - w = L / (L + β (L-1))`, `1 - w' = (L-1) / ((L-1) + β' (L-2))` and
`a = L / (2 (L-1))`, the inequality `a (1 - w') ≤ 1 - w` is `β (L-1) ≤ (1 + 2β') (L-2)`. -/
theorem weight_condition (L β β' : ℝ) (hL : 3 ≤ L) (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (h : β * (L - 1) ≤ (1 + 2 * β') * (L - 2)) :
    L / (2 * (L - 1)) * ((L - 1) / ((L - 1) + β' * (L - 2))) ≤ L / (L + β * (L - 1)) := by
  have h1 : (0 : ℝ) < L - 1 := by linarith
  have h2 : (0 : ℝ) < L - 2 := by linarith
  have d1 : (0 : ℝ) < (L - 1) + β' * (L - 2) := by nlinarith [mul_nonneg hβ' h2.le]
  have d2 : (0 : ℝ) < L + β * (L - 1) := by nlinarith [mul_nonneg hβ h1.le]
  have e : L / (2 * (L - 1)) * ((L - 1) / ((L - 1) + β' * (L - 2)))
      = L / (2 * ((L - 1) + β' * (L - 2))) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) d2]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L) (sub_nonneg.mpr h)]

/-- `(1 + X) (1 + X + ... + X^m) = (1 + X + ... + X^(m+1)) + X (1 + ... + X^(m-1))`. -/
theorem geom_identity (m : ℕ) :
    ((1 : ℝ[X]) + X) * ∑ i ∈ range (m + 1), X ^ i
      = ∑ i ∈ range (m + 2), X ^ i + X * ∑ i ∈ range m, X ^ i := by
  induction m with
  | zero => simp [sum_range_succ]
  | succ m ih =>
    rw [sum_range_succ _ (m + 1), mul_add, ih, sum_range_succ _ (m + 2), sum_range_succ _ m]
    ring

/-- Augmented case: `β = β' = 1`. -/
theorem weight_augmented (L : ℝ) (hL : 3 ≤ L) :
    (1 : ℝ) * (L - 1) ≤ (1 + 2 * 1) * (L - 2) := by linarith

/-- Derangement numbers are at least `9` from `n = 4` on. -/
theorem numDerangements_ge (k : ℕ) : 9 ≤ numDerangements (k + 4) ∧ 9 ≤ numDerangements (k + 5) := by
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have := numDerangements_add_two (k + 4)
    have e : k + 1 + 5 = k + 4 + 2 := by ring
    rw [e, this]
    nlinarith [ih.1, ih.2]

/-- Ordinary case, `s ≥ 4`: with `β = s d_{s-1} / d_s` and `β' = (s+1) d_s / d_{s+1}`,
`2 β ≤ 1 + 2 β'`; hence `β (L-1) ≤ (1 + 2β')(L-2)` for `L ≥ 3`. -/
theorem weight_ordinary (k : ℕ) (L : ℝ) (hL : 3 ≤ L) :
    let s := k + 4
    let β : ℝ := (s : ℝ) * numDerangements (s - 1) / numDerangements s
    let β' : ℝ := ((s : ℝ) + 1) * numDerangements s / numDerangements (s + 1)
    β * (L - 1) ≤ (1 + 2 * β') * (L - 2) := by
  intro s β β'
  have hd := numDerangements_ge k
  have hd1 : (9 : ℝ) ≤ numDerangements (k + 4) := by exact_mod_cast hd.1
  have hd2 : (9 : ℝ) ≤ numDerangements (k + 5) := by exact_mod_cast hd.2
  -- d_s = s d_{s-1} - (-1)^(s-1),  d_{s+1} = (s+1) d_s - (-1)^s
  have r1 : (numDerangements (k + 3 + 1) : ℤ) = ((k + 3 : ℕ) + 1) * (numDerangements (k + 3) : ℤ)
      - (-1) ^ (k + 3) := numDerangements_succ (k + 3)
  have r2 : (numDerangements (k + 4 + 1) : ℤ) = ((k + 4 : ℕ) + 1) * (numDerangements (k + 4) : ℤ)
      - (-1) ^ (k + 4) := numDerangements_succ (k + 4)
  have r1' : ((k : ℝ) + 4) * numDerangements (k + 3)
      = numDerangements (k + 4) + (-1) ^ (k + 3) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) r1
    push_cast at this
    linarith
  have r2' : ((k : ℝ) + 4 + 1) * numDerangements (k + 4)
      = numDerangements (k + 5) + (-1) ^ (k + 4) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) r2
    push_cast at this
    linarith
  have hne1 : (numDerangements (k + 4) : ℝ) ≠ 0 := by linarith
  have hne2 : (numDerangements (k + 5) : ℝ) ≠ 0 := by linarith
  have hβ : β = 1 + (-1) ^ (k + 3) / numDerangements (k + 4) := by
    change (((k + 4 : ℕ) : ℝ)) * (numDerangements (k + 3) : ℝ) / (numDerangements (k + 4) : ℝ) = _
    push_cast
    rw [r1']; field_simp
  have hβ' : β' = 1 + (-1) ^ (k + 4) / numDerangements (k + 5) := by
    change ((((k + 4 : ℕ) : ℝ)) + 1) * (numDerangements (k + 4) : ℝ) / (numDerangements (k + 5) : ℝ) = _
    push_cast
    rw [r2']; field_simp
  have b1 : |((-1 : ℝ)) ^ (k + 3) / numDerangements (k + 4)| ≤ 1 / 9 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by linarith)]
    exact one_div_le_one_div_of_le (by norm_num) hd1
  have b2 : |((-1 : ℝ)) ^ (k + 4) / numDerangements (k + 5)| ≤ 1 / 9 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by linarith)]
    exact one_div_le_one_div_of_le (by norm_num) hd2
  have c1 := abs_le.mp b1
  have c2 := abs_le.mp b2
  have key : 2 * β ≤ 1 + 2 * β' := by rw [hβ, hβ']; linarith [c1.1, c1.2, c2.1, c2.2]
  have hβpos : 0 ≤ 1 + 2 * β' := by rw [hβ']; linarith [c2.1]
  nlinarith [mul_nonneg hβpos (by linarith : (0 : ℝ) ≤ L - 3)]

/-- Ordinary case, `s = 3` (`β = 3/2`, `β' = 8/9`): the condition holds for `L ≥ 4`. -/
theorem weight_ordinary_three (L : ℝ) (hL : 4 ≤ L) :
    ((3 : ℝ) * numDerangements 2 / numDerangements 3) * (L - 1)
      ≤ (1 + 2 * ((4 : ℝ) * numDerangements 3 / numDerangements 4)) * (L - 2) := by
  have h2 : numDerangements 2 = 1 := by decide
  have h3 : numDerangements 3 = 2 := by decide
  have h4 : numDerangements 4 = 9 := by decide
  rw [h2, h3, h4]; norm_num; linarith

end ChowTail

#print axioms ChowTail.mixture_step
#print axioms ChowTail.weight_condition
#print axioms ChowTail.geom_identity
#print axioms ChowTail.weight_ordinary
#print axioms ChowTail.weight_ordinary_three
