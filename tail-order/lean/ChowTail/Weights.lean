import Mathlib
import ChowTail.Checks

/-!
# Layer 3, second part: the mixed-term steps for the two families

`Fam.P_reg` reduces the regular step `P_{s+1} ≽ P_s` of the mixed terms
`P_s = q_s + s g_{s-1}` to an inequality (W) between masses.  Here (W) is proved
* for the Eulerian family, always (`weight_eulA`);
* for the derangement family, except for `(t, m) = (2, 0)` (`weight_der`), which is the
  step `P_3 → P_4` at rank 6.  That step is checked directly (`P_exceptional`):
  `P_4 = P_3 + 7 (X^2 + X^3)` and the increment sits at the two central positions.

Hence the hypothesis `hPreg` of `paving_tail_family` holds for both families
(`hPreg_aug`, `hPreg_ord`).  The module also records that all terms have nonnegative
coefficients.
-/

open Finset Polynomial

namespace ChowTail

/-! ### Nonnegative coefficients -/

theorem coeff_mul_nonneg {p q : ℝ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) :
    ∀ i, 0 ≤ (p * q).coeff i := by
  intro i
  rw [coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

theorem S_coeff_nonneg (L i : ℕ) : 0 ≤ (S L).coeff i := by
  rw [S_coeff]; split_ifs <;> norm_num

theorem X_coeff_nonneg (i : ℕ) : 0 ≤ (X : ℝ[X]).coeff i := by
  rw [coeff_X]; split_ifs <;> norm_num

theorem der_coeff_nonneg (s i : ℕ) : 0 ≤ (der s).coeff i := (der_su s).coeff_nonneg i

theorem eulA_coeff_nonneg (s i : ℕ) : 0 ≤ (eulA s).coeff i := by
  cases s with
  | zero =>
    show 0 ≤ (1 : ℝ[X]).coeff i
    rw [coeff_one]; split_ifs <;> norm_num
  | succ t => exact (eulA_su t).coeff_nonneg i

theorem qOrd_nonneg (r s i : ℕ) : 0 ≤ (qOrd r s).coeff i :=
  coeff_mul_nonneg (der_coeff_nonneg s) (S_coeff_nonneg _) i

theorem gOrd_nonneg (r s i : ℕ) : 0 ≤ (gOrd r s).coeff i :=
  coeff_mul_nonneg (coeff_mul_nonneg X_coeff_nonneg (der_coeff_nonneg s)) (S_coeff_nonneg _) i

theorem qAug_nonneg (r s i : ℕ) : 0 ≤ (qAug r s).coeff i := by
  unfold qAug
  split_ifs
  · exact S_coeff_nonneg _ i
  · exact coeff_mul_nonneg (eulA_coeff_nonneg s) (S_coeff_nonneg _) i

theorem gAug_nonneg (r s i : ℕ) : 0 ≤ (gAug r s).coeff i := by
  unfold gAug
  split_ifs
  · exact coeff_mul_nonneg X_coeff_nonneg (S_coeff_nonneg _) i
  · exact coeff_mul_nonneg (coeff_mul_nonneg X_coeff_nonneg (eulA_coeff_nonneg s))
      (S_coeff_nonneg _) i

/-! ### The weight inequality -/

/-- (W) for the Eulerian family: the masses are factorials and (W) reads `m + 2 ≤ 3 (m + 1)`. -/
theorem weight_eulA (t m : ℕ) (ht : 1 ≤ t) :
    ((t : ℝ) + 1) * mass (eulA t) (t + 1) * mass (eulA (t + 2)) (t + 2 + 1) * ((m : ℝ) + 2)
      ≤ mass (eulA (t + 1)) (t + 1 + 1) * mass (eulA (t + 2)) (t + 2 + 1) * ((m : ℝ) + 1)
        + 2 * ((t : ℝ) + 2) * mass (eulA (t + 1)) (t + 1 + 1) ^ 2 * ((m : ℝ) + 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have e0 : mass (eulA (u + 1)) (u + 1 + 1) = ((u + 1).factorial : ℝ) := eulA_mass u
  have e1 : mass (eulA (u + 1 + 1)) (u + 1 + 1 + 1) = ((u + 2).factorial : ℝ) := eulA_mass (u + 1)
  have e2 : mass (eulA (u + 1 + 2)) (u + 1 + 2 + 1) = ((u + 3).factorial : ℝ) := eulA_mass (u + 2)
  have f1 : ((u + 2).factorial : ℝ) = ((u : ℝ) + 2) * ((u + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ (u + 1)]; push_cast; ring
  have f2 : ((u + 3).factorial : ℝ) = ((u : ℝ) + 3) * ((u + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ (u + 2)]; push_cast; ring
  rw [e0, e1, e2, f2, f1]
  push_cast
  have hF : (0 : ℝ) ≤ ((u + 1).factorial : ℝ) := by positivity
  have hu : (0 : ℝ) ≤ (u : ℝ) := by positivity
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have key : 0 ≤ ((u : ℝ) + 2) ^ 2 * ((u : ℝ) + 3) * ((u + 1).factorial : ℝ) ^ 2
      * (2 * (m : ℝ) + 1) := by positivity
  nlinarith [key]

/-- (W) in terms of `a = d_{t+1}`, `b = d_{t+2}`, `σ = (-1)^t`. -/
theorem weight_real (T D0 A B σ M : ℝ) (h1 : (T + 1) * D0 = A + σ) (h2 : (T + 2) * A = B - σ)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hσ : σ = -1 ∨ (σ = 1 ∧ B * (M + 2) + 2 * A * (M + 1) ≤ A * B * (2 * M + 1))) :
    (T + 1) * D0 * B * (M + 2) ≤ A * B * (M + 1) + 2 * (T + 2) * A ^ 2 * (M + 1) := by
  have e1 : (T + 1) * D0 * B * (M + 2) = (A + σ) * B * (M + 2) := by rw [← h1]
  have e2 : 2 * (T + 2) * A ^ 2 * (M + 1) = 2 * (B - σ) * A * (M + 1) := by rw [← h2]; ring
  rw [e1, e2]
  rcases hσ with h | ⟨h, hh⟩
  · rw [h]
    nlinarith [mul_nonneg hA hB, mul_nonneg hA hM, mul_nonneg hB hM,
      mul_nonneg (mul_nonneg hA hB) hM]
  · rw [h]; nlinarith [hh]

/-- (W) for the derangement family, except for `(t, m) = (2, 0)`. -/
theorem weight_der (t m : ℕ) (ht : 2 ≤ t) (hex : ¬ (t = 2 ∧ m = 0)) :
    ((t : ℝ) + 1) * mass (der t) t * mass (der (t + 2)) (t + 2) * ((m : ℝ) + 2)
      ≤ mass (der (t + 1)) (t + 1) * mass (der (t + 2)) (t + 2) * ((m : ℝ) + 1)
        + 2 * ((t : ℝ) + 2) * mass (der (t + 1)) (t + 1) ^ 2 * ((m : ℝ) + 1) := by
  rw [der_mass t, der_mass (t + 1), der_mass (t + 2)]
  have r1 : (numDerangements (t + 1) : ℤ)
      = ((t : ℤ) + 1) * (numDerangements t : ℤ) - (-1) ^ t := numDerangements_succ t
  have r2 : (numDerangements (t + 2) : ℤ)
      = (((t + 1 : ℕ) : ℤ) + 1) * (numDerangements (t + 1) : ℤ) - (-1) ^ (t + 1) :=
    numDerangements_succ (t + 1)
  have h1 : ((t : ℝ) + 1) * (numDerangements t : ℝ)
      = (numDerangements (t + 1) : ℝ) + (-1) ^ t := by
    have := congrArg (fun z : ℤ => (z : ℝ)) r1
    push_cast at this
    linarith
  have h2 : ((t : ℝ) + 2) * (numDerangements (t + 1) : ℝ)
      = (numDerangements (t + 2) : ℝ) - (-1) ^ t := by
    have := congrArg (fun z : ℤ => (z : ℝ)) r2
    push_cast at this
    rw [pow_succ] at this
    linarith
  have hM : (0 : ℝ) ≤ (m : ℝ) := by positivity
  refine weight_real (t : ℝ) (numDerangements t) (numDerangements (t + 1))
    (numDerangements (t + 2)) ((-1) ^ t) (m : ℝ) h1 h2 hM (by positivity) (by positivity) ?_
  rcases neg_one_pow_eq_or ℝ t with hs | hs
  · right
    refine ⟨hs, ?_⟩
    rcases Nat.eq_or_lt_of_le ht with h2' | h3
    · subst h2'
      have hm : m ≠ 0 := fun h => hex ⟨rfl, h⟩
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      have d3 : numDerangements (2 + 1) = 2 := by decide
      have d4 : numDerangements (2 + 2) = 9 := by decide
      rw [d3, d4]
      push_cast
      nlinarith
    · have h9 := numDerangements_ge (t - 3)
      rw [show t - 3 + 4 = t + 1 by omega, show t - 3 + 5 = t + 2 by omega] at h9
      have hA9 : (9 : ℝ) ≤ (numDerangements (t + 1) : ℝ) := by exact_mod_cast h9.1
      have hB9 : (9 : ℝ) ≤ (numDerangements (t + 2) : ℝ) := by exact_mod_cast h9.2
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hA9) (sub_nonneg.mpr hB9)) hM,
        mul_nonneg (sub_nonneg.mpr hA9) (sub_nonneg.mpr hB9),
        mul_nonneg (sub_nonneg.mpr hA9) hM, mul_nonneg (sub_nonneg.mpr hB9) hM]
  · left; exact hs

/-! ### The exceptional step: ordinary case, rank 6 -/

/-- At odd ambient degree, a polynomial supported on the two central positions is at least as
concentrated as any polynomial with nonnegative coefficients. -/
theorem narrower_of_centre {p q : ℝ[X]} {D : ℕ} (hD : D % 2 = 1)
    (hp : ∀ i, i ≤ D → p.coeff i ≠ 0 → |pos D i| ≤ 1)
    (hp0 : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) : Narrower p q D := by
  intro k
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have odd : ∀ i, (1 : ℤ) ≤ |pos D i| := by
      intro i
      have hne : pos D i ≠ 0 := by unfold pos; omega
      exact Int.one_le_abs hne
    have e1 : tail p D k = mass p D :=
      tail_eq_mass_of_support p D k (fun i _ _ => by have := odd i; omega)
    have e2 : tail q D k = mass q D :=
      tail_eq_mass_of_support q D k (fun i _ _ => by have := odd i; omega)
    rw [e1, e2]; exact le_of_eq (mul_comm _ _)
  · have e1 : tail p D k = 0 := by
      unfold tail
      refine sum_eq_zero fun i hi => ?_
      by_cases hc : p.coeff i = 0
      · simp [hc]
      · have := hp i (by have := mem_range.mp hi; omega) hc
        rw [if_neg (by omega)]
    rw [e1, zero_mul]
    exact mul_nonneg (tail_nonneg hq D k) (mass_nonneg hp0 D)

theorem S_zero : S 0 = 0 := by simp [S]

theorem S_one : S 1 = 1 := by simp [S]

theorem S_two : S 2 = 1 + X := by simp [S, sum_range_succ]

theorem S_three : S 3 = 1 + X + X ^ 2 := by simp [S, sum_range_succ]

/-- Ordinary case, rank 6: `P_4 = X + 12 X^2 + 12 X^3 + X^4` is at least as concentrated as
`P_3 = X + 5 X^2 + 5 X^3 + X^4`. -/
theorem P_exceptional (a b : ℝ) (ha : a = 4) (hb : b = 3) :
    Narrower (qOrd 6 4 + a • gOrd 6 3) (qOrd 6 3 + b • gOrd 6 2) 5 := by
  subst ha hb
  have q4 : qOrd 6 4 = X + 8 * X ^ 2 + 8 * X ^ 3 + X ^ 4 := by
    show der 4 * S 2 = _
    rw [der_four, S_two]; ring
  have g3 : gOrd 6 3 = X ^ 2 + X ^ 3 := by
    show X * der 3 * S 1 = _
    rw [der_three, S_one]; ring
  have q3 : qOrd 6 3 = X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 := by
    show der 3 * S 3 = _
    rw [der_three, S_three]; ring
  have g2 : gOrd 6 2 = X ^ 2 + X ^ 3 := by
    show X * der 2 * S 2 = _
    rw [der_two, S_two]; ring
  have e : qOrd 6 4 + (4 : ℝ) • gOrd 6 3
      = (qOrd 6 3 + (3 : ℝ) • gOrd 6 2) + (7 : ℝ) • (X ^ 2 + X ^ 3) := by
    rw [q4, g3, q3, g2, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, map_ofNat C 4,
      map_ofNat C 3, map_ofNat C 7]
    ring
  rw [e]
  refine Narrower.add_self (Narrower.smul_left 7 (by norm_num) ?_)
  refine narrower_of_centre (by norm_num) ?_ ?_ ?_
  · intro i hi hne
    interval_cases i
    · exact absurd (by simp [coeff_X_pow]) hne
    · exact absurd (by simp [coeff_X_pow]) hne
    · unfold pos; rw [abs_le]; constructor <;> norm_num
    · unfold pos; rw [abs_le]; constructor <;> norm_num
    · exact absurd (by simp [coeff_X_pow]) hne
    · exact absurd (by simp [coeff_X_pow]) hne
  · intro i
    rw [coeff_add, coeff_X_pow, coeff_X_pow]
    split_ifs <;> norm_num
  · intro i
    rw [coeff_add, coeff_smul, smul_eq_mul]
    exact add_nonneg (qOrd_nonneg 6 3 i) (mul_nonneg (by norm_num) (gOrd_nonneg 6 2 i))

/-! ### The regular steps of the mixed terms -/

/-- Augmented case: all regular steps. -/
theorem hPreg_aug (ρ : ℕ) : ∀ s, 1 < s → s + 2 < ρ + 3 →
    Narrower (qAug (ρ + 3) (s + 1) + ((s : ℝ) + 1) • gAug (ρ + 3) s)
      (qAug (ρ + 3) s + (s : ℝ) • gAug (ρ + 3) (s - 1)) (ρ + 2 + 1) := by
  intro s hs1 hs2
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, t + 1 + m = ρ := ⟨ρ - (t + 1), by omega⟩
  have hT := terms_aug ρ
  have h := eulA_fam.P_reg t m (by omega) (weight_eulA t m (by omega))
  rw [hT.q_reg (t + 1 + 1) (m + 1) (by omega) (by omega), hT.g_reg (t + 1) m (by omega) hm,
    hT.q_reg (t + 1) (m + 2) (by omega) (by omega), Nat.add_sub_cancel,
    hT.g_reg t (m + 1) (by omega) (by omega)]
  push_cast
  exact h.of_eq rfl rfl (by omega)

/-- Ordinary case: all regular steps, the exceptional one included. -/
theorem hPreg_ord (ρ : ℕ) : ∀ s, 2 < s → s + 2 < ρ + 3 →
    Narrower (qOrd (ρ + 3) (s + 1) + ((s : ℝ) + 1) • gOrd (ρ + 3) s)
      (qOrd (ρ + 3) s + (s : ℝ) • gOrd (ρ + 3) (s - 1)) (ρ + 2) := by
  intro s hs1 hs2
  by_cases hex : s = 3 ∧ ρ = 3
  · obtain ⟨rfl, rfl⟩ := hex
    exact P_exceptional _ _ (by norm_num) (by norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, t + 1 + m = ρ := ⟨ρ - (t + 1), by omega⟩
    have hT := terms_ord ρ
    have h := der_fam.P_reg t m (by omega) (weight_der t m (by omega) (by omega))
    rw [hT.q_reg (t + 1 + 1) (m + 1) (by omega) (by omega), hT.g_reg (t + 1) m (by omega) hm,
      hT.q_reg (t + 1) (m + 2) (by omega) (by omega), Nat.add_sub_cancel,
      hT.g_reg t (m + 1) (by omega) (by omega)]
    push_cast
    exact h.of_eq rfl rfl (by omega)

end ChowTail

#print axioms ChowTail.weight_eulA
#print axioms ChowTail.weight_der
#print axioms ChowTail.P_exceptional
#print axioms ChowTail.hPreg_aug
#print axioms ChowTail.hPreg_ord
#print axioms ChowTail.qOrd_nonneg
#print axioms ChowTail.gAug_nonneg
