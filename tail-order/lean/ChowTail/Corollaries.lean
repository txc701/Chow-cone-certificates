import Mathlib
import ChowTail.PavingPoly

/-!
# Corollaries: expectations, central moments, low ranks

* `Narrower.expect_le`: if `p` is at least as concentrated as `q`, then for every nondecreasing
  `f` the `p`-average of `f(|2i - D|)` is at most the `q`-average (cross-multiplied; the
  quotient form is `Narrower.expect_div_le`).
* `Narrower.moment_le`: the same for the even central moments `∑ p_i (2i - D)^(2j)`.
  Odd central moments of a palindromic polynomial vanish, so this is the form in which the
  tail order gives the moment inequalities conjectured by Cheng and Lin.
* `paving_expect_ordinary`, `paving_expect_augmented`, `paving_moment_ordinary`,
  `paving_moment_augmented`: the corollary for the paving polynomials.
* `uniform_tail_ordinary_all`, `uniform_tail_augmented_all`: the statement for uniform matroids
  for every rank `r ≥ 1` (ranks 1 and 2 are checked directly).
-/

open Finset Polynomial

namespace ChowTail

/-! ### Expectations of nondecreasing functions of the distance to the centre -/

/-- `∑_{i ≤ D} p_i f(|2i - D|)`. -/
noncomputable def expect (f : ℕ → ℝ) (p : ℝ[X]) (D : ℕ) : ℝ :=
  ∑ i ∈ range (D + 1), p.coeff i * f (pos D i).natAbs

theorem telescope_up (f : ℕ → ℝ) (M a : ℕ) (h : a ≤ M) :
    ∑ k ∈ range M, (if k + 1 ≤ a then f (k + 1) - f k else 0) = f a - f 0 := by
  induction M with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ M ih =>
    rw [sum_range_succ]
    by_cases ha : a ≤ M
    · rw [ih ha, if_neg (by omega), add_zero]
    · have haM : a = M + 1 := by omega
      subst haM
      have hz : ∑ k ∈ range M, (if k + 1 ≤ M + 1 then f (k + 1) - f k else 0) = f M - f 0 := by
        rw [← sum_range_sub f M]
        refine sum_congr rfl fun k hk => ?_
        rw [if_pos (by have := mem_range.mp hk; omega)]
      rw [hz, if_pos le_rfl]; ring

/-- Summation by parts: the weighted sum of `f` in terms of the tails. -/
theorem expect_eq (f : ℕ → ℝ) (p : ℝ[X]) (D : ℕ) :
    expect f p D = f 0 * mass p D + ∑ k ∈ range D, (f (k + 1) - f k) * tail p D (k + 1) := by
  have h1 : ∀ i ∈ range (D + 1), p.coeff i * f (pos D i).natAbs
      = f 0 * p.coeff i + ∑ k ∈ range D,
          (f (k + 1) - f k) * (if ((k + 1 : ℕ) : ℤ) ≤ |pos D i| then p.coeff i else 0) := by
    intro i hi
    have hi' : i ≤ D := by have := mem_range.mp hi; omega
    have e : ((pos D i).natAbs : ℤ) = |pos D i| := Int.natCast_natAbs _
    have ha : (pos D i).natAbs ≤ D := by
      have h := abs_pos_le D i hi'
      omega
    have key := telescope_up f D (pos D i).natAbs ha
    have h2 : ∑ k ∈ range D,
        (f (k + 1) - f k) * (if ((k + 1 : ℕ) : ℤ) ≤ |pos D i| then p.coeff i else 0)
        = p.coeff i
          * ∑ k ∈ range D, (if k + 1 ≤ (pos D i).natAbs then f (k + 1) - f k else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      by_cases hc : k + 1 ≤ (pos D i).natAbs
      · rw [if_pos hc, if_pos (by omega)]; ring
      · rw [if_neg hc, if_neg (by omega)]; ring
    rw [h2, key]; ring
  have e1 : ∑ i ∈ range (D + 1), f 0 * p.coeff i = f 0 * mass p D := by
    unfold mass; rw [mul_sum]
  have e2 : ∑ i ∈ range (D + 1), ∑ k ∈ range D,
      (f (k + 1) - f k) * (if ((k + 1 : ℕ) : ℤ) ≤ |pos D i| then p.coeff i else 0)
      = ∑ k ∈ range D, (f (k + 1) - f k) * tail p D (k + 1) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    unfold tail; rw [mul_sum]
  unfold expect
  rw [sum_congr rfl h1, sum_add_distrib, e1, e2]

/-- **Expectations.**  If `p` is at least as concentrated as `q` and `f` is nondecreasing, then
`E_p f(|2i - D|) ≤ E_q f(|2i - D|)`, in cross-multiplied form. -/
theorem Narrower.expect_le {p q : ℝ[X]} {D : ℕ} (h : Narrower p q D) (f : ℕ → ℝ)
    (hf : ∀ k, f k ≤ f (k + 1)) :
    expect f p D * mass q D ≤ expect f q D * mass p D := by
  rw [expect_eq, expect_eq, add_mul, add_mul, sum_mul, sum_mul]
  have hterm : ∀ k ∈ range D, (f (k + 1) - f k) * tail p D (k + 1) * mass q D
      ≤ (f (k + 1) - f k) * tail q D (k + 1) * mass p D := by
    intro k _
    have h1 := h (k + 1)
    have hk := sub_nonneg.mpr (hf k)
    nlinarith [mul_le_mul_of_nonneg_left h1 hk]
  have hs := sum_le_sum hterm
  have e : f 0 * mass p D * mass q D = f 0 * mass q D * mass p D := by ring
  linarith

/-- The same as an inequality between averages. -/
theorem Narrower.expect_div_le {p q : ℝ[X]} {D : ℕ} (h : Narrower p q D) (f : ℕ → ℝ)
    (hf : ∀ k, f k ≤ f (k + 1)) (hp : 0 < mass p D) (hq : 0 < mass q D) :
    expect f p D / mass p D ≤ expect f q D / mass q D := by
  rw [div_le_div_iff₀ hp hq]
  exact h.expect_le f hf

/-- Even central moment, in doubled coordinates: `∑_{i ≤ D} p_i (2i - D)^(2j)`. -/
noncomputable def moment (j : ℕ) (p : ℝ[X]) (D : ℕ) : ℝ :=
  ∑ i ∈ range (D + 1), p.coeff i * ((pos D i : ℤ) : ℝ) ^ (2 * j)

theorem moment_eq_expect (j : ℕ) (p : ℝ[X]) (D : ℕ) :
    moment j p D = expect (fun m => (m : ℝ) ^ (2 * j)) p D := by
  unfold moment expect
  refine sum_congr rfl fun i _ => ?_
  have e : (((pos D i).natAbs : ℕ) : ℝ) = |((pos D i : ℤ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  show p.coeff i * ((pos D i : ℤ) : ℝ) ^ (2 * j) = p.coeff i * (((pos D i).natAbs : ℕ) : ℝ) ^ (2 * j)
  rw [e, pow_mul, pow_mul, sq_abs]

/-- **Even central moments.**  If `p` is at least as concentrated as `q`, every even central
moment of `p` is at most that of `q` (cross-multiplied by the masses). -/
theorem Narrower.moment_le {p q : ℝ[X]} {D : ℕ} (h : Narrower p q D) (j : ℕ) :
    moment j p D * mass q D ≤ moment j q D * mass p D := by
  rw [moment_eq_expect, moment_eq_expect]
  refine h.expect_le _ fun k => ?_
  have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact pow_le_pow_left₀ (by positivity) hk _

/-! ### The corollary for paving matroids -/

theorem paving_expect_ordinary (ρ n : ℕ) (hn : ρ + 3 ≤ n) (J : ℕ → ℝ)
    (hJ : ∀ s < ρ + 1, ((s : ℝ) + 1) * (n.choose (s + 1) : ℝ) ≤ J s)
    (hu : ∀ s, s + 1 < ρ + 1 →
      J s * ((ρ + 2).choose (s + 1) : ℝ) ≤ J (s + 1) * ((ρ + 2).choose s : ℝ))
    (f : ℕ → ℝ) (hf : ∀ k, f k ≤ f (k + 1)) :
    expect f (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qOrd (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gOrd (ρ + 3) s) (ρ + 2)
      * mass (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qOrd (ρ + 3) s) (ρ + 2)
    ≤ expect f (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qOrd (ρ + 3) s) (ρ + 2)
      * mass (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qOrd (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gOrd (ρ + 3) s) (ρ + 2) :=
  (paving_tail_ordinary ρ n hn J hJ hu).expect_le f hf

theorem paving_expect_augmented (ρ n : ℕ) (hn : ρ + 3 ≤ n) (J : ℕ → ℝ)
    (hJ : ∀ s < ρ + 1, ((s : ℝ) + 1) * (n.choose (s + 1) : ℝ) ≤ J s)
    (hu : ∀ s, s + 1 < ρ + 1 →
      J s * ((ρ + 2).choose (s + 1) : ℝ) ≤ J (s + 1) * ((ρ + 2).choose s : ℝ))
    (f : ℕ → ℝ) (hf : ∀ k, f k ≤ f (k + 1)) :
    expect f (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qAug (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gAug (ρ + 3) s) (ρ + 3)
      * mass (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qAug (ρ + 3) s) (ρ + 3)
    ≤ expect f (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qAug (ρ + 3) s) (ρ + 3)
      * mass (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qAug (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gAug (ρ + 3) s) (ρ + 3) :=
  (paving_tail_augmented ρ n hn J hJ hu).expect_le f hf

theorem paving_moment_ordinary (ρ n : ℕ) (hn : ρ + 3 ≤ n) (J : ℕ → ℝ)
    (hJ : ∀ s < ρ + 1, ((s : ℝ) + 1) * (n.choose (s + 1) : ℝ) ≤ J s)
    (hu : ∀ s, s + 1 < ρ + 1 →
      J s * ((ρ + 2).choose (s + 1) : ℝ) ≤ J (s + 1) * ((ρ + 2).choose s : ℝ)) (j : ℕ) :
    moment j (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qOrd (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gOrd (ρ + 3) s) (ρ + 2)
      * mass (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qOrd (ρ + 3) s) (ρ + 2)
    ≤ moment j (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qOrd (ρ + 3) s) (ρ + 2)
      * mass (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qOrd (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gOrd (ρ + 3) s) (ρ + 2) :=
  (paving_tail_ordinary ρ n hn J hJ hu).moment_le j

theorem paving_moment_augmented (ρ n : ℕ) (hn : ρ + 3 ≤ n) (J : ℕ → ℝ)
    (hJ : ∀ s < ρ + 1, ((s : ℝ) + 1) * (n.choose (s + 1) : ℝ) ≤ J s)
    (hu : ∀ s, s + 1 < ρ + 1 →
      J s * ((ρ + 2).choose (s + 1) : ℝ) ≤ J (s + 1) * ((ρ + 2).choose s : ℝ)) (j : ℕ) :
    moment j (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qAug (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gAug (ρ + 3) s) (ρ + 3)
      * mass (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qAug (ρ + 3) s) (ρ + 3)
    ≤ moment j (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qAug (ρ + 3) s) (ρ + 3)
      * mass (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qAug (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gAug (ρ + 3) s) (ρ + 3) :=
  (paving_tail_augmented ρ n hn J hJ hu).moment_le j

/-! ### Uniform matroids of every rank -/

/-- A polynomial supported at the exact centre is at least as concentrated as any polynomial
with nonnegative coefficients. -/
theorem narrower_of_exact_centre {p q : ℝ[X]} {D : ℕ}
    (hp : ∀ i, i ≤ D → p.coeff i ≠ 0 → pos D i = 0)
    (hp0 : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) : Narrower p q D := by
  intro k
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [tail_zero_cutoff, tail_zero_cutoff]; exact le_of_eq (mul_comm _ _)
  · have e1 : tail p D k = 0 := by
      unfold tail
      refine sum_eq_zero fun i hi => ?_
      by_cases hc : p.coeff i = 0
      · simp [hc]
      · have h0 := hp i (by have := mem_range.mp hi; omega) hc
        rw [if_neg (by rw [h0, abs_zero]; omega)]
    rw [e1, zero_mul]
    exact mul_nonneg (tail_nonneg hq D k) (mass_nonneg hp0 D)

/-- **Uniform matroids, ordinary Chow polynomial, every rank `r ≥ 1` and every `n ≥ r`.** -/
theorem uniform_tail_ordinary_all (r n : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) :
    Narrower (∑ s ∈ range r, (n.choose s : ℝ) • qOrd r s)
      (∑ s ∈ range r, (r.choose s : ℝ) • qOrd r s) (r - 1) := by
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · have key : ∀ m : ℕ, ∑ s ∈ range r, (m.choose s : ℝ) • qOrd r s = qOrd r 0 := by
      intro m
      interval_cases r
      · rw [sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_smul]
      · have q1 : qOrd 2 1 = 0 := by
          show der 1 * S (2 - 1) = 0
          rw [der_one, zero_mul]
        rw [sum_range_succ, sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_smul, q1,
          smul_zero, add_zero]
    rw [key n, key r]; exact Narrower.refl _ _
  · obtain ⟨ρ, rfl⟩ : ∃ ρ, r = ρ + 3 := ⟨r - 3, by omega⟩
    exact uniform_tail_ordinary ρ n hn

/-- **Uniform matroids, augmented Chow polynomial, every rank `r ≥ 1` and every `n ≥ r`.** -/
theorem uniform_tail_augmented_all (r n : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) :
    Narrower (∑ s ∈ range r, (n.choose s : ℝ) • qAug r s)
      (∑ s ∈ range r, (r.choose s : ℝ) • qAug r s) r := by
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · interval_cases r
    · rw [sum_range_one, sum_range_one, Nat.choose_zero_right, Nat.choose_zero_right]
      exact Narrower.refl _ _
    · have q1 : qAug 2 1 = X := by
        show (if (1 : ℕ) = 0 then S (2 + 1) else eulA 1 * S (2 - 1)) = X
        rw [if_neg (by norm_num), eulA_one, show (2 : ℕ) - 1 = 1 from rfl, S_one, mul_one]
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
      rw [sum_range_succ, sum_range_one, sum_range_succ, sum_range_one, Nat.choose_zero_right,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_one_right, q1]
      have e : ((1 : ℕ) : ℝ) • qAug 2 0 + ((2 + m : ℕ) : ℝ) • (X : ℝ[X])
          = (((1 : ℕ) : ℝ) • qAug 2 0 + ((2 : ℕ) : ℝ) • (X : ℝ[X])) + (m : ℝ) • (X : ℝ[X]) := by
        rw [Nat.cast_add, add_smul, add_assoc]
      rw [e]
      refine Narrower.add_self (Narrower.smul_left _ (by positivity) ?_)
      refine narrower_of_exact_centre ?_ X_coeff_nonneg ?_
      · intro i hi hne
        have hi1 : i = 1 := by
          by_contra h
          exact hne (by rw [coeff_X, if_neg (Ne.symm h)])
        subst hi1
        unfold pos; norm_num
      · intro i
        rw [coeff_add, coeff_smul, coeff_smul]
        exact add_nonneg (smul_nonneg (by positivity) (qAug_nonneg 2 0 i))
          (smul_nonneg (by positivity) (X_coeff_nonneg i))
  · obtain ⟨ρ, rfl⟩ : ∃ ρ, r = ρ + 3 := ⟨r - 3, by omega⟩
    exact uniform_tail_augmented ρ n hn

end ChowTail

#print axioms ChowTail.Narrower.expect_le
#print axioms ChowTail.Narrower.moment_le
#print axioms ChowTail.paving_expect_ordinary
#print axioms ChowTail.paving_moment_augmented
#print axioms ChowTail.uniform_tail_ordinary_all
#print axioms ChowTail.uniform_tail_augmented_all
