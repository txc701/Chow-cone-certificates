import Mathlib
import ChowTail.Unimodal
import ChowTail.MixedTerms

/-!
# Layer 2a, continued: geometric sums and the trimming comparisons

`S L = 1 + X + ... + X^(L-1)`.  Two comparisons, both at ambient degree `L + 1`:
* `trim_two`:  `X * S L` is at least as concentrated as `S (L + 2)`;
* `trim_one`:  `(1 + X) * S (L + 1)` is at least as concentrated as `S (L + 2)`.
No lattice points are counted: `S (L + 2) = X * S L + (1 + X^(L+1))`, the two end points are
the least concentrated polynomial there is, and `(1 + X) S (L+1) = S (L+2) + X S L`.
-/

open Finset Polynomial

namespace ChowTail

/-- `S L = 1 + X + ... + X^(L-1)`. -/
noncomputable def S (L : ℕ) : ℝ[X] := ∑ i ∈ range L, X ^ i

theorem S_coeff (L i : ℕ) : (S L).coeff i = if i < L then 1 else 0 := by
  unfold S
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [sum_ite_eq]
  simp

theorem S_symUnimodal (L : ℕ) : SymUnimodal (S (L + 1)) L where
  vanish := fun j hj => by rw [S_coeff, if_neg (by omega)]
  symm := fun j hj => by rw [S_coeff, S_coeff, if_pos (by omega), if_pos (by omega)]
  mono := fun j hj => by rw [S_coeff, S_coeff, if_pos (by omega), if_pos (by omega)]
  nonneg := by rw [S_coeff, if_pos (by omega)]; norm_num

theorem mass_S (L : ℕ) : mass (S (L + 1)) L = (L : ℝ) + 1 := by
  unfold mass
  rw [sum_congr rfl (fun i hi => by rw [S_coeff, if_pos (mem_range.mp hi)])]
  simp

theorem S_succ_succ (L : ℕ) : S (L + 2) = X * S L + (1 + X ^ (L + 1)) := by
  unfold S
  have h : ∑ i ∈ range L, (X : ℝ[X]) ^ (i + 1) = X * ∑ i ∈ range L, X ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [sum_range_succ, sum_range_succ', h, pow_zero]
  ring

theorem one_add_X_mul_S (m : ℕ) : (1 + X) * S (m + 1) = S (m + 2) + X * S m := by
  unfold S; exact geom_identity m

/-- The polynomial `1 + X^D` has all its mass at the two ends: everything with nonnegative
coefficients is at least as concentrated. -/
theorem narrower_endpoints {p : ℝ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (D : ℕ) :
    Narrower p (1 + X ^ D) D := by
  intro k
  have hcoef : ∀ i, 0 ≤ ((1 : ℝ[X]) + X ^ D).coeff i := by
    intro i; rw [coeff_add, coeff_one, coeff_X_pow]; split_ifs <;> norm_num
  by_cases hk : k ≤ D
  · have he : tail (1 + X ^ D) D k = mass (1 + X ^ D) D := by
      apply tail_eq_mass_of_support
      intro i _ hne
      have hi0 : i = 0 ∨ i = D := by
        by_contra hcon
        push Not at hcon
        apply hne
        rw [coeff_add, coeff_one, coeff_X_pow, if_neg hcon.1, if_neg hcon.2]; ring
      rcases hi0 with h0 | hD
      · have : pos D i = -(D : ℤ) := by rw [h0]; unfold pos; simp
        rw [this, abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hk
      · have : pos D i = (D : ℤ) := by rw [hD]; unfold pos; ring
        rw [this, abs_of_nonneg (by positivity)]; exact_mod_cast hk
    rw [he]
    nlinarith [tail_le_mass hp D k, mass_nonneg hcoef D]
  · rw [tail_eq_zero_of_lt p D k (by omega), tail_eq_zero_of_lt _ D k (by omega)]; simp

theorem X_mul_S_coeff_nonneg (L : ℕ) : ∀ i, 0 ≤ (X * S L).coeff i := by
  intro i
  cases i with
  | zero => simp
  | succ j => rw [coeff_X_mul, S_coeff]; split_ifs <;> norm_num

/-- `X * S L` is at least as concentrated as `S (L + 2)`. -/
theorem trim_two (L : ℕ) : Narrower (X * S L) (S (L + 2)) (L + 1) := by
  rw [S_succ_succ]
  exact Narrower.self_add (narrower_endpoints (X_mul_S_coeff_nonneg L) (L + 1))

/-- `(1 + X) * S (L + 1)` is at least as concentrated as `S (L + 2)`. -/
theorem trim_one (L : ℕ) : Narrower ((1 + X) * S (L + 1)) (S (L + 2)) (L + 1) := by
  rw [one_add_X_mul_S]
  exact Narrower.add_self (trim_two L)

end ChowTail

#print axioms ChowTail.trim_two
#print axioms ChowTail.trim_one
#print axioms ChowTail.S_symUnimodal
