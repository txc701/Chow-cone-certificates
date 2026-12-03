import Mathlib
import ChowTail.Families

/-!
# Checks: the definitions give the usual polynomials

The first derangement polynomials (by excedances) and the first Eulerian polynomials, computed
from the definitions by recurrence, and the polynomials of the uniform matroids of rank 3.
-/

open Finset Polynomial

namespace ChowTail

theorem C_two' : (C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat C 2

theorem C_three' : (C (3 : ℝ) : ℝ[X]) = 3 := map_ofNat C 3

theorem der_three : der 3 = X + X ^ 2 := by
  have h := der_succ 1
  rw [show der (1 + 1) = X from der_two, der_one, mul_zero, smul_zero, add_zero] at h
  show der (1 + 2) = X + X ^ 2
  rw [h]
  simp [Phi]; rw [C_two']; ring

theorem der_four : der 4 = X + 7 * X ^ 2 + X ^ 3 := by
  have h := der_succ 2
  rw [show der (2 + 1) = X + X ^ 2 from der_three, der_two] at h
  show der (2 + 2) = X + 7 * X ^ 2 + X ^ 3
  rw [h]
  simp [Phi, smul_eq_C_mul]; rw [C_two', C_three']; ring

theorem eulA_two : eulA 2 = X + X ^ 2 := by
  show eulA (0 + 2) = X + X ^ 2
  rw [eulA_succ, show eulA (0 + 1) = X from rfl]
  simp [Phi]; rw [C_two']; ring

theorem eulA_three : eulA 3 = X + 4 * X ^ 2 + X ^ 3 := by
  show eulA (1 + 2) = X + 4 * X ^ 2 + X ^ 3
  rw [eulA_succ, show eulA (1 + 1) = X + X ^ 2 from eulA_two]
  simp [Phi]; rw [C_three']; ring

/-- Rank 3, ordinary: the polynomial is `1 + (1 + C(n,2)) X + X^2`; for `n = 3` this is the
Eulerian polynomial `1 + 4 X + X^2`. -/
theorem uniform_rank_three (n : ℕ) :
    ∑ s ∈ range 3, (n.choose s : ℝ) • qOrd 3 s
      = 1 + C (1 + (n.choose 2 : ℝ)) * X + X ^ 2 := by
  simp only [sum_range_succ, sum_range_zero, qOrd, der_zero, der_one, der_two, S,
    Nat.choose_zero_right, Nat.choose_one_right]
  simp [smul_eq_C_mul]
  ring

end ChowTail

#print axioms ChowTail.der_four
#print axioms ChowTail.eulA_three
#print axioms ChowTail.uniform_rank_three
