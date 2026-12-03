import Mathlib
import ChowTail.Geom

/-!
# Layer 2c, first part: single steps of the chains

A family `c s` of polynomials, `c s` symmetric unimodal of ambient degree `s + ε`, with
* (F1) `c (s+1)` at least as concentrated as `(1 + X) * c s`      (forward comparison),
* (F2) `X * c s` at least as concentrated as `(1 + X) * c (s+1)`  (reverse comparison).
For Eulerian and derangement polynomials both follow from the interlacing of roots; here they
are hypotheses.  From them, with the convolution lemma and the trimming comparisons:
* `q_step`:   `c (s+1) * S (m+1)` is at least as concentrated as `c s * S (m+2)`;
* `g_step`:   the same after multiplication by `X`;
* `gq_same`:  `X * c s * S (m+1)` is at least as concentrated as `c s * S (m+3)`;
* `gq_next`:  `X * c s * S (m+1)` is at least as concentrated as `c (s+1) * S (m+2)`.
These are the single steps of the orderings assumed in `paving_tail_poly`.
-/

open Finset Polynomial

namespace ChowTail

/-- Nonnegative coefficients, vanishing beyond `D`. -/
structure Adm (p : ℝ[X]) (D : ℕ) : Prop where
  vanish : ∀ i, D < i → p.coeff i = 0
  nonneg : ∀ i, 0 ≤ p.coeff i

theorem SymUnimodal.adm {u : ℝ[X]} {E : ℕ} (h : SymUnimodal u E) : Adm u E :=
  ⟨h.vanish, h.coeff_nonneg⟩

theorem Adm.mul {p u : ℝ[X]} {D E : ℕ} (hp : Adm p D) (hu : Adm u E) : Adm (p * u) (D + E) where
  vanish := by
    intro n hn
    rw [coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hsum := mem_antidiagonal.mp hx
    by_cases h1 : D < x.1
    · rw [hp.vanish x.1 h1]; ring
    · rw [hu.vanish x.2 (by omega)]; ring
  nonneg := by
    intro n
    rw [coeff_mul]
    exact sum_nonneg fun x _ => mul_nonneg (hp.nonneg _) (hu.nonneg _)

theorem Adm.of_eq {p : ℝ[X]} {D D' : ℕ} (h : Adm p D) (hD : D = D') : Adm p D' := hD ▸ h

theorem Adm.mass_nonneg {p : ℝ[X]} {D : ℕ} (h : Adm p D) : 0 ≤ mass p D :=
  ChowTail.mass_nonneg h.nonneg D

theorem mass_mul_pos {p u : ℝ[X]} {D E : ℕ} (hp : Adm p D) (hu : Adm u E)
    (h1 : 0 < mass p D) (h2 : 0 < mass u E) : 0 < mass (p * u) (D + E) := by
  rw [mass_mul p u D E hp.vanish hu.vanish]; exact mul_pos h1 h2

theorem Narrower.of_eq {p q p' q' : ℝ[X]} {D D' : ℕ} (h : Narrower p q D)
    (hp : p = p') (hq : q = q') (hD : D = D') : Narrower p' q' D' := by
  subst hp hq hD; exact h

theorem symUnimodal_X : SymUnimodal (X : ℝ[X]) 2 where
  vanish := fun j hj => by rw [coeff_X, if_neg (by omega)]
  symm := fun j hj => by interval_cases j <;> simp [coeff_X]
  mono := fun j hj => by
    have : j = 0 := by omega
    subst this; simp [coeff_X]
  nonneg := by simp [coeff_X]

theorem symUnimodal_one_add_X : SymUnimodal ((1 : ℝ[X]) + X) 1 where
  vanish := fun j hj => by
    rw [coeff_add, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega)]; ring
  symm := fun j hj => by interval_cases j <;> simp [coeff_one, coeff_X]
  mono := fun j hj => absurd hj (by omega)
  nonneg := by simp [coeff_one, coeff_X]

theorem mass_one_add_X : mass ((1 : ℝ[X]) + X) 1 = 2 := by
  unfold mass
  rw [sum_range_succ, sum_range_one]
  simp [coeff_one, coeff_X]
  norm_num

theorem mass_X : mass (X : ℝ[X]) 2 = 1 := by
  unfold mass
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  simp [coeff_X]

theorem mass_S_pos (m : ℕ) : 0 < mass (S (m + 1)) m := by
  rw [mass_S]; positivity

/-- **Step of the `q`-chain.** -/
theorem q_step (c : ℕ → ℝ[X]) (ε s m : ℕ)
    (h0 : SymUnimodal (c s) (s + ε)) (h1 : SymUnimodal (c (s + 1)) (s + 1 + ε))
    (hpos : 0 < mass (c s) (s + ε))
    (hF1 : Narrower (c (s + 1)) ((1 + X) * c s) (s + 1 + ε)) :
    Narrower (c (s + 1) * S (m + 1)) (c s * S (m + 2)) (s + ε + m + 1) := by
  have a1 : Adm ((1 + X) * c s) (s + 1 + ε) :=
    (symUnimodal_one_add_X.adm.mul h0.adm).of_eq (by omega)
  have a2 : Adm ((1 + X) * S (m + 1)) (m + 1) :=
    (symUnimodal_one_add_X.adm.mul (S_symUnimodal m).adm).of_eq (by omega)
  have hA : Narrower (c (s + 1) * S (m + 1)) ((1 + X) * c s * S (m + 1)) (s + 1 + ε + m) :=
    Narrower.mul_right h1.vanish a1.vanish (S_symUnimodal m) hF1
  have hB : Narrower ((1 + X) * S (m + 1) * c s) (S (m + 2) * c s) (m + 1 + (s + ε)) :=
    Narrower.mul_right a2.vanish (S_symUnimodal (m + 1)).vanish h0 (trim_one m)
  have hA' : Narrower (c (s + 1) * S (m + 1)) ((1 + X) * S (m + 1) * c s) (s + ε + m + 1) :=
    hA.of_eq rfl (by ring) (by omega)
  have hB' : Narrower ((1 + X) * S (m + 1) * c s) (c s * S (m + 2)) (s + ε + m + 1) :=
    hB.of_eq rfl (by ring) (by omega)
  have hmid : 0 < mass ((1 + X) * S (m + 1) * c s) (s + ε + m + 1) := by
    have h2 : 0 < mass ((1 + X) * S (m + 1)) (m + 1) := by
      have := mass_mul_pos symUnimodal_one_add_X.adm (S_symUnimodal m).adm
        (by rw [mass_one_add_X]; norm_num) (mass_S_pos m)
      rwa [show 1 + m = m + 1 by omega] at this
    have := mass_mul_pos a2 h0.adm h2 hpos
    rwa [show m + 1 + (s + ε) = s + ε + m + 1 by omega] at this
  have hl : 0 ≤ mass (c (s + 1) * S (m + 1)) (s + ε + m + 1) :=
    ((h1.adm.mul (S_symUnimodal m).adm).of_eq (by omega)).mass_nonneg
  have hr : 0 ≤ mass (c s * S (m + 2)) (s + ε + m + 1) :=
    ((h0.adm.mul (S_symUnimodal (m + 1)).adm).of_eq (by omega)).mass_nonneg
  exact Narrower.trans hmid hl hr hA' hB'

/-- **Step of the `g`-chain**: the `q`-step multiplied by `X`. -/
theorem g_step (c : ℕ → ℝ[X]) (ε s m : ℕ)
    (h0 : SymUnimodal (c s) (s + ε)) (h1 : SymUnimodal (c (s + 1)) (s + 1 + ε))
    (hpos : 0 < mass (c s) (s + ε))
    (hF1 : Narrower (c (s + 1)) ((1 + X) * c s) (s + 1 + ε)) :
    Narrower (X * (c (s + 1) * S (m + 1))) (X * (c s * S (m + 2))) (s + ε + m + 3) := by
  have hq := q_step c ε s m h0 h1 hpos hF1
  have al : Adm (c (s + 1) * S (m + 1)) (s + ε + m + 1) :=
    (h1.adm.mul (S_symUnimodal m).adm).of_eq (by omega)
  have ar : Adm (c s * S (m + 2)) (s + ε + m + 1) :=
    (h0.adm.mul (S_symUnimodal (m + 1)).adm).of_eq (by omega)
  exact (Narrower.mul_left al.vanish ar.vanish symUnimodal_X hq).of_eq rfl rfl (by omega)

/-- `g_s` is at least as concentrated as `q_s`. -/
theorem gq_same (c : ℕ → ℝ[X]) (ε s m : ℕ) (h0 : SymUnimodal (c s) (s + ε)) :
    Narrower (X * c s * S (m + 1)) (c s * S (m + 3)) (s + ε + m + 2) := by
  have a1 : Adm (X * S (m + 1)) (m + 2) :=
    (symUnimodal_X.adm.mul (S_symUnimodal m).adm).of_eq (by omega)
  have h := Narrower.mul_right a1.vanish (S_symUnimodal (m + 2)).vanish h0 (trim_two (m + 1))
  exact h.of_eq (by ring) (by ring) (by omega)

/-- `g_s` is at least as concentrated as `q_{s+1}`. -/
theorem gq_next (c : ℕ → ℝ[X]) (ε s m : ℕ)
    (h0 : SymUnimodal (c s) (s + ε)) (h1 : SymUnimodal (c (s + 1)) (s + 1 + ε))
    (hpos1 : 0 < mass (c (s + 1)) (s + 1 + ε))
    (hF2 : Narrower (X * c s) ((1 + X) * c (s + 1)) (s + 2 + ε)) :
    Narrower (X * c s * S (m + 1)) (c (s + 1) * S (m + 2)) (s + ε + m + 2) := by
  have a0 : Adm (X * c s) (s + 2 + ε) :=
    (symUnimodal_X.adm.mul h0.adm).of_eq (by omega)
  have a1 : Adm ((1 + X) * c (s + 1)) (s + 2 + ε) :=
    (symUnimodal_one_add_X.adm.mul h1.adm).of_eq (by omega)
  have a2 : Adm ((1 + X) * S (m + 1)) (m + 1) :=
    (symUnimodal_one_add_X.adm.mul (S_symUnimodal m).adm).of_eq (by omega)
  have hA : Narrower (X * c s * S (m + 1)) ((1 + X) * c (s + 1) * S (m + 1)) (s + 2 + ε + m) :=
    Narrower.mul_right a0.vanish a1.vanish (S_symUnimodal m) hF2
  have hB : Narrower ((1 + X) * S (m + 1) * c (s + 1)) (S (m + 2) * c (s + 1))
      (m + 1 + (s + 1 + ε)) :=
    Narrower.mul_right a2.vanish (S_symUnimodal (m + 1)).vanish h1 (trim_one m)
  have hA' : Narrower (X * c s * S (m + 1)) ((1 + X) * S (m + 1) * c (s + 1)) (s + ε + m + 2) :=
    hA.of_eq rfl (by ring) (by omega)
  have hB' : Narrower ((1 + X) * S (m + 1) * c (s + 1)) (c (s + 1) * S (m + 2)) (s + ε + m + 2) :=
    hB.of_eq rfl (by ring) (by omega)
  have hmid : 0 < mass ((1 + X) * S (m + 1) * c (s + 1)) (s + ε + m + 2) := by
    have h2 : 0 < mass ((1 + X) * S (m + 1)) (m + 1) := by
      have := mass_mul_pos symUnimodal_one_add_X.adm (S_symUnimodal m).adm
        (by rw [mass_one_add_X]; norm_num) (mass_S_pos m)
      rwa [show 1 + m = m + 1 by omega] at this
    have := mass_mul_pos a2 h1.adm h2 hpos1
    rwa [show m + 1 + (s + 1 + ε) = s + ε + m + 2 by omega] at this
  have hl : 0 ≤ mass (X * c s * S (m + 1)) (s + ε + m + 2) :=
    ((a0.mul (S_symUnimodal m).adm).of_eq (by omega)).mass_nonneg
  have hr : 0 ≤ mass (c (s + 1) * S (m + 2)) (s + ε + m + 2) :=
    ((h1.adm.mul (S_symUnimodal (m + 1)).adm).of_eq (by omega)).mass_nonneg
  exact Narrower.trans hmid hl hr hA' hB'

end ChowTail

#print axioms ChowTail.q_step
#print axioms ChowTail.g_step
#print axioms ChowTail.gq_same
#print axioms ChowTail.gq_next
