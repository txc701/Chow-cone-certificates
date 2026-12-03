import Mathlib
import ChowTail.Phi

/-!
# Layer 3, first part: the two families and the statement for uniform matroids

* `eulA s = X * A_s` (`A_s` the Eulerian polynomial), by `eulA (s+2) = Φ_{s+2} (eulA (s+1))`,
  `eulA 1 = X`;
* `der n`, the derangement polynomials by number of excedances, by
  `der (n+2) = Φ_{n+1} (der (n+1)) + (n+1) X der n`, `der 0 = 1`, `der 1 = 0`.

Both are families in the sense of `Fam` (`eulA_fam`, `der_fam`): symmetric unimodal, with the
forward and reverse comparisons, all derived from the recurrences.  Their masses are `s!` and
the derangement numbers (`eulA_mass`, `der_mass`).

`uniform_tail_ordinary`, `uniform_tail_augmented`: for `r ≥ 3` and `n ≥ r`, the polynomial
`∑_{s<r} C(n,s) q_s` is at least as concentrated as `∑_{s<r} C(r,s) q_s`, where `q_s` are the
explicit terms `qOrd`, `qAug`.  No hypothesis is left in these two statements.
-/

open Finset Polynomial

namespace ChowTail

/-! ### `X` times the Eulerian polynomials -/

/-- `eulA s = X * A_s` for `s ≥ 1`; `eulA 0` is a placeholder. -/
noncomputable def eulA : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | (s + 2) => Phi (s + 2) (eulA (s + 1))

theorem eulA_one : eulA 1 = X := rfl

theorem eulA_succ (s : ℕ) : eulA (s + 2) = Phi (s + 2) (eulA (s + 1)) := rfl

theorem eulA_su (t : ℕ) : SymUnimodal (eulA (t + 1)) (t + 2) := by
  induction t with
  | zero => exact symUnimodal_X
  | succ t ih =>
    show SymUnimodal (eulA (t + 2)) (t + 2 + 1)
    rw [eulA_succ]; exact ih.phi

theorem eulA_rat (t : ℕ) : Rat (eulA (t + 1)) (t + 2) := by
  induction t with
  | zero => exact rat_X
  | succ t ih =>
    show Rat (eulA (t + 2)) (t + 2 + 1)
    rw [eulA_succ]; exact Rat.phi (eulA_su t) ih

theorem eulA_mass (t : ℕ) : mass (eulA (t + 1)) (t + 2) = ((t + 1).factorial : ℝ) := by
  induction t with
  | zero =>
    show mass (eulA 1) 2 = ((0 + 1).factorial : ℝ)
    rw [eulA_one, mass_X]; simp
  | succ t ih =>
    show mass (eulA (t + 2)) (t + 2 + 1) = ((t + 1 + 1).factorial : ℝ)
    rw [eulA_succ, Phi_mass (eulA_su t).vanish, ih, Nat.factorial_succ (t + 1)]
    push_cast; ring

theorem eulA_fam : Fam eulA 1 1 where
  one_le := le_refl 1
  eps := rfl
  start := rfl
  su := by
    intro s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    exact eulA_su t
  pos := by
    intro s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    show 0 < mass (eulA (t + 1)) (t + 2)
    rw [eulA_mass t]; exact_mod_cast Nat.factorial_pos (t + 1)
  fwd := by
    intro s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    show Narrower (eulA (t + 2)) ((1 + X) * eulA (t + 1)) (t + 2 + 1)
    rw [eulA_succ]; exact Phi_fwd (eulA_su t)
  rev := by
    intro s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    show Narrower (X * eulA (t + 1)) ((1 + X) * eulA (t + 2)) (t + 2 + 2)
    rw [eulA_succ]; exact Phi_rev (eulA_su t) (eulA_rat t)

/-! ### The derangement polynomials -/

/-- Derangement polynomials by number of excedances: `1, 0, X, X + X^2, X + 7 X^2 + X^3, …`. -/
noncomputable def der : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 0
  | (n + 2) => Phi (n + 1) (der (n + 1)) + ((n : ℝ) + 1) • (X * der n)

theorem der_zero : der 0 = 1 := rfl

theorem der_one : der 1 = 0 := rfl

theorem der_succ (n : ℕ) :
    der (n + 2) = Phi (n + 1) (der (n + 1)) + ((n : ℝ) + 1) • (X * der n) := rfl

theorem Phi_zero_poly (D : ℕ) : Phi D (0 : ℝ[X]) = 0 := by simp [Phi]

theorem der_two : der 2 = X := by
  have h := der_succ 0
  rw [show der (0 + 1) = 0 from rfl, show der 0 = 1 from rfl, Phi_zero_poly] at h
  rw [show (2 : ℕ) = 0 + 2 from rfl, h]; simp

theorem symUnimodal_one : SymUnimodal (1 : ℝ[X]) 0 where
  vanish := fun j hj => by rw [coeff_one, if_neg (by omega)]
  symm := fun j hj => by
    have : j = 0 := by omega
    rw [this]
  mono := fun j hj => absurd hj (by omega)
  nonneg := by rw [coeff_one_zero]; norm_num

theorem rat_one : Rat (1 : ℝ[X]) 0 := by
  intro j _
  have e1 : (1 : ℝ[X]).coeff (j + 1) = 0 := by rw [coeff_one, if_neg (by omega)]
  rw [e1, coeff_one]
  split_ifs with h
  · rw [h]; simp
  · simp

theorem der_su_rat (n : ℕ) :
    (SymUnimodal (der n) n ∧ Rat (der n) n)
    ∧ (SymUnimodal (der (n + 1)) (n + 1) ∧ Rat (der (n + 1)) (n + 1)) := by
  induction n with
  | zero =>
    refine ⟨⟨symUnimodal_one, rat_one⟩, ?_, ?_⟩
    · show SymUnimodal (der 1) 1
      rw [der_one]; exact symUnimodal_zero _
    · show Rat (der 1) 1
      rw [der_one]; exact Rat.zero _
  | succ n ih =>
    obtain ⟨⟨s0, r0⟩, s1, r1⟩ := ih
    refine ⟨⟨s1, r1⟩, ?_, ?_⟩
    · show SymUnimodal (der (n + 2)) (n + 2)
      rw [der_succ]
      exact s1.phi.add (s0.X_mul.smul _ (by positivity))
    · show Rat (der (n + 2)) (n + 2)
      rw [der_succ]
      exact (Rat.phi s1 r1).add ((Rat.X_mul s0.coeff_nonneg r0).smul _ (by positivity))

theorem der_su (n : ℕ) : SymUnimodal (der n) n := (der_su_rat n).1.1

theorem der_rat (n : ℕ) : Rat (der n) n := (der_su_rat n).1.2

theorem der_mass' (n : ℕ) :
    mass (der n) n = (numDerangements n : ℝ)
    ∧ mass (der (n + 1)) (n + 1) = (numDerangements (n + 1) : ℝ) := by
  induction n with
  | zero =>
    constructor
    · rw [der_zero]; simp [mass]
    · show mass (der 1) 1 = (numDerangements 1 : ℝ)
      rw [der_one, mass_zero_poly]; simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show mass (der (n + 2)) (n + 1 + 1) = (numDerangements (n + 2) : ℝ)
    rw [der_succ, mass_add, mass_smul, Phi_mass (der_su (n + 1)).vanish,
      show n + 1 + 1 = n + 2 from rfl,
      mass_X_mul (der n) n ((der_su n).vanish (n + 1) (by omega)), ih.1, ih.2,
      numDerangements_add_two]
    push_cast; ring

/-- The mass of `der n` is the number of derangements of `n` points. -/
theorem der_mass (n : ℕ) : mass (der n) n = (numDerangements n : ℝ) := (der_mass' n).1

theorem der_fwd_rev (n : ℕ) :
    Narrower (der (n + 2)) ((1 + X) * der (n + 1)) (n + 2)
    ∧ Narrower (X * der (n + 1)) ((1 + X) * der (n + 2)) (n + 3) := by
  induction n with
  | zero =>
    constructor
    · show Narrower (der 2) ((1 + X) * der 1) 2
      rw [der_one, mul_zero]; exact Narrower.zero_right _ _
    · show Narrower (X * der 1) ((1 + X) * der 2) 3
      rw [der_one, mul_zero]; exact Narrower.zero_left _ _
  | succ n ih =>
    obtain ⟨f1, f2⟩ := ih
    have s1 : SymUnimodal (der (n + 2)) (n + 2) := der_su (n + 2)
    have r1 : Rat (der (n + 2)) (n + 2) := der_rat (n + 2)
    have s0 : SymUnimodal (der (n + 1)) (n + 1) := der_su (n + 1)
    constructor
    · show Narrower (der (n + 1 + 2)) ((1 + X) * der (n + 2)) (n + 2 + 1)
      rw [der_succ (n + 1)]
      exact Narrower.add (Phi_fwd s1) (Narrower.smul_left _ (by positivity) f2)
    · show Narrower (X * der (n + 2)) ((1 + X) * der (n + 1 + 2)) (n + 2 + 2)
      rw [der_succ (n + 1), mul_add, mul_smul_comm]
      refine Narrower.add_right (Phi_rev s1 r1) (Narrower.smul_right _ (by positivity) ?_)
      have h := Narrower.mul_left s1.vanish s0.sym.one_add_X_mul.vanish symUnimodal_X f1
      exact h.of_eq rfl (by ring) (by omega)

theorem numDerangements_pos' (n : ℕ) : 0 < numDerangements (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    show 0 < numDerangements (n + 1 + 2)
    rw [numDerangements_add_two]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.add_pos_right _ ih)

theorem der_fam : Fam der 0 2 where
  one_le := by norm_num
  eps := rfl
  start := der_two
  su := fun s _ => der_su s
  pos := by
    intro s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    show 0 < mass (der (t + 2)) (t + 2)
    rw [der_mass (t + 2)]; exact_mod_cast numDerangements_pos' t
  fwd := by
    intro s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    exact (der_fwd_rev (t + 1)).1
  rev := by
    intro s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    exact (der_fwd_rev (t + 1)).2

/-! ### The Boolean terms and the statement for uniform matroids -/

/-- Ordinary case, rank `r`: `q_s = d_s S_{r-s}`. -/
noncomputable def qOrd (r s : ℕ) : ℝ[X] := der s * S (r - s)

/-- Ordinary case, rank `r`: `g_s = X d_s S_{r-2-s}`. -/
noncomputable def gOrd (r s : ℕ) : ℝ[X] := X * der s * S (r - 2 - s)

/-- Augmented case, rank `r`: `q_0 = S_{r+1}`, `q_s = X A_s S_{r-s}`. -/
noncomputable def qAug (r s : ℕ) : ℝ[X] := if s = 0 then S (r + 1) else eulA s * S (r - s)

/-- Augmented case, rank `r`: `g_0 = X S_{r-1}`, `g_s = X (X A_s) S_{r-2-s}`. -/
noncomputable def gAug (r s : ℕ) : ℝ[X] :=
  if s = 0 then X * S (r - 1) else X * eulA s * S (r - 2 - s)

theorem terms_ord (ρ : ℕ) : Terms der 0 2 ρ (qOrd (ρ + 3)) (gOrd (ρ + 3)) where
  q_zero := by
    show der 0 * S (ρ + 3 - 0) = S (ρ + 3 + 0)
    rw [der_zero, one_mul]; rfl
  q_low := by
    intro s h1 h2
    have hs : s = 1 := by omega
    show der s * S (ρ + 3 - s) = 0
    rw [hs, der_one, zero_mul]
  q_reg := by
    intro s L _ hL
    show der s * S (ρ + 3 - s) = der s * S (L + 1)
    rw [show ρ + 3 - s = L + 1 by omega]
  g_zero := by
    show X * der 0 * S (ρ + 3 - 2 - 0) = X * S (ρ + 1 + 0)
    rw [der_zero, mul_one]; rfl
  g_low := by
    intro s h1 h2
    have hs : s = 1 := by omega
    show X * der s * S (ρ + 3 - 2 - s) = 0
    rw [hs, der_one, mul_zero, zero_mul]
  g_reg := by
    intro s L _ hL
    show X * der s * S (ρ + 3 - 2 - s) = X * der s * S (L + 1)
    rw [show ρ + 3 - 2 - s = L + 1 by omega]

theorem terms_aug (ρ : ℕ) : Terms eulA 1 1 ρ (qAug (ρ + 3)) (gAug (ρ + 3)) where
  q_zero := by
    show (if (0 : ℕ) = 0 then S (ρ + 3 + 1) else eulA 0 * S (ρ + 3 - 0)) = S (ρ + 3 + 1)
    rw [if_pos rfl]
  q_low := by intro s h1 h2; omega
  q_reg := by
    intro s L hs hL
    show (if s = 0 then S (ρ + 3 + 1) else eulA s * S (ρ + 3 - s)) = eulA s * S (L + 1)
    rw [if_neg (by omega), show ρ + 3 - s = L + 1 by omega]
  g_zero := by
    show (if (0 : ℕ) = 0 then X * S (ρ + 3 - 1) else X * eulA 0 * S (ρ + 3 - 2 - 0))
      = X * S (ρ + 1 + 1)
    rw [if_pos rfl]; rfl
  g_low := by intro s h1 h2; omega
  g_reg := by
    intro s L hs hL
    show (if s = 0 then X * S (ρ + 3 - 1) else X * eulA s * S (ρ + 3 - 2 - s))
      = X * eulA s * S (L + 1)
    rw [if_neg (by omega), show ρ + 3 - 2 - s = L + 1 by omega]

/-- **Uniform matroids, ordinary Chow polynomial, rank `r = ρ + 3`.**  The polynomial
`∑_{s<r} C(n,s) d_s S_{r-s}` is at least as concentrated as the Boolean one (`n = r`). -/
theorem uniform_tail_ordinary (ρ n : ℕ) (hn : ρ + 3 ≤ n) :
    Narrower (∑ s ∈ range (ρ + 3), (n.choose s : ℝ) • qOrd (ρ + 3) s)
      (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qOrd (ρ + 3) s) (ρ + 2) :=
  uniform_vs_boolean der_fam (terms_ord ρ) n hn

/-- **Uniform matroids, augmented Chow polynomial, rank `r = ρ + 3`.**  The polynomial
`S_{r+1} + ∑_{1≤s<r} C(n,s) X A_s S_{r-s}` is at least as concentrated as the Boolean one. -/
theorem uniform_tail_augmented (ρ n : ℕ) (hn : ρ + 3 ≤ n) :
    Narrower (∑ s ∈ range (ρ + 3), (n.choose s : ℝ) • qAug (ρ + 3) s)
      (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qAug (ρ + 3) s) (ρ + 3) :=
  uniform_vs_boolean eulA_fam (terms_aug ρ) n hn

end ChowTail

#print axioms ChowTail.eulA_fam
#print axioms ChowTail.der_fam
#print axioms ChowTail.der_mass
#print axioms ChowTail.uniform_tail_ordinary
#print axioms ChowTail.uniform_tail_augmented
