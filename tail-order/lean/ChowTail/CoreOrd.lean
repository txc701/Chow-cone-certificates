import Mathlib
import ChowTail.Hyperplanes

/-!
# Rank-three core plus coloops, ordinary Chow polynomial

For `M = N ⊕ B_{r-3}` with `N` a loopless matroid of rank three, deleting the points of the
simplified core down to a basis gives (deletion formula, outside Lean)

  `H_M = A_r + ∑ Δ`,   `Δ = D_r + (c - 2) J_r + (j₀ - c + 1) T_r`,

one increment for each deleted point, with `c ≥ 2` the number of lines through it and `j₀ ≥ 0`
the number of two-point lines through it, and

  `2 D_r = A_r - (1 + X) A_{r-1}`,   `6 T_r = A_r - (1 - X)^2 A_{r-2}`,
  `2 D_{r,2} = D_r - (1 + X) D_{r-1}`,   `J_r = D_{r,2} + T_r / 2`

(`A_n` the Eulerian polynomials).  Everything below is stated for `X` times these polynomials,
with `eulA n = X A_n`, ambient degree `r + 1`, and `r = t + 3`:

* `dE n = X · 2 D_{n+1}`, `tauE n = X · 6 T_{n+2}`;
* `tauE_narrower`: `T_r` is at least as concentrated as `A_r`;
* `dE_narrower_tauE`: `D_r` is at least as concentrated as `T_r`;
* `dE_fwd`: `D_r` is at least as concentrated as `(1 + X) D_{r-1}`, hence `D_{r,2}` is at
  least as concentrated as `D_r`;
* `incOrd_narrower`: every increment is at least as concentrated as `T_r`;
* `core_tail_ordinary`: `A_r + ∑ Δ` is at least as concentrated as `A_r`.

All three comparisons are telescoping sums of upper tails (`narrower_of_telescope`) whose
telescoping functions have closed forms in the Eulerian numbers; their signs need only symmetry
and unimodality.  No real roots, no first-letter formula and no gamma-positivity are used.
-/

open Finset Polynomial

namespace ChowTail

/-! ### Small additions to the calculus -/

theorem mass_sub (p q : ℝ[X]) (D : ℕ) : mass (p - q) D = mass p D - mass q D := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ q, mass_add, mass_smul]; ring

theorem tail_sub (p q : ℝ[X]) (D k : ℕ) : tail (p - q) D k = tail p D k - tail q D k := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ q, tail_add, tail_smul]; ring

/-- Removing from `a` a part that is at most as concentrated as `a` concentrates. -/
theorem Narrower.sub_narrower {a b : ℝ[X]} {D : ℕ} (h : Narrower a b D) :
    Narrower (a - b) a D := by
  intro k
  rw [tail_sub, mass_sub]
  nlinarith [h k]

theorem Sym.add {p q : ℝ[X]} {D : ℕ} (hp : Sym p D) (hq : Sym q D) : Sym (p + q) D where
  vanish := fun j hj => by rw [coeff_add, hp.vanish j hj, hq.vanish j hj]; ring
  symm := fun j hj => by rw [coeff_add, coeff_add, hp.symm j hj, hq.symm j hj]

theorem Sym.sub {p q : ℝ[X]} {D : ℕ} (hp : Sym p D) (hq : Sym q D) : Sym (p - q) D where
  vanish := fun j hj => by rw [coeff_sub, hp.vanish j hj, hq.vanish j hj]; ring
  symm := fun j hj => by rw [coeff_sub, coeff_sub, hp.symm j hj, hq.symm j hj]

theorem Sym.one_sub_X_sq_mul {p : ℝ[X]} {D : ℕ} (h : Sym p D) :
    Sym ((1 - X) ^ 2 * p) (D + 2) := by
  have e : (1 - X) ^ 2 * p
      = (1 + X) * ((1 + X) * p) - (X * p + X * p + (X * p + X * p)) := by ring
  rw [e]
  exact h.one_add_X_mul.one_add_X_mul.sub ((h.X_mul.add h.X_mul).add (h.X_mul.add h.X_mul))

theorem one_sub_X_sq_mul_coeff_succ (p : ℝ[X]) (j : ℕ) :
    ((1 - X) ^ 2 * p).coeff (j + 1) = p.coeff (j + 1) - 2 * p.coeff j + (X * p).coeff j := by
  have e : (1 - X) ^ 2 * p = p - X * p - X * p + X * (X * p) := by ring
  rw [e, coeff_add, coeff_sub, coeff_sub, coeff_X_mul, coeff_X_mul]
  ring

theorem one_add_X_mul_coeff (q : ℝ[X]) (j : ℕ) :
    ((1 + X) * q).coeff j = q.coeff j + (X * q).coeff j := by
  rw [add_mul, one_mul, coeff_add]

theorem mass_one_add_X_mul {p : ℝ[X]} {D : ℕ} (hp : ∀ j, D < j → p.coeff j = 0) :
    mass ((1 + X) * p) (D + 1) = 2 * mass p D := by
  have := mass_mul (1 + X) p 1 D symUnimodal_one_add_X.vanish hp
  rw [mass_one_add_X, show 1 + D = D + 1 by omega] at this
  exact this

theorem mass_one_sub_X_sq_mul {p : ℝ[X]} {D : ℕ} (h : Sym p D) :
    mass ((1 - X) ^ 2 * p) (D + 2) = 0 := by
  rw [mass_eq_eval h.one_sub_X_sq_mul.vanish]
  simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X]
  ring

/-- From the centre on, the coefficients of a symmetric unimodal polynomial decrease. -/
theorem SymUnimodal.anti {u : ℝ[X]} {E : ℕ} (h : SymUnimodal u E) (j : ℕ)
    (hj : E ≤ 2 * j + 1) : u.coeff (j + 1) ≤ u.coeff j := by
  by_cases hE : E < j + 1
  · rw [h.vanish (j + 1) hE]; exact h.coeff_nonneg j
  · have s1 := h.symm (j + 1) (by omega)
    have s2 := h.symm j (by omega)
    rcases Nat.eq_or_lt_of_le hj with heq | hlt
    · rw [show E - (j + 1) = j by omega] at s1
      exact le_of_eq s1.symm
    · have m := h.mono (E - (j + 1)) (by omega)
      rw [show E - (j + 1) + 1 = E - j by omega, s1, s2] at m
      exact m

theorem fact2 (t : ℕ) :
    ((t + 2).factorial : ℝ) = ((t : ℝ) + 2) * ((t + 1).factorial : ℝ) := by
  have h : (t + 2).factorial = (t + 2) * (t + 1).factorial := Nat.factorial_succ (t + 1)
  rw [h]; push_cast; ring

theorem fact3 (t : ℕ) :
    ((t + 3).factorial : ℝ) = ((t : ℝ) + 3) * (((t : ℝ) + 2) * ((t + 1).factorial : ℝ)) := by
  have h : (t + 3).factorial = (t + 3) * (t + 2).factorial := Nat.factorial_succ (t + 2)
  rw [h]; push_cast; rw [fact2]

/-! ### Facts about `eulA` -/

theorem eulA_coeff_zero (t : ℕ) : (eulA (t + 1)).coeff 0 = 0 := by
  cases t with
  | zero => show (eulA 1).coeff 0 = 0; rw [eulA_one]; simp
  | succ u => show (eulA (u + 2)).coeff 0 = 0; rw [eulA_succ]; exact Phi_coeff_zero _ _

theorem eulA_coeff_top (t : ℕ) : (eulA (t + 1)).coeff (t + 2) = 0 := by
  have h := (eulA_su t).symm 0 (by omega)
  rw [Nat.sub_zero] at h
  rw [h]; exact eulA_coeff_zero t

theorem eulA_mass_two (t : ℕ) :
    mass (eulA (t + 2)) (t + 3) = ((t : ℝ) + 2) * ((t + 1).factorial : ℝ) := by
  have h : mass (eulA (t + 2)) (t + 3) = ((t + 2).factorial : ℝ) := eulA_mass (t + 1)
  rw [h, fact2]

theorem eulA_mass_three (t : ℕ) :
    mass (eulA (t + 3)) (t + 4)
      = ((t : ℝ) + 3) * (((t : ℝ) + 2) * ((t + 1).factorial : ℝ)) := by
  have h : mass (eulA (t + 3)) (t + 4) = ((t + 3).factorial : ℝ) := eulA_mass (t + 2)
  rw [h, fact3]

/-- One step of the recurrence at the centre: if `q` is symmetric of odd ambient degree
`D = 2 i + 1`, then `i (Φ_D q)_{i+1} ≤ 3 (i + 1) (Φ_D q)_{i+2}`. -/
theorem Phi_centre_step {q : ℝ[X]} {D : ℕ} (h : Sym q D) (h0 : ∀ j, 0 ≤ q.coeff j) (i : ℕ)
    (hD : D + 1 = 2 * (i + 1)) :
    (i : ℝ) * (Phi D q).coeff (i + 1)
      ≤ 3 * ((i : ℝ) + 1) * (Phi D q).coeff (i + 1 + 1) := by
  have hs := h.symm i (by omega)
  rw [show D - i = i + 1 by omega] at hs
  have hDr : (D : ℝ) = 2 * (i : ℝ) + 1 := by
    have := congrArg (Nat.cast : ℕ → ℝ) hD
    push_cast at this; linarith
  rw [Phi_coeff_succ D q i, Phi_coeff_succ D q (i + 1), hs, hDr]
  push_cast
  nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)
      (by positivity : (0 : ℝ) ≤ (i : ℝ) + 2)) (h0 (i + 1 + 1)),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ))
      (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)) (h0 i)]

/-! ### The components -/

/-- `X · 2 D_{n+1}`, where `2 D_r = A_r - (1 + X) A_{r-1}`. -/
noncomputable def dE (n : ℕ) : ℝ[X] := eulA (n + 1) - (1 + X) * eulA n

/-- `X · 6 T_{n+2}`, where `6 T_r = A_r - (1 - X)^2 A_{r-2}`. -/
noncomputable def tauE (n : ℕ) : ℝ[X] := eulA (n + 2) - (1 - X) ^ 2 * eulA n

theorem dE_sym (t : ℕ) : Sym (dE (t + 1)) (t + 3) :=
  (eulA_su (t + 1)).sym.sub (eulA_su t).sym.one_add_X_mul

theorem tauE_sym (t : ℕ) : Sym (tauE (t + 1)) (t + 4) :=
  (eulA_su (t + 2)).sym.sub (eulA_su t).sym.one_sub_X_sq_mul

theorem mass_dE (t : ℕ) :
    mass (dE (t + 1)) (t + 3) = (t : ℝ) * ((t + 1).factorial : ℝ) := by
  show mass (eulA (t + 2) - (1 + X) * eulA (t + 1)) (t + 3) = _
  rw [mass_sub, eulA_mass_two, mass_one_add_X_mul (eulA_su t).vanish, eulA_mass t]
  ring

theorem mass_dE' (t : ℕ) :
    mass (dE (t + 2)) (t + 4) = ((t : ℝ) + 1) * (((t : ℝ) + 2) * ((t + 1).factorial : ℝ)) := by
  show mass (eulA (t + 3) - (1 + X) * eulA (t + 2)) (t + 4) = _
  rw [mass_sub, eulA_mass_three, mass_one_add_X_mul (eulA_su (t + 1)).vanish, eulA_mass_two]
  ring

theorem mass_tauE (t : ℕ) :
    mass (tauE (t + 1)) (t + 4)
      = ((t : ℝ) + 3) * (((t : ℝ) + 2) * ((t + 1).factorial : ℝ)) := by
  show mass (eulA (t + 3) - (1 - X) ^ 2 * eulA (t + 1)) (t + 4) = _
  rw [mass_sub, eulA_mass_three, mass_one_sub_X_sq_mul (eulA_su t).sym]
  ring

theorem fact_pos' (t : ℕ) : (0 : ℝ) < ((t + 1).factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos (t + 1)

/-! ### `T_r` against the Boolean polynomial -/

/-- **`T_r` is at least as concentrated as `A_r`** (`r = t + 3`). -/
theorem tauE_narrower (t : ℕ) : Narrower (tauE (t + 1)) (eulA (t + 3)) (t + 4) := by
  have sp : SymUnimodal (eulA (t + 1)) (t + 2) := eulA_su t
  have se : SymUnimodal (eulA (t + 3)) (t + 4) := eulA_su (t + 2)
  have hF := fact_pos' t
  have hfN : ((t : ℝ) + 3) * (((t : ℝ) + 2) * ((t + 1).factorial : ℝ))
      * ((X * eulA (t + 1)).coeff (t + 4) - (eulA (t + 1)).coeff (t + 4)) = 0 := by
    rw [coeff_X_mul (eulA (t + 1)) (t + 3), sp.vanish (t + 3) (by omega),
      sp.vanish (t + 4) (by omega)]; ring
  have hf : ∀ j, j < t + 4 →
      mass (eulA (t + 3)) (t + 4) * (tauE (t + 1)).coeff (j + 1)
        - mass (tauE (t + 1)) (t + 4) * (eulA (t + 3)).coeff (j + 1)
      = ((t : ℝ) + 3) * (((t : ℝ) + 2) * ((t + 1).factorial : ℝ))
          * ((X * eulA (t + 1)).coeff (j + 1) - (eulA (t + 1)).coeff (j + 1))
        - ((t : ℝ) + 3) * (((t : ℝ) + 2) * ((t + 1).factorial : ℝ))
          * ((X * eulA (t + 1)).coeff j - (eulA (t + 1)).coeff j) := by
    intro j _
    rw [mass_tauE, eulA_mass_three]
    show _ * (eulA (t + 3) - (1 - X) ^ 2 * eulA (t + 1)).coeff (j + 1) - _ = _
    rw [coeff_sub, one_sub_X_sq_mul_coeff_succ, coeff_X_mul]
    ring
  have hpos : ∀ j, t + 4 ≤ 2 * j + 1 →
      0 ≤ ((t : ℝ) + 3) * (((t : ℝ) + 2) * ((t + 1).factorial : ℝ))
          * ((X * eulA (t + 1)).coeff j - (eulA (t + 1)).coeff j) := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [coeff_X_mul]
    have := sp.anti i (by omega)
    exact mul_nonneg (by positivity) (by linarith)
  exact narrower_of_telescope (tauE_sym t) se.sym
    (fun j => ((t : ℝ) + 3) * (((t : ℝ) + 2) * ((t + 1).factorial : ℝ))
      * ((X * eulA (t + 1)).coeff j - (eulA (t + 1)).coeff j)) hfN hf hpos

/-! ### `D_r` against `T_r` -/

/-- The sign needed for `D_r` against `T_r`, after one step of the recurrence. -/
theorem dT_pos (t i : ℕ) (hj : t + 1 ≤ 2 * i) :
    0 ≤ ((2 * (i : ℝ) - t - 1) * ((i : ℝ) + 1) + t + 1) * (eulA (t + 1)).coeff (i + 1)
      + (((t : ℝ) + 1 - i) * (2 * (i : ℝ) - t - 3)) * (eulA (t + 1)).coeff i := by
  have sp : SymUnimodal (eulA (t + 1)) (t + 2) := eulA_su t
  have ha := eulA_coeff_nonneg (t + 1) i
  have hb := eulA_coeff_nonneg (t + 1) (i + 1)
  rcases Nat.lt_or_ge (t + 2) (2 * i) with hbig | hsmall
  · by_cases hi : i ≤ t + 1
    · have h1 : (0 : ℝ) ≤ (t : ℝ) + 1 - i := by
        have : (i : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hi
        linarith
      have h2 : (0 : ℝ) ≤ 2 * (i : ℝ) - t - 3 := by
        have h' : t + 3 ≤ 2 * i := by omega
        have : (t : ℝ) + 3 ≤ 2 * (i : ℝ) := by exact_mod_cast h'
        linarith
      have h3 : (0 : ℝ) ≤ (2 * (i : ℝ) - t - 1) * ((i : ℝ) + 1) + t + 1 := by
        have h4 : (0 : ℝ) ≤ (2 * (i : ℝ) - t - 1) * ((i : ℝ) + 1) :=
          mul_nonneg (by linarith) (by positivity)
        have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        linarith
      exact add_nonneg (mul_nonneg h3 hb) (mul_nonneg (mul_nonneg h1 h2) ha)
    · have z1 : (eulA (t + 1)).coeff (i + 1) = 0 := sp.vanish (i + 1) (by omega)
      have z0 : (eulA (t + 1)).coeff i = 0 := by
        rcases Nat.eq_or_lt_of_le (by omega : t + 2 ≤ i) with h | h
        · rw [← h]; exact eulA_coeff_top t
        · exact sp.vanish i h
      rw [z1, z0]; simp
  · rcases Nat.eq_or_lt_of_le hsmall with h1 | h0
    · -- `2 i = t + 2`: one more step of the recurrence
      rcases Nat.eq_zero_or_pos t with ht0 | htpos
      · subst ht0
        obtain rfl : i = 1 := by omega
        have z : (eulA (0 + 1)).coeff (1 + 1) = 0 := eulA_coeff_top 0
        rw [z]; norm_num
      · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
        have hl := Phi_centre_step (eulA_su u).sym (eulA_coeff_nonneg (u + 1)) i0 (by omega)
        have e : eulA (u + 1 + 1) = Phi (u + 2) (eulA (u + 1)) := eulA_succ u
        rw [← e] at hl
        have hu : (u : ℝ) = 2 * (i0 : ℝ) - 1 := by
          have := congrArg (Nat.cast : ℕ → ℝ) h1
          push_cast at this; linarith
        push_cast
        rw [hu]
        nlinarith [hl]
    · -- `2 i = t + 1`: the two central coefficients are equal
      have hs := sp.symm i (by omega)
      rw [show t + 2 - i = i + 1 by omega] at hs
      have hT : (t : ℝ) = 2 * (i : ℝ) - 1 := by
        have h' : 2 * i = t + 1 := by omega
        have := congrArg (Nat.cast : ℕ → ℝ) h'
        push_cast at this; linarith
      rw [hs, hT]
      exact le_of_eq (by ring)

/-- Telescoping function for `D_r` against `T_r`. -/
noncomputable def fDT (t j : ℕ) : ℝ :=
  (((t : ℝ) + 2) * ((t + 1).factorial : ℝ))
    * ((2 * (j : ℝ) - ((t : ℝ) + 3)) * (eulA (t + 2)).coeff j
      - ((t : ℝ) + 1) * ((X * eulA (t + 1)).coeff j - (eulA (t + 1)).coeff j))

/-- **`D_r` is at least as concentrated as `T_r`** (`r = t + 3`). -/
theorem dE_narrower_tauE (t : ℕ) : Narrower (dE (t + 2)) (tauE (t + 1)) (t + 4) := by
  have sp : SymUnimodal (eulA (t + 1)) (t + 2) := eulA_su t
  have s1 : SymUnimodal (eulA (t + 2)) (t + 3) := eulA_su (t + 1)
  have hF := fact_pos' t
  have e2 : eulA (t + 2) = Phi (t + 2) (eulA (t + 1)) := eulA_succ t
  have e3 : eulA (t + 3) = Phi (t + 3) (eulA (t + 2)) := eulA_succ (t + 1)
  have hfN : fDT t (t + 4) = 0 := by
    unfold fDT
    rw [s1.vanish (t + 4) (by omega), coeff_X_mul (eulA (t + 1)) (t + 3),
      sp.vanish (t + 3) (by omega), sp.vanish (t + 4) (by omega)]; ring
  have hf : ∀ j, j < t + 4 →
      mass (tauE (t + 1)) (t + 4) * (dE (t + 2)).coeff (j + 1)
        - mass (dE (t + 2)) (t + 4) * (tauE (t + 1)).coeff (j + 1)
      = fDT t (j + 1) - fDT t j := by
    intro j _
    rw [mass_tauE, mass_dE']
    show _ * (eulA (t + 3) - (1 + X) * eulA (t + 2)).coeff (j + 1)
      - _ * (eulA (t + 3) - (1 - X) ^ 2 * eulA (t + 1)).coeff (j + 1) = _
    unfold fDT
    rw [coeff_sub, coeff_sub, one_add_X_mul_coeff_succ, one_sub_X_sq_mul_coeff_succ, e3,
      Phi_coeff_succ, coeff_X_mul]
    push_cast; ring
  have hpos : ∀ j, t + 4 ≤ 2 * j + 1 → 0 ≤ fDT t j := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    unfold fDT
    rw [coeff_X_mul, e2, Phi_coeff_succ]
    refine mul_nonneg (by positivity) ?_
    have key := dT_pos t i (by omega)
    refine le_of_le_of_eq key ?_
    push_cast; ring
  exact narrower_of_telescope (dE_sym (t + 1)) (tauE_sym t) (fDT t) hfN hf hpos

/-! ### `D_r` against `(1 + X) D_{r-1}` -/

/-- The sign needed for `D_r` against `(1 + X) D_{r-1}`. -/
theorem dd_pos (t i : ℕ) (ht : 1 ≤ t) (hj : t + 1 ≤ 2 * i) :
    0 ≤ ((t : ℝ) + 2) * ((t : ℝ) - 1) * (2 * (i : ℝ) - t - 1) * (eulA (t + 1)).coeff (i + 1)
      + ((t : ℝ) + 1 - i) * (((t : ℝ) + 1) * ((t : ℝ) + 2) - 2 * t * ((t : ℝ) + 2 - i))
        * ((eulA (t + 1)).coeff i - (eulA (t + 1)).coeff (i + 1)) := by
  have sp : SymUnimodal (eulA (t + 1)) (t + 2) := eulA_su t
  by_cases hi : i ≤ t + 1
  · have hb := eulA_coeff_nonneg (t + 1) (i + 1)
    have hanti := sp.anti i (by omega)
    have T1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have I1 : (t : ℝ) + 1 ≤ 2 * (i : ℝ) := by exact_mod_cast hj
    have I2 : (i : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hi
    have k1 : (0 : ℝ) ≤ ((t : ℝ) + 2) * ((t : ℝ) - 1) * (2 * (i : ℝ) - t - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have k2 : (0 : ℝ) ≤ ((t : ℝ) + 1) * ((t : ℝ) + 2) - 2 * t * ((t : ℝ) + 2 - i) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (t : ℝ))
        (by linarith : (0 : ℝ) ≤ 2 * (i : ℝ) - t - 1)]
    exact add_nonneg (mul_nonneg k1 hb)
      (mul_nonneg (mul_nonneg (by linarith) k2) (by linarith))
  · have z1 : (eulA (t + 1)).coeff (i + 1) = 0 := sp.vanish (i + 1) (by omega)
    have z0 : (eulA (t + 1)).coeff i = 0 := by
      rcases Nat.eq_or_lt_of_le (by omega : t + 2 ≤ i) with h | h
      · rw [← h]; exact eulA_coeff_top t
      · exact sp.vanish i h
    rw [z1, z0]; simp

/-- Telescoping function for `D_r` against `(1 + X) D_{r-1}`. -/
noncomputable def fDD (t j : ℕ) : ℝ :=
  ((t + 1).factorial : ℝ)
    * (((t : ℝ) + 1) * ((t : ℝ) + 2 - 4 * j) * (eulA (t + 1)).coeff j
      - ((t : ℝ) + 1) * ((t : ℝ) + 2) * (X * eulA (t + 1)).coeff j
      + (((t : ℝ) + 1) * ((t : ℝ) + 2) - 2 * t * ((t : ℝ) + 2 - j)) * (eulA (t + 2)).coeff j)

theorem dE_one : dE 1 = 0 := by
  show eulA 2 - (1 + X) * eulA 1 = 0
  rw [eulA_two, eulA_one]; ring

/-- **`D_r` is at least as concentrated as `(1 + X) D_{r-1}`** (`r = t + 3`). -/
theorem dE_fwd (t : ℕ) : Narrower (dE (t + 2)) ((1 + X) * dE (t + 1)) (t + 4) := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · rw [show dE (0 + 1) = 0 from dE_one, mul_zero]; exact Narrower.zero_right _ _
  have sp : SymUnimodal (eulA (t + 1)) (t + 2) := eulA_su t
  have s1 : SymUnimodal (eulA (t + 2)) (t + 3) := eulA_su (t + 1)
  have hF := fact_pos' t
  have e2 : eulA (t + 2) = Phi (t + 2) (eulA (t + 1)) := eulA_succ t
  have e3 : eulA (t + 3) = Phi (t + 3) (eulA (t + 2)) := eulA_succ (t + 1)
  have mb : mass ((1 + X) * dE (t + 1)) (t + 4) = 2 * ((t : ℝ) * ((t + 1).factorial : ℝ)) := by
    rw [mass_one_add_X_mul (dE_sym t).vanish, mass_dE]
  have hfN : fDD t (t + 4) = 0 := by
    unfold fDD
    rw [s1.vanish (t + 4) (by omega), coeff_X_mul (eulA (t + 1)) (t + 3),
      sp.vanish (t + 3) (by omega), sp.vanish (t + 4) (by omega)]; ring
  have hf : ∀ j, j < t + 4 →
      mass ((1 + X) * dE (t + 1)) (t + 4) * (dE (t + 2)).coeff (j + 1)
        - mass (dE (t + 2)) (t + 4) * ((1 + X) * dE (t + 1)).coeff (j + 1)
      = fDD t (j + 1) - fDD t j := by
    intro j _
    rw [mb, mass_dE']
    show _ * (eulA (t + 3) - (1 + X) * eulA (t + 2)).coeff (j + 1)
      - _ * ((1 + X) * (eulA (t + 2) - (1 + X) * eulA (t + 1))).coeff (j + 1) = _
    unfold fDD
    simp only [coeff_sub, one_add_X_mul_coeff_succ]
    rw [one_add_X_mul_coeff, e3, Phi_coeff_succ, e2, Phi_coeff_succ, coeff_X_mul]
    push_cast; ring
  have hpos : ∀ j, t + 4 ≤ 2 * j + 1 → 0 ≤ fDD t j := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    unfold fDD
    rw [coeff_X_mul, e2, Phi_coeff_succ]
    refine mul_nonneg hF.le ?_
    have key := dd_pos t i htpos (by omega)
    refine le_of_le_of_eq key ?_
    push_cast; ring
  exact narrower_of_telescope (dE_sym (t + 1)) (dE_sym t).one_add_X_mul (fDD t) hfN hf hpos

/-! ### The increments and the statement -/

/-- `X · 4 D_{r,2} = X · 2 (D_r - (1 + X) D_{r-1})`, `r = t + 3`. -/
noncomputable def d2E (t : ℕ) : ℝ[X] := dE (t + 2) - (1 + X) * dE (t + 1)

theorem mass_d2E (t : ℕ) :
    mass (d2E t) (t + 4)
      = ((t : ℝ) * t + t + 2) * ((t + 1).factorial : ℝ) := by
  unfold d2E
  rw [mass_sub, mass_dE', mass_one_add_X_mul (dE_sym t).vanish, mass_dE]
  ring

/-- `D_{r,2}` is at least as concentrated as `D_r`. -/
theorem d2E_narrower_dE (t : ℕ) : Narrower (d2E t) (dE (t + 2)) (t + 4) :=
  (dE_fwd t).sub_narrower

/-- `D_{r,2}` is at least as concentrated as `T_r`. -/
theorem d2E_narrower_tauE (t : ℕ) : Narrower (d2E t) (tauE (t + 1)) (t + 4) := by
  have hF := fact_pos' t
  refine Narrower.trans ?_ ?_ ?_ (d2E_narrower_dE t) (dE_narrower_tauE t)
  · rw [mass_dE']; positivity
  · rw [mass_d2E]; positivity
  · rw [mass_tauE]; positivity

/-- `X` times the deletion increment `D_r + (c - 2) J_r + (j₀ - c + 1) T_r`, `r = t + 3`,
with `J_r = D_{r,2} + T_r / 2`. -/
noncomputable def incOrd (t : ℕ) (c j0 : ℝ) : ℝ[X] :=
  (1 / 2 : ℝ) • dE (t + 2)
    + (c - 2) • ((1 / 4 : ℝ) • d2E t + (1 / 12 : ℝ) • tauE (t + 1))
    + (j0 - c + 1) • ((1 / 6 : ℝ) • tauE (t + 1))

/-- **Every increment is at least as concentrated as `T_r`**: no condition on `j₀`. -/
theorem incOrd_narrower (t : ℕ) (c j0 : ℝ) (hc : 2 ≤ c) :
    Narrower (incOrd t c j0) (tauE (t + 1)) (t + 4) := by
  intro k
  unfold incOrd
  simp only [tail_add, tail_smul, mass_add, mass_smul]
  have h1 := dE_narrower_tauE t k
  have h2 := d2E_narrower_tauE t k
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ c - 2)]

theorem mass_incOrd (t : ℕ) (c j0 : ℝ) :
    mass (incOrd t c j0) (t + 4)
      = ((t + 1).factorial : ℝ)
        * (((t : ℝ) + 2) * t / 3 + (c - 2) * ((t : ℝ) * ((t : ℝ) - 1)) / 6
          + j0 * (((t : ℝ) + 3) * ((t : ℝ) + 2)) / 6) := by
  unfold incOrd
  simp only [mass_add, mass_smul]
  rw [mass_dE', mass_d2E, mass_tauE]
  ring

theorem mass_incOrd_nonneg (t : ℕ) (c j0 : ℝ) (hc : 2 ≤ c) (hj : 0 ≤ j0) :
    0 ≤ mass (incOrd t c j0) (t + 4) := by
  rw [mass_incOrd]
  have hF := fact_pos' t
  have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have htt : (0 : ℝ) ≤ (t : ℝ) * ((t : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h]; simp
    · have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast h
      exact mul_nonneg ht (by linarith)
  have h1 : (0 : ℝ) ≤ (c - 2) * ((t : ℝ) * ((t : ℝ) - 1)) := mul_nonneg (by linarith) htt
  have h2 : (0 : ℝ) ≤ j0 * (((t : ℝ) + 3) * ((t : ℝ) + 2)) := mul_nonneg hj (by positivity)
  have h3 : (0 : ℝ) ≤ ((t : ℝ) + 2) * t := by positivity
  exact mul_nonneg hF.le (by linarith)

/-- **Rank-three core plus coloops, ordinary Chow polynomial, rank `r = t + 3`.**
For any finite family of increments with `c ≥ 2` and `j₀ ≥ 0`, the polynomial
`X (A_r + ∑ (D_r + (c - 2) J_r + (j₀ - c + 1) T_r))` is at least as concentrated as `X A_r`. -/
theorem core_tail_ordinary (t : ℕ) {ι : Type*} (s : Finset ι) (c j0 : ι → ℝ)
    (hc : ∀ a ∈ s, 2 ≤ c a) (hj : ∀ a ∈ s, 0 ≤ j0 a) :
    Narrower (eulA (t + 3) + ∑ a ∈ s, incOrd t (c a) (j0 a)) (eulA (t + 3)) (t + 4) := by
  have hF := fact_pos' t
  refine core_tail_poly s (t + 4) (eulA (t + 3)) (tauE (t + 1))
    (fun a => incOrd t (c a) (j0 a)) ?_ ?_ ?_ ?_ (tauE_narrower t)
  · rw [eulA_mass_three]; positivity
  · rw [mass_tauE]; positivity
  · intro a ha; exact mass_incOrd_nonneg t (c a) (j0 a) (hc a ha) (hj a ha)
  · intro a ha; exact incOrd_narrower t (c a) (j0 a) (hc a ha)

end ChowTail

#print axioms ChowTail.tauE_narrower
#print axioms ChowTail.dE_narrower_tauE
#print axioms ChowTail.dE_fwd
#print axioms ChowTail.incOrd_narrower
#print axioms ChowTail.core_tail_ordinary
