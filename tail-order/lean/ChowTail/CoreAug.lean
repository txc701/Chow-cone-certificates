import Mathlib
import ChowTail.BinEul

/-!
# Rank-three core plus coloops, augmented Chow polynomial

For `M = N ⊕ B_{r-3}` with `N` a loopless matroid of rank three, deleting the points of the
simplified core down to a basis gives (augmented deletion formula, outside Lean)

  `H̃_M = G_r + ∑ Δ̃`,   `Δ̃ = E_r + (c - 2) J⁺_r + (j₀ - c + 1) T⁺_r`,

one increment for each deleted point (`c ≥ 2` lines through it, `j₀` of them two-point lines,
`0 ≤ j₀ ≤ 2 c - 3`), where `G_r` is the binomial Eulerian polynomial and

  `2 E_r = G_r - (1 + X) G_{r-1} + X G_{r-2}`,
  `3 T⁺_r = E_r + (1 + X) E_{r-1}`,   `3 J⁺_r = 2 E_r - (1 + X) E_{r-1}`.

With `binEul n = G_n`, `E2 n = 2 E_{n+2}`, `Eaug n = E_{n+2}` and `r = n + 3`:

* `E2_fwd`: `E_r` is at least as concentrated as `(1 + X) E_{r-1}`.  Both are mixtures of the
  terms `(1 + X)^{r-2-k} y_k`, with weights `C(r-2, k)` and `C(r-3, k)`; the terms form a chain
  by the forward comparison of the family `y`.
* `E2_narrower_binEul`: `E_r` is at least as concentrated as `G_r`.  With
  `O_l = (1 + X)^{r-l} d_l`, `G_r = ∑ C(r, l) O_l` and
  `2 E_r = ∑ C(r-1, l-1) O_l + ∑ C(r-2, l) X (1 + X)^{r-2-l} d_l`; each term of the second sum
  is at least as concentrated as `O_l` and has a quarter of its mass (`X` against `(1 + X)^2`).
  The resulting weights are `C(r, l) φ(l)` with `φ(l) = l^2 + (2 r - 3) l + r (r - 1)`
  increasing, and the `O_l` form a chain.
* `mass_E2_growth`: `mass E_r ≥ 4 mass E_{r-1}`.
* `incAug_narrower`: every increment is at least as concentrated as `E_r` (uses
  `j₀ ≤ 2 c - 3`);
* `core_tail_augmented`: `G_r + ∑ Δ̃` is at least as concentrated as `G_r`.

No real roots, no interlacing and no gamma-positivity are used.
-/

open Finset Polynomial

namespace ChowTail

/-! ### `E_r` against `(1 + X) E_{r-1}` -/

/-- **`E_r` is at least as concentrated as `(1 + X) E_{r-1}`** (`r = n + 3`). -/
theorem E2_fwd (n : ℕ) : Narrower (E2 (n + 1)) ((1 + X) * E2 n) (n + 3) := by
  rw [E2_eq_Bt, E2_eq_Bt, one_add_X_mul_Bt]
  have hq : ∀ i j, i ≤ j → j < n + 2 →
      Narrower ((1 + X) ^ (n + 1 - j) * yF j) ((1 + X) ^ (n + 1 - i) * yF i) (n + 3) := by
    intro i j hij hj
    exact pchain yF 2 (n + 1) 0 (fun s _ => yF_su s) (fun s _ => (mass_yF_pos_double s).1)
      (fun s _ => (yF_fwd_rev s).1) i j (Nat.zero_le i) hij (by omega)
  exact uniform_tail_poly (n + 2) n (n + 3) (fun k => (1 + X) ^ (n + 1 - k) * yF k) hq

/-! ### Masses of `E_r` -/

theorem E2_vanish (n : ℕ) : ∀ j, n + 2 < j → (E2 n).coeff j = 0 := by
  rw [E2_eq_Bt]
  exact Bt_vanish yF 2 (fun k => (yF_su k).vanish) n

theorem mass_E2 (n : ℕ) :
    mass (E2 n) (n + 2)
      = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (2 ^ (n - k) * mass (yF k) (k + 2)) := by
  rw [E2_eq_Bt]
  exact mass_Bt yF 2 (fun k => (yF_su k).vanish) n

theorem mass_E2_pos (n : ℕ) : 0 < mass (E2 n) (n + 2) := by
  rw [mass_E2]
  refine sum_pos (fun k hk => ?_) nonempty_range_add_one
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  have hc : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk'
  exact mul_pos hc (mul_pos (by positivity) (mass_yF_pos_double k).1)

/-- **`mass E_r ≥ 4 mass E_{r-1}`.** -/
theorem mass_E2_growth (n : ℕ) : 4 * mass (E2 n) (n + 2) ≤ mass (E2 (n + 1)) (n + 3) := by
  have h1 : E2 (n + 1) = (1 + X) * E2 n + Bt (fun k => yF (k + 1)) n := by
    rw [E2_eq_Bt, E2_eq_Bt]; exact Bt_succ yF n
  have h2 : mass ((1 + X) * E2 n) (n + 3) = 2 * mass (E2 n) (n + 2) :=
    mass_one_add_X_mul (E2_vanish n)
  have h3 : mass (Bt (fun k => yF (k + 1)) n) (n + 3)
      = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (2 ^ (n - k) * mass (yF (k + 1)) (k + 3)) :=
    mass_Bt (fun k => yF (k + 1)) 3 (fun k => (yF_su (k + 1)).vanish) n
  have h4 : 2 * mass (E2 n) (n + 2) ≤ mass (Bt (fun k => yF (k + 1)) n) (n + 3) := by
    rw [h3, mass_E2, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have hd := (mass_yF_pos_double k).2
    have hc : (0 : ℝ) ≤ (n.choose k : ℝ) * 2 ^ (n - k) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hd hc]
  rw [h1, mass_add, h2]
  linarith

/-! ### The weights `C(r, l) φ(l)` -/

/-- The weight `φ(l) = l^2 + (2 n + 1) l + (n + 2)(n + 1)`, that is
`4 (N - 1) l + (N - l)(N - l - 1)` with `N = n + 2`. -/
noncomputable def phiW (n l : ℕ) : ℝ :=
  (l : ℝ) ^ 2 + (2 * (n : ℝ) + 1) * l + ((n : ℝ) + 2) * ((n : ℝ) + 1)

theorem phiW_mono (n i j : ℕ) (hij : i ≤ j) : phiW n i ≤ phiW n j := by
  unfold phiW
  have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [mul_nonneg (sub_nonneg.mpr h)
    (by positivity : (0 : ℝ) ≤ (j : ℝ) + i + 2 * n + 1)]

theorem choose_shift_one (n k : ℕ) :
    ((n + 2).choose (k + 1) : ℝ) * ((k : ℝ) + 1) = ((n : ℝ) + 2) * ((n + 1).choose k : ℝ) := by
  have h : (n + 2) * (n + 1).choose k = (n + 2).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (n + 1) k
  have h' : ((n : ℝ) + 2) * ((n + 1).choose k : ℝ)
      = ((n + 2).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast h
  linarith

theorem choose_shift_two (n l : ℕ) (hl : l ≤ n) :
    ((n + 2).choose l : ℝ) * (((n : ℝ) + 2 - l) * ((n : ℝ) + 1 - l))
      = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.choose l : ℝ) := by
  have h1 : n.choose l * (n + 1) = (n + 1).choose l * (n + 1 - l) := Nat.choose_mul_succ_eq n l
  have h2 : (n + 1).choose l * (n + 2) = (n + 2).choose l * (n + 2 - l) :=
    Nat.choose_mul_succ_eq (n + 1) l
  have e1 : ((n + 1 - l : ℕ) : ℝ) = (n : ℝ) + 1 - l := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((n + 2 - l : ℕ) : ℝ) = (n : ℝ) + 2 - l := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have H1 : (n.choose l : ℝ) * ((n : ℝ) + 1)
      = ((n + 1).choose l : ℝ) * ((n : ℝ) + 1 - l) := by
    rw [← e1]; exact_mod_cast h1
  have H2 : ((n + 1).choose l : ℝ) * ((n : ℝ) + 2)
      = ((n + 2).choose l : ℝ) * ((n : ℝ) + 2 - l) := by
    rw [← e2]; exact_mod_cast h2
  linear_combination (-((n : ℝ) + 1 - l)) * H2 - ((n : ℝ) + 2) * H1

/-- The weights `4 C(n+1, l-1) + C(n, l)` are `C(n+2, l) φ(l) / ((n+2)(n+1))`. -/
theorem phi_sum_identity (n : ℕ) (u : ℕ → ℝ) :
    ((n : ℝ) + 2) * ((n : ℝ) + 1)
        * (∑ j ∈ range (n + 2), 4 * ((n + 1).choose j : ℝ) * u (j + 1)
            + ∑ j ∈ range (n + 1), (n.choose j : ℝ) * u j)
      = ∑ l ∈ range (n + 3), ((n + 2).choose l : ℝ) * phiW n l * u l := by
  have split : ∀ l : ℕ, ((n + 2).choose l : ℝ) * phiW n l * u l
      = 4 * ((n : ℝ) + 1) * (((n + 2).choose l : ℝ) * (l : ℝ) * u l)
        + ((n + 2).choose l : ℝ) * (((n : ℝ) + 2 - l) * ((n : ℝ) + 1 - l)) * u l := by
    intro l; unfold phiW; ring
  have S1 : ∑ l ∈ range (n + 3), ((n + 2).choose l : ℝ) * (l : ℝ) * u l
      = ((n : ℝ) + 2) * ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) * u (j + 1) := by
    rw [sum_range_succ', mul_sum]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun j _ => ?_
    have h := choose_shift_one n j
    push_cast
    linear_combination u (j + 1) * h
  have S2 : ∑ l ∈ range (n + 3),
        ((n + 2).choose l : ℝ) * (((n : ℝ) + 2 - l) * ((n : ℝ) + 1 - l)) * u l
      = ((n : ℝ) + 2) * ((n : ℝ) + 1) * ∑ j ∈ range (n + 1), (n.choose j : ℝ) * u j := by
    have z1 : ((n + 2).choose (n + 1) : ℝ)
        * (((n : ℝ) + 2 - ((n + 1 : ℕ) : ℝ)) * ((n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ))) * u (n + 1)
        = 0 := by
      push_cast; ring
    have z2 : ((n + 2).choose (n + 2) : ℝ)
        * (((n : ℝ) + 2 - ((n + 2 : ℕ) : ℝ)) * ((n : ℝ) + 1 - ((n + 2 : ℕ) : ℝ))) * u (n + 2)
        = 0 := by
      push_cast; ring
    rw [sum_range_succ _ (n + 2), sum_range_succ _ (n + 1), z1, z2, add_zero, add_zero, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have h := choose_shift_two n j (by have := mem_range.mp hj; omega)
    linear_combination u j * h
  have e4 : ∑ j ∈ range (n + 2), 4 * ((n + 1).choose j : ℝ) * u (j + 1)
      = 4 * ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) * u (j + 1) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl (fun l _ => split l), sum_add_distrib, ← mul_sum, S1, S2, e4]
  ring

theorem tilt_finish (K TE MG TG ME Bt' Bm : ℝ) (hK : 0 < K) (hMG : 0 ≤ MG)
    (h1 : K * TE ≤ Bt') (h2 : K * ME = Bm) (h3 : Bt' * MG ≤ TG * Bm) : TE * MG ≤ TG * ME := by
  refine le_of_mul_le_mul_left ?_ hK
  calc K * (TE * MG) = (K * TE) * MG := by ring
    _ ≤ Bt' * MG := mul_le_mul_of_nonneg_right h1 hMG
    _ ≤ TG * Bm := h3
    _ = K * (TG * ME) := by rw [← h2]; ring

/-- **The tilt for the binomial Eulerian polynomial**, in terms of masses `m`, `mi` and tails
`t`, `ti` of the terms `O_l` and `I_l`. -/
theorem binEul_tilt (n : ℕ) (m t mi ti : ℕ → ℝ)
    (hchain : ∀ i j, i ≤ j → j ≤ n + 2 → t j * m i ≤ t i * m j)
    (hm0 : ∀ l, l ≤ n + 2 → 0 ≤ m l)
    (hmi : ∀ j, j ≤ n → m j = 4 * mi j)
    (hti : ∀ j, j ≤ n → 4 * ti j ≤ t j) :
    (∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) * t (j + 1)
        + ∑ j ∈ range (n + 1), (n.choose j : ℝ) * ti j)
      * (∑ l ∈ range (n + 3), ((n + 2).choose l : ℝ) * m l)
    ≤ (∑ l ∈ range (n + 3), ((n + 2).choose l : ℝ) * t l)
      * (∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) * m (j + 1)
        + ∑ j ∈ range (n + 1), (n.choose j : ℝ) * mi j) := by
  have hMG : 0 ≤ ∑ l ∈ range (n + 3), ((n + 2).choose l : ℝ) * m l :=
    sum_nonneg fun l hl =>
      mul_nonneg (Nat.cast_nonneg _) (hm0 l (by have := mem_range.mp hl; omega))
  have hM : 4 * (∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) * m (j + 1)
        + ∑ j ∈ range (n + 1), (n.choose j : ℝ) * mi j)
      = ∑ j ∈ range (n + 2), 4 * ((n + 1).choose j : ℝ) * m (j + 1)
        + ∑ j ∈ range (n + 1), (n.choose j : ℝ) * m j := by
    rw [mul_add, mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun j _ => by ring
    · refine sum_congr rfl fun j hj => ?_
      rw [hmi j (by have := mem_range.mp hj; omega)]; ring
  have hT : 4 * (∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) * t (j + 1)
        + ∑ j ∈ range (n + 1), (n.choose j : ℝ) * ti j)
      ≤ ∑ j ∈ range (n + 2), 4 * ((n + 1).choose j : ℝ) * t (j + 1)
        + ∑ j ∈ range (n + 1), (n.choose j : ℝ) * t j := by
    rw [mul_add, mul_sum, mul_sum]
    refine add_le_add (le_of_eq (sum_congr rfl fun j _ => by ring))
      (sum_le_sum fun j hj => ?_)
    have h := hti j (by have := mem_range.mp hj; omega)
    have hc : (0 : ℝ) ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h hc]
  have hφm := phi_sum_identity n m
  have hφt := phi_sum_identity n t
  have hw : ∀ i ∈ range (n + 3), ∀ j ∈ range (n + 3), i ≤ j →
      ((n + 2).choose i : ℝ) * phiW n i * ((n + 2).choose j : ℝ)
        ≤ ((n + 2).choose j : ℝ) * phiW n j * ((n + 2).choose i : ℝ) := by
    intro i _ j _ hij
    have h := phiW_mono n i j hij
    have hc : (0 : ℝ) ≤ ((n + 2).choose i : ℝ) * ((n + 2).choose j : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h hc]
  have hτ : ∀ i ∈ range (n + 3), ∀ j ∈ range (n + 3), i ≤ j → t j * m i ≤ t i * m j := by
    intro i _ j hj hij
    exact hchain i j hij (by have := mem_range.mp hj; omega)
  have htilt : (∑ l ∈ range (n + 3), ((n + 2).choose l : ℝ) * phiW n l * t l)
        * (∑ l ∈ range (n + 3), ((n + 2).choose l : ℝ) * m l)
      ≤ (∑ l ∈ range (n + 3), ((n + 2).choose l : ℝ) * t l)
        * (∑ l ∈ range (n + 3), ((n + 2).choose l : ℝ) * phiW n l * m l) :=
    tilt_cross (range (n + 3)) m t (fun l => ((n + 2).choose l : ℝ))
      (fun l => ((n + 2).choose l : ℝ) * phiW n l) hw hτ
  have hK : (0 : ℝ) < ((n : ℝ) + 2) * ((n : ℝ) + 1) * 4 := by positivity
  have hK' : (0 : ℝ) ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) := by positivity
  refine tilt_finish (((n : ℝ) + 2) * ((n : ℝ) + 1) * 4) _ _ _ _ _ _ hK hMG ?_ ?_ htilt
  · rw [← hφt]
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hT hK')
  · rw [← hφm, ← hM]; ring

/-! ### The terms `O_l` and `I_l` -/

/-- `O_l = (1 + X)^{N-l} d_l`, the terms of the binomial Eulerian polynomial of index `N`. -/
noncomputable def Oat (N l : ℕ) : ℝ[X] := (1 + X) ^ (N - l) * der l

/-- `I_j = X (1 + X)^{n-j} d_j`, the terms of `X` times the binomial Eulerian polynomial. -/
noncomputable def Iat (n j : ℕ) : ℝ[X] := X * ((1 + X) ^ (n - j) * der j)

theorem Oat_adm (N l : ℕ) (hl : l ≤ N) : Adm (Oat N l) N := by
  unfold Oat
  exact ((symUnimodal_pow (N - l)).adm.mul (der_su l).adm).of_eq (by omega)

theorem Iat_adm (n j : ℕ) (hj : j ≤ n) : Adm (Iat n j) (n + 2) := by
  unfold Iat
  exact (symUnimodal_X.adm.mul
    ((symUnimodal_pow (n - j)).adm.mul (der_su j).adm)).of_eq (by omega)

theorem mass_Oat (N l : ℕ) (hl : l ≤ N) :
    mass (Oat N l) N = 2 ^ (N - l) * (numDerangements l : ℝ) := by
  have h := mass_pow_mul (N - l) (der_su l).vanish
  rw [Nat.sub_add_cancel hl, der_mass] at h
  exact h

theorem mass_Iat (n j : ℕ) (hj : j ≤ n) :
    mass (Iat n j) (n + 2) = 2 ^ (n - j) * (numDerangements j : ℝ) := by
  have hv : ((1 + X) ^ (n - j) * der j).coeff (n + 1) = 0 :=
    vanish_mul (symUnimodal_pow (n - j)).vanish (der_su j).vanish (n + 1) (by omega)
  have h := mass_pow_mul (n - j) (der_su j).vanish
  rw [Nat.sub_add_cancel hj, der_mass] at h
  unfold Iat
  rw [mass_X_mul _ n hv, h]

theorem mass_Oat_Iat (n j : ℕ) (hj : j ≤ n) :
    mass (Oat (n + 2) j) (n + 2) = 4 * mass (Iat n j) (n + 2) := by
  rw [mass_Oat (n + 2) j (by omega), mass_Iat n j hj,
    show n + 2 - j = (n - j) + 2 by omega, pow_add]
  ring

/-- `I_j` is at least as concentrated as `O_j`: `X` against `(1 + X)^2`. -/
theorem Iat_narrower (n j : ℕ) (hj : j ≤ n) :
    Narrower (Iat n j) (Oat (n + 2) j) (n + 2) := by
  have a1 : Adm (X * (1 + X) ^ (n - j)) (2 + (n - j)) :=
    symUnimodal_X.adm.mul (symUnimodal_pow (n - j)).adm
  have a2 : Adm ((1 + X) ^ 2 * (1 + X) ^ (n - j)) (2 + (n - j)) :=
    (symUnimodal_pow 2).adm.mul (symUnimodal_pow (n - j)).adm
  have h1 : Narrower (X * (1 + X) ^ (n - j)) ((1 + X) ^ 2 * (1 + X) ^ (n - j)) (2 + (n - j)) :=
    Narrower.mul_right symUnimodal_X.vanish (symUnimodal_pow 2).vanish
      (symUnimodal_pow (n - j)) X_narrower_sq
  have h2 := Narrower.mul_right a1.vanish a2.vanish (der_su j) h1
  refine h2.of_eq ?_ ?_ (by omega)
  · unfold Iat; ring
  · unfold Oat
    rw [show n + 2 - j = 2 + (n - j) by omega, pow_add]

theorem tail_Iat_le (n j k : ℕ) (hj : j ≤ n) :
    4 * tail (Iat n j) (n + 2) k ≤ tail (Oat (n + 2) j) (n + 2) k :=
  tail_le_of_narrower (Iat_adm n j hj).nonneg (Oat_adm (n + 2) j (by omega)).nonneg
    (mass_Oat_Iat n j hj) (Iat_narrower n j hj) k

/-- **The terms of the binomial Eulerian polynomial form a chain.** -/
theorem Oat_chain (N i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
    Narrower (Oat N j) (Oat N i) N := by
  have hz : Oat N 1 = 0 := by unfold Oat; rw [der_one, mul_zero]
  have hreg : ∀ a b, 2 ≤ a → a ≤ b → b ≤ N → Narrower (Oat N b) (Oat N a) N := by
    intro a b ha hab hb
    exact pchain der 0 N 2 (fun s _ => der_su s)
      (fun s hs => by
        obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
        show 0 < mass (der (u + 2)) (u + 2)
        rw [der_mass]; exact_mod_cast numDerangements_pos' u)
      (fun s hs => by
        obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
        exact (der_fwd_rev u).1)
      a b ha hab hb
  rcases Nat.lt_or_ge i 2 with hi | hi
  · rcases Nat.eq_or_lt_of_le hij with heq | hlt
    · rw [heq]; exact Narrower.refl _ _
    · interval_cases i
      · rcases Nat.lt_or_ge j 2 with hj2 | hj2
        · have hj1 : j = 1 := by omega
          rw [hj1, hz]; exact Narrower.zero_left _ _
        · have h02 : Narrower (Oat N 2) (Oat N 0) N := by
            have h := Narrower.mul_left symUnimodal_X.vanish (symUnimodal_pow 2).vanish
              (symUnimodal_pow (N - 2)) X_narrower_sq
            refine h.of_eq ?_ ?_ (by omega)
            · unfold Oat; rw [der_two]
            · unfold Oat
              rw [der_zero, mul_one, ← pow_add]
              congr 1
              omega
          have hpos2 : 0 < mass (Oat N 2) N := by
            rw [mass_Oat N 2 (by omega)]
            have hd : (0 : ℝ) < (numDerangements 2 : ℝ) := by
              exact_mod_cast numDerangements_pos' 0
            exact mul_pos (by positivity) hd
          exact Narrower.trans hpos2 (Oat_adm N j hj).mass_nonneg
            (Oat_adm N 0 (by omega)).mass_nonneg (hreg 2 j (le_refl 2) hj2 hj) h02
      · rw [hz]; exact Narrower.zero_right _ _
  · exact hreg i j hi hij hj

/-! ### `E_r` against the binomial Eulerian polynomial -/

theorem E2_eq_atoms (n : ℕ) :
    E2 n = ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) • Oat (n + 2) (j + 1)
      + ∑ j ∈ range (n + 1), (n.choose j : ℝ) • Iat n j := by
  have h1 : binEul (n + 2) = (1 + X) * binEul (n + 1) + Bt (fun k => der (k + 1)) (n + 1) :=
    Bt_succ der (n + 1)
  have h2 : Bt (fun k => der (k + 1)) (n + 1)
      = ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) • Oat (n + 2) (j + 1) := by
    unfold Bt Oat
    refine sum_congr rfl fun j _ => ?_
    rw [show n + 2 - (j + 1) = n + 1 - j by omega]
  have h3 : X * binEul n = ∑ j ∈ range (n + 1), (n.choose j : ℝ) • Iat n j := by
    unfold binEul Bt Iat
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_smul_comm _ _ _
  unfold E2
  rw [h1, h2, h3]
  ring

/-- **`E_r` is at least as concentrated as the binomial Eulerian polynomial `G_r`**
(`r = n + 2`). -/
theorem E2_narrower_binEul (n : ℕ) : Narrower (E2 n) (binEul (n + 2)) (n + 2) := by
  intro k
  have hG : binEul (n + 2) = ∑ l ∈ range (n + 3), ((n + 2).choose l : ℝ) • Oat (n + 2) l := rfl
  rw [E2_eq_atoms, hG]
  simp only [tail_add, tail_sum, tail_smul, mass_add, mass_sum, mass_smul]
  exact binEul_tilt n (fun l => mass (Oat (n + 2) l) (n + 2))
    (fun l => tail (Oat (n + 2) l) (n + 2) k)
    (fun j => mass (Iat n j) (n + 2)) (fun j => tail (Iat n j) (n + 2) k)
    (fun i j hij hj => Oat_chain (n + 2) i j hij hj k)
    (fun l hl => (Oat_adm (n + 2) l hl).mass_nonneg)
    (fun j hj => mass_Oat_Iat n j hj)
    (fun j hj => tail_Iat_le n j k hj)

/-! ### The increments and the statement -/

/-- `E_{n+2}`, where `2 E_r = G_r - (1 + X) G_{r-1} + X G_{r-2}`. -/
noncomputable def Eaug (n : ℕ) : ℝ[X] := (1 / 2 : ℝ) • E2 n

theorem Eaug_vanish (n : ℕ) : ∀ j, n + 2 < j → (Eaug n).coeff j = 0 := by
  intro j hj
  unfold Eaug
  rw [coeff_smul, E2_vanish n j hj, smul_zero]

theorem mass_Eaug (n : ℕ) : mass (Eaug n) (n + 2) = 1 / 2 * mass (E2 n) (n + 2) :=
  mass_smul _ _ _

/-- `E_r` is at least as concentrated as `G_r`. -/
theorem Eaug_narrower_binEul (n : ℕ) : Narrower (Eaug n) (binEul (n + 2)) (n + 2) :=
  Narrower.smul_left _ (by norm_num) (E2_narrower_binEul n)

/-- `E_r` is at least as concentrated as `(1 + X) E_{r-1}`. -/
theorem Eaug_fwd (n : ℕ) : Narrower (Eaug (n + 1)) ((1 + X) * Eaug n) (n + 3) := by
  unfold Eaug
  rw [mul_smul_comm]
  exact Narrower.smul_left _ (by norm_num) (Narrower.smul_right _ (by norm_num) (E2_fwd n))

/-- The augmented deletion increment `E_r + (c - 2) J⁺_r + (j₀ - c + 1) T⁺_r`, `r = n + 3`,
with `3 J⁺_r = 2 E_r - (1 + X) E_{r-1}` and `3 T⁺_r = E_r + (1 + X) E_{r-1}`. -/
noncomputable def incAug (n : ℕ) (c j0 : ℝ) : ℝ[X] :=
  Eaug (n + 1)
    + (c - 2) • ((1 / 3 : ℝ) • ((2 : ℝ) • Eaug (n + 1) - (1 + X) * Eaug n))
    + (j0 - c + 1) • ((1 / 3 : ℝ) • (Eaug (n + 1) + (1 + X) * Eaug n))

/-- **Every increment is at least as concentrated as `E_r`**, provided `j₀ ≤ 2 c - 3`. -/
theorem incAug_narrower (n : ℕ) (c j0 : ℝ) (hj : j0 ≤ 2 * c - 3) :
    Narrower (incAug n c j0) (Eaug (n + 1)) (n + 3) := by
  intro k
  unfold incAug
  simp only [tail_add, tail_sub, tail_smul, mass_add, mass_sub, mass_smul]
  have h := Eaug_fwd n k
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ (2 * c - 3 - j0) / 3)]

theorem mass_incAug_nonneg (n : ℕ) (c j0 : ℝ) (hc : 2 ≤ c) (hj : 0 ≤ j0) :
    0 ≤ mass (incAug n c j0) (n + 3) := by
  have hP : mass ((1 + X) * Eaug n) (n + 3) = 2 * mass (Eaug n) (n + 2) :=
    mass_one_add_X_mul (Eaug_vanish n)
  have hg : 4 * mass (Eaug n) (n + 2) ≤ mass (Eaug (n + 1)) (n + 3) := by
    have h := mass_E2_growth n
    have e1 : mass (Eaug (n + 1)) (n + 3) = 1 / 2 * mass (E2 (n + 1)) (n + 3) := mass_Eaug (n + 1)
    rw [e1, mass_Eaug]
    linarith
  have h0 : 0 < mass (Eaug n) (n + 2) := by
    rw [mass_Eaug]
    have := mass_E2_pos n
    linarith
  unfold incAug
  simp only [mass_add, mass_sub, mass_smul]
  rw [hP]
  nlinarith [mul_le_mul_of_nonneg_left hg (by linarith : (0 : ℝ) ≤ (c + j0) / 3),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * j0 + 2) h0.le]

/-- **Rank-three core plus coloops, augmented Chow polynomial, rank `r = n + 3`.**
For any finite family of increments with `c ≥ 2` and `0 ≤ j₀ ≤ 2 c - 3`, the polynomial
`G_r + ∑ (E_r + (c - 2) J⁺_r + (j₀ - c + 1) T⁺_r)` is at least as concentrated as the binomial
Eulerian polynomial `G_r`. -/
theorem core_tail_augmented (n : ℕ) {ι : Type*} (s : Finset ι) (c j0 : ι → ℝ)
    (hc : ∀ a ∈ s, 2 ≤ c a) (hj : ∀ a ∈ s, 0 ≤ j0 a) (hj' : ∀ a ∈ s, j0 a ≤ 2 * c a - 3) :
    Narrower (binEul (n + 3) + ∑ a ∈ s, incAug n (c a) (j0 a)) (binEul (n + 3)) (n + 3) := by
  refine core_tail_poly s (n + 3) (binEul (n + 3)) (Eaug (n + 1))
    (fun a => incAug n (c a) (j0 a)) ?_ ?_ ?_ ?_ (Eaug_narrower_binEul (n + 1))
  · exact mass_binEul_nonneg (n + 3)
  · have e1 : mass (Eaug (n + 1)) (n + 3) = 1 / 2 * mass (E2 (n + 1)) (n + 3) := mass_Eaug (n + 1)
    rw [e1]
    have := mass_E2_pos (n + 1)
    linarith
  · intro a ha; exact mass_incAug_nonneg n (c a) (j0 a) (hc a ha) (hj a ha)
  · intro a ha; exact incAug_narrower n (c a) (j0 a) (hj' a ha)

end ChowTail

#print axioms ChowTail.E2_fwd
#print axioms ChowTail.phi_sum_identity
#print axioms ChowTail.Oat_chain
#print axioms ChowTail.E2_narrower_binEul
#print axioms ChowTail.mass_E2_growth
#print axioms ChowTail.incAug_narrower
#print axioms ChowTail.core_tail_augmented
