import Mathlib
import ChowTail.Reference

/-!
# Binomial transforms of families with the derangement recurrence

For a family `c_0, c_1, …` of polynomials, `c_m` of ambient degree `m + ε`, the binomial
transform is `Bt c n = ∑_k C(n, k) (1 + X)^{n-k} c_k`, of ambient degree `n + ε`.  This file
collects what is needed to compare binomial transforms in the order of concentration; it is
used for the mixed coefficients of sums of lines (`LinesAug`, `LinesOrd`).

* `SymUnimodal.one_add_X_mul`, `Rat.one_add_X_mul`: multiplication by `1 + X` preserves
  symmetric unimodality and the ratio inequality.
* `DerRec c ε μ`: the recurrence of the derangement polynomials,
  `c_1 = Φ_ε c_0`, `c_{m+2} = Φ_{m+1+ε} c_{m+1} + μ_m X c_m` with `μ_m ≥ 0`, started at a
  symmetric unimodal `c_0` with the ratio inequality.  Then every `c_m` is symmetric unimodal
  with the ratio inequality (`DerRec.su_rat`), and the forward and reverse comparisons hold
  (`DerRec.fwd_rev`).
* `PChain c ε`: the terms `(1 + X)^{N-s} c_s`, `s ≤ N`, become more concentrated with `s`.
  `DerRec.pchain_of_pos`, `DerRec.pchain_zero`: families with the recurrence have this
  property; `PChain.shift`, `PChain.shiftN`: it passes to shifted families.
* Three comparisons of binomial transforms of a family with `PChain`:
  `Bt_fwd`:  `Bt c (n + 1)` against `(1 + X) Bt c n`;
  `Bt_shift_narrower`:  `Bt (shift c) n` against `Bt c (n + 1)`;
  `Bt_lift_narrower`:  `Bt (lift c) n` against `Bt c (n + 2)`,
  where `lift c m = c_{m+2} + (1 + X) c_{m+1} + X c_m`.
* `Phi_Bt`: the operator `Φ` on a binomial transform.
* `chain_of_steps'`, `Narrower.sum`, `mixture_narrower`: chains and mixtures.

No real roots, no interlacing and no gamma-positivity are used.
-/

open Finset Polynomial

namespace ChowTail

/-! ### Additions to the calculus -/

theorem SymUnimodal.of_eq {p : ℝ[X]} {D D' : ℕ} (h : SymUnimodal p D) (hD : D = D') :
    SymUnimodal p D' := hD ▸ h

theorem Rat.of_eq {p : ℝ[X]} {D D' : ℕ} (h : Rat p D) (hD : D = D') : Rat p D' := hD ▸ h

/-- Multiplication by `1 + X` preserves symmetric unimodality. -/
theorem SymUnimodal.one_add_X_mul {p : ℝ[X]} {D : ℕ} (h : SymUnimodal p D) :
    SymUnimodal ((1 + X) * p) (D + 1) where
  vanish := h.sym.one_add_X_mul.vanish
  symm := h.sym.one_add_X_mul.symm
  nonneg := by rw [one_add_X_mul_coeff_zero]; exact h.nonneg
  mono := by
    intro j hj
    cases j with
    | zero =>
      rw [one_add_X_mul_coeff_zero, one_add_X_mul_coeff_succ]
      have := h.coeff_nonneg (0 + 1)
      linarith
    | succ i =>
      rw [one_add_X_mul_coeff_succ, one_add_X_mul_coeff_succ]
      have h1 := h.mono i (by omega)
      have h2 : p.coeff (i + 1) ≤ p.coeff (i + 1 + 1) := by
        rcases Nat.lt_or_ge (2 * i + 3) D with hlt | hge
        · exact h.mono (i + 1) (by omega)
        · have hs := h.symm (i + 1) (by omega)
          rw [show D - (i + 1) = i + 1 + 1 by omega] at hs
          exact le_of_eq hs.symm
      linarith

/-- Multiplication by `1 + X` preserves the ratio inequality of a symmetric polynomial. -/
theorem Rat.one_add_X_mul {p : ℝ[X]} {D : ℕ} (h : Sym p D) (hp : Rat p D) :
    Rat ((1 + X) * p) (D + 1) := by
  intro j hj
  cases j with
  | zero =>
    obtain rfl : D = 0 := by omega
    rw [one_add_X_mul_coeff_succ, one_add_X_mul_coeff_zero, h.vanish (0 + 1) (by omega)]
    simp
  | succ i =>
    rw [one_add_X_mul_coeff_succ, one_add_X_mul_coeff_succ]
    have h1 := hp (i + 1) (by omega)
    rcases Nat.lt_or_ge D (2 * i + 2) with hlt | hge
    · have h2 := hp i (by omega)
      push_cast at h1 ⊢
      linarith
    · obtain rfl : D = 2 * i + 2 := by omega
      have hs := h.symm i (by omega)
      rw [show 2 * i + 2 - i = i + 1 + 1 by omega] at hs
      rw [hs]
      push_cast
      apply le_of_eq
      ring

/-! ### Chains and mixtures -/

/-- A chain of single steps gives all pairs; positive mass is needed only strictly between the
two ends. -/
theorem chain_of_steps' (P : ℕ → ℝ[X]) (D a b : ℕ)
    (hnn : ∀ s, a ≤ s → s ≤ b → 0 ≤ mass (P s) D)
    (hpos : ∀ s, a < s → s < b → 0 < mass (P s) D)
    (hstep : ∀ s, a ≤ s → s + 1 ≤ b → Narrower (P (s + 1)) (P s) D) :
    ∀ i j, a ≤ i → i ≤ j → j ≤ b → Narrower (P j) (P i) D := by
  intro i j hi hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact Narrower.refl _ _
  | succ j hij ih =>
    intro hj
    rcases Nat.eq_or_lt_of_le hij with heq | hlt
    · rw [← heq]; exact hstep i hi (by omega)
    · exact Narrower.trans (hpos j (by omega) (by omega)) (hnn (j + 1) (by omega) hj)
        (hnn i hi (by omega)) (hstep j (by omega) hj) (ih (by omega))

/-- A sum of polynomials that are at least as concentrated as `q` is so too. -/
theorem Narrower.sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (q : ℝ[X]) (D : ℕ)
    (h : ∀ a ∈ s, Narrower (f a) q D) : Narrower (∑ a ∈ s, f a) q D := by
  intro k
  rw [tail_sum, mass_sum, sum_mul, mul_sum]
  exact sum_le_sum fun a ha => h a ha k

/-- **Mixtures of a chain.**  If the terms `P k` become more concentrated with `k` and the
weights `β` are tilted towards larger `k` compared with `α` (likelihood-ratio order), the
mixture with weights `β` is at least as concentrated as that with weights `α`. -/
theorem mixture_narrower (P : ℕ → ℝ[X]) (D b : ℕ)
    (hP : ∀ i j, i ≤ j → j ≤ b → Narrower (P j) (P i) D) (α β : ℕ → ℝ)
    (hw : ∀ i j, i ≤ j → j ≤ b → β i * α j ≤ β j * α i) :
    Narrower (∑ k ∈ range (b + 1), β k • P k) (∑ k ∈ range (b + 1), α k • P k) D := by
  intro k
  simp only [tail_sum, tail_smul, mass_sum, mass_smul]
  exact tilt_cross (range (b + 1)) (fun s => mass (P s) D) (fun s => tail (P s) D k) α β
    (fun i _ j hj hij => hw i j hij (by have := mem_range.mp hj; omega))
    (fun i _ j hj hij => hP i j hij (by have := mem_range.mp hj; omega) k)

/-! ### The derangement recurrence -/

/-- The recurrence of the derangement polynomials with ambient degrees shifted by `ε` and
multipliers `μ`. -/
structure DerRec (c : ℕ → ℝ[X]) (ε : ℕ) (μ : ℕ → ℝ) : Prop where
  su0 : SymUnimodal (c 0) ε
  rat0 : Rat (c 0) ε
  base : c 1 = Phi ε (c 0)
  step : ∀ m, c (m + 2) = Phi (m + 1 + ε) (c (m + 1)) + μ m • (X * c m)
  mu_nonneg : ∀ m, 0 ≤ μ m

variable {c : ℕ → ℝ[X]} {ε : ℕ} {μ : ℕ → ℝ}

theorem DerRec.su_rat (h : DerRec c ε μ) (m : ℕ) :
    (SymUnimodal (c m) (m + ε) ∧ Rat (c m) (m + ε))
    ∧ (SymUnimodal (c (m + 1)) (m + 1 + ε) ∧ Rat (c (m + 1)) (m + 1 + ε)) := by
  induction m with
  | zero =>
    refine ⟨⟨h.su0.of_eq (by omega), h.rat0.of_eq (by omega)⟩, ?_, ?_⟩
    · rw [show c (0 + 1) = Phi ε (c 0) from h.base]
      exact h.su0.phi.of_eq (by omega)
    · rw [show c (0 + 1) = Phi ε (c 0) from h.base]
      exact (Rat.phi h.su0 h.rat0).of_eq (by omega)
  | succ m ih =>
    obtain ⟨⟨sa, ra⟩, sb, rb⟩ := ih
    refine ⟨⟨sb, rb⟩, ?_, ?_⟩
    · rw [show c (m + 1 + 1) = _ from h.step m]
      exact (sb.phi.add ((sa.X_mul.smul _ (h.mu_nonneg m)).of_eq (by omega))).of_eq (by omega)
    · rw [show c (m + 1 + 1) = _ from h.step m]
      exact ((Rat.phi sb rb).add
        (((Rat.X_mul sa.coeff_nonneg ra).smul _ (h.mu_nonneg m)).of_eq (by omega))).of_eq
        (by omega)

theorem DerRec.su (h : DerRec c ε μ) (m : ℕ) : SymUnimodal (c m) (m + ε) := (h.su_rat m).1.1

theorem DerRec.rat (h : DerRec c ε μ) (m : ℕ) : Rat (c m) (m + ε) := (h.su_rat m).1.2

/-- The forward and the reverse comparison for a family with the derangement recurrence. -/
theorem DerRec.fwd_rev (h : DerRec c ε μ) (m : ℕ) :
    Narrower (c (m + 1)) ((1 + X) * c m) (m + 1 + ε)
    ∧ Narrower (X * c m) ((1 + X) * c (m + 1)) (m + 2 + ε) := by
  induction m with
  | zero =>
    constructor
    · rw [show c (0 + 1) = Phi ε (c 0) from h.base]
      exact (Phi_fwd h.su0).of_eq rfl rfl (by omega)
    · rw [show c (0 + 1) = Phi ε (c 0) from h.base]
      exact (Phi_rev h.su0 h.rat0).of_eq rfl rfl (by omega)
  | succ m ih =>
    obtain ⟨f1, f2⟩ := ih
    have s1 : SymUnimodal (c (m + 1)) (m + 1 + ε) := h.su (m + 1)
    have r1 : Rat (c (m + 1)) (m + 1 + ε) := h.rat (m + 1)
    have s0 : SymUnimodal (c m) (m + ε) := h.su m
    constructor
    · rw [show c (m + 1 + 1) = _ from h.step m]
      exact (Narrower.add (Phi_fwd s1)
        (Narrower.smul_left _ (h.mu_nonneg m) (f2.of_eq rfl rfl (by omega)))).of_eq rfl rfl
        (by omega)
    · rw [show c (m + 1 + 1) = _ from h.step m, mul_add, mul_smul_comm]
      refine (Narrower.add_right (Phi_rev s1 r1)
        (Narrower.smul_right _ (h.mu_nonneg m) ?_)).of_eq rfl rfl (by omega)
      have hh := Narrower.mul_left s1.vanish
        (fun j hj => s0.sym.one_add_X_mul.vanish j (by omega)) symUnimodal_X f1
      exact hh.of_eq rfl (by ring) (by omega)

theorem DerRec.mass_step (h : DerRec c ε μ) (m : ℕ) :
    mass (c (m + 2)) (m + 2 + ε)
      = ((m : ℝ) + 1 + ε) * mass (c (m + 1)) (m + 1 + ε) + μ m * mass (c m) (m + ε) := by
  have e1 : mass (Phi (m + 1 + ε) (c (m + 1))) (m + 2 + ε)
      = ((m + 1 + ε : ℕ) : ℝ) * mass (c (m + 1)) (m + 1 + ε) := by
    rw [show m + 2 + ε = m + 1 + ε + 1 by omega]
    exact Phi_mass (h.su (m + 1)).vanish
  have e2 : mass (X * c m) (m + 2 + ε) = mass (c m) (m + ε) := by
    rw [show m + 2 + ε = m + ε + 2 by omega]
    exact mass_X_mul (c m) (m + ε) ((h.su m).vanish (m + ε + 1) (by omega))
  rw [h.step m, mass_add, mass_smul, e1, e2]
  push_cast
  ring

/-- Once one member has positive mass, all later ones have. -/
theorem DerRec.mass_pos_from (h : DerRec c ε μ) (a : ℕ)
    (ha : 0 < mass (c (a + 1)) (a + 1 + ε)) : ∀ s, a + 1 ≤ s → 0 < mass (c s) (s + ε) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ha
  | succ s hs ih =>
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    have e := h.mass_step m
    have h0 : 0 ≤ mass (c m) (m + ε) := (h.su m).adm.mass_nonneg
    have hc : (0 : ℝ) < (m : ℝ) + 1 + ε := by positivity
    have t1 := mul_pos hc ih
    have t2 := mul_nonneg (h.mu_nonneg m) h0
    show 0 < mass (c (m + 2)) (m + 2 + ε)
    rw [e]
    linarith

/-! ### Chains of the terms of a binomial transform -/

/-- The terms `(1 + X)^{N-s} c_s` of the binomial transforms become more concentrated with
`s`. -/
def PChain (c : ℕ → ℝ[X]) (ε : ℕ) : Prop :=
  ∀ N i j, i ≤ j → j ≤ N →
    Narrower ((1 + X) ^ (N - j) * c j) ((1 + X) ^ (N - i) * c i) (N + ε)

/-- `(1 + X)^{N-l} c_l`, a term of the binomial transform of index `N`. -/
noncomputable def atomO (c : ℕ → ℝ[X]) (N l : ℕ) : ℝ[X] := (1 + X) ^ (N - l) * c l

/-- `X (1 + X)^{n-j} c_j`, a term of `X` times the binomial transform of index `n`. -/
noncomputable def atomI (c : ℕ → ℝ[X]) (n j : ℕ) : ℝ[X] := X * ((1 + X) ^ (n - j) * c j)

theorem atomO_adm (hsu : ∀ m, SymUnimodal (c m) (m + ε)) (N l : ℕ) (hl : l ≤ N) :
    Adm (atomO c N l) (N + ε) := by
  unfold atomO
  exact ((symUnimodal_pow (N - l)).adm.mul (hsu l).adm).of_eq (by omega)

theorem atomI_adm (hsu : ∀ m, SymUnimodal (c m) (m + ε)) (n j : ℕ) (hj : j ≤ n) :
    Adm (atomI c n j) (n + 2 + ε) := by
  unfold atomI
  exact (symUnimodal_X.adm.mul
    ((symUnimodal_pow (n - j)).adm.mul (hsu j).adm)).of_eq (by omega)

theorem mass_atomO (hsu : ∀ m, SymUnimodal (c m) (m + ε)) (N l : ℕ) (hl : l ≤ N) :
    mass (atomO c N l) (N + ε) = 2 ^ (N - l) * mass (c l) (l + ε) := by
  have h := mass_pow_mul (N - l) (hsu l).vanish
  rw [show N - l + (l + ε) = N + ε by omega] at h
  exact h

theorem mass_atomI (hsu : ∀ m, SymUnimodal (c m) (m + ε)) (n j : ℕ) (hj : j ≤ n) :
    mass (atomI c n j) (n + 2 + ε) = 2 ^ (n - j) * mass (c j) (j + ε) := by
  have hv : ((1 + X) ^ (n - j) * c j).coeff (n + ε + 1) = 0 :=
    vanish_mul (symUnimodal_pow (n - j)).vanish (hsu j).vanish (n + ε + 1) (by omega)
  have h := mass_pow_mul (n - j) (hsu j).vanish
  rw [show n - j + (j + ε) = n + ε by omega] at h
  have h2 := mass_X_mul ((1 + X) ^ (n - j) * c j) (n + ε) hv
  unfold atomI
  rw [show n + 2 + ε = n + ε + 2 by omega, h2, h]

theorem mass_atomO_atomI (hsu : ∀ m, SymUnimodal (c m) (m + ε)) (n j : ℕ) (hj : j ≤ n) :
    mass (atomO c (n + 2) j) (n + 2 + ε) = 4 * mass (atomI c n j) (n + 2 + ε) := by
  rw [mass_atomO hsu (n + 2) j (by omega), mass_atomI hsu n j hj,
    show n + 2 - j = (n - j) + 2 by omega, pow_add]
  ring

/-- `X (1 + X)^{n-j} c_j` is at least as concentrated as `(1 + X)^{n+2-j} c_j`: `X` against
`(1 + X)^2`. -/
theorem atomI_narrower (hsu : ∀ m, SymUnimodal (c m) (m + ε)) (n j : ℕ) (hj : j ≤ n) :
    Narrower (atomI c n j) (atomO c (n + 2) j) (n + 2 + ε) := by
  have a1 : Adm (X * (1 + X) ^ (n - j)) (2 + (n - j)) :=
    symUnimodal_X.adm.mul (symUnimodal_pow (n - j)).adm
  have a2 : Adm ((1 + X) ^ 2 * (1 + X) ^ (n - j)) (2 + (n - j)) :=
    (symUnimodal_pow 2).adm.mul (symUnimodal_pow (n - j)).adm
  have h1 : Narrower (X * (1 + X) ^ (n - j)) ((1 + X) ^ 2 * (1 + X) ^ (n - j)) (2 + (n - j)) :=
    Narrower.mul_right symUnimodal_X.vanish (symUnimodal_pow 2).vanish
      (symUnimodal_pow (n - j)) X_narrower_sq
  have h2 := Narrower.mul_right a1.vanish a2.vanish (hsu j) h1
  refine h2.of_eq ?_ ?_ (by omega)
  · unfold atomI; ring
  · unfold atomO
    rw [show n + 2 - j = 2 + (n - j) by omega, pow_add]

theorem tail_atomI_le (hsu : ∀ m, SymUnimodal (c m) (m + ε)) (n j k : ℕ) (hj : j ≤ n) :
    4 * tail (atomI c n j) (n + 2 + ε) k ≤ tail (atomO c (n + 2) j) (n + 2 + ε) k :=
  tail_le_of_narrower (atomI_adm hsu n j hj).nonneg (atomO_adm hsu (n + 2) j (by omega)).nonneg
    (mass_atomO_atomI hsu n j hj) (atomI_narrower hsu n j hj) k

/-- A family with the derangement recurrence and positive masses has the chain property. -/
theorem DerRec.pchain_of_pos (h : DerRec c ε μ) (hpos : ∀ s, 0 < mass (c s) (s + ε)) :
    PChain c ε :=
  fun N i j hij hj => pchain c ε N 0 (fun s _ => h.su s) (fun s _ => hpos s)
    (fun s _ => (h.fwd_rev s).1) i j (Nat.zero_le i) hij hj

theorem DerRec.one_eq_zero (h : DerRec c 0 μ) (h0 : c 0 = 1) : c 1 = 0 := by
  rw [h.base, h0, Phi_one_poly]; simp

theorem DerRec.two_eq (h : DerRec c 0 μ) (h0 : c 0 = 1) : c 2 = μ 0 • X := by
  have h2 := h.step 0
  rw [show c (0 + 1) = 0 from h.one_eq_zero h0, Phi_zero_poly, h0, mul_one, zero_add,
    zero_add] at h2
  exact h2

/-- With `ε = 0`, `c_0 = 1` and `μ_0 > 0`: the members from the second on have positive mass. -/
theorem DerRec.mass_pos_zero (h : DerRec c 0 μ) (h0 : c 0 = 1) (hμ : 0 < μ 0) :
    ∀ s, 2 ≤ s → 0 < mass (c s) (s + 0) := by
  have hm2 : 0 < mass (c (1 + 1)) (1 + 1 + 0) := by
    show 0 < mass (c 2) 2
    rw [h.two_eq h0, mass_smul, mass_X]; linarith
  exact h.mass_pos_from 1 hm2

/-- With `ε = 0` and `c_0 = 1` (so that `c_1 = 0`): the chain property. -/
theorem DerRec.pchain_zero (h : DerRec c 0 μ) (h0 : c 0 = 1) (hμ : 0 < μ 0) : PChain c 0 := by
  have hz : c 1 = 0 := h.one_eq_zero h0
  have h2 : c 2 = μ 0 • X := h.two_eq h0
  have hsu : ∀ s, SymUnimodal (c s) (s + 0) := fun s => h.su s
  have hpos : ∀ s, 2 ≤ s → 0 < mass (c s) (s + 0) := h.mass_pos_zero h0 hμ
  intro N i j hij hj
  have hreg : ∀ a b, 2 ≤ a → a ≤ b → b ≤ N →
      Narrower ((1 + X) ^ (N - b) * c b) ((1 + X) ^ (N - a) * c a) (N + 0) := by
    intro a b ha hab hb
    exact pchain c 0 N 2 (fun s _ => hsu s) hpos (fun s _ => (h.fwd_rev s).1) a b ha hab hb
  rcases Nat.lt_or_ge i 2 with hi | hi
  · rcases Nat.eq_or_lt_of_le hij with heq | hlt
    · rw [heq]; exact Narrower.refl _ _
    · interval_cases i
      · rcases Nat.lt_or_ge j 2 with hj2 | hj2
        · have hj1 : j = 1 := by omega
          rw [hj1, hz, mul_zero]; exact Narrower.zero_left _ _
        · have h02 : Narrower ((1 + X) ^ (N - 2) * c 2) ((1 + X) ^ (N - 0) * c 0) (N + 0) := by
            have hh := Narrower.mul_left symUnimodal_X.vanish (symUnimodal_pow 2).vanish
              (symUnimodal_pow (N - 2)) X_narrower_sq
            refine (Narrower.smul_left (μ 0) hμ.le hh).of_eq ?_ ?_ (by omega)
            · rw [h2, mul_smul_comm]
            · rw [h0, mul_one, ← pow_add]
              congr 1
              omega
          have hpos2 : 0 < mass ((1 + X) ^ (N - 2) * c 2) (N + 0) := by
            have hh := mass_atomO hsu N 2 (by omega)
            unfold atomO at hh
            rw [hh]
            exact mul_pos (by positivity) (hpos 2 (le_refl 2))
          exact Narrower.trans hpos2 (atomO_adm hsu N j hj).mass_nonneg
            (atomO_adm hsu N 0 (by omega)).mass_nonneg (hreg 2 j (le_refl 2) hj2 hj) h02
      · rw [hz, mul_zero]; exact Narrower.zero_right _ _
  · exact hreg i j hi hij hj

theorem PChain.shift (h : PChain c ε) : PChain (fun m => c (m + 1)) (ε + 1) := by
  intro N i j hij hj
  have hh := h (N + 1) (i + 1) (j + 1) (by omega) (by omega)
  rw [Nat.add_sub_add_right, Nat.add_sub_add_right] at hh
  exact hh.of_eq rfl rfl (by omega)

/-- The `k`-fold shift of a family. -/
noncomputable def shiftN : ℕ → (ℕ → ℝ[X]) → ℕ → ℝ[X]
  | 0, c => c
  | (k + 1), c => fun m => shiftN k c (m + 1)

theorem shiftN_apply (c : ℕ → ℝ[X]) (k : ℕ) : ∀ m, shiftN k c m = c (m + k) := by
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    show shiftN k c (m + 1) = c (m + (k + 1))
    rw [ih]
    congr 1
    omega

theorem PChain.shiftN (h : PChain c ε) (k : ℕ) : PChain (shiftN k c) (ε + k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.shift

/-! ### Masses of binomial transforms -/

theorem mass_Bt_nonneg (hsu : ∀ m, SymUnimodal (c m) (m + ε)) (n : ℕ) :
    0 ≤ mass (Bt c n) (n + ε) := by
  rw [mass_Bt c ε (fun k => (hsu k).vanish) n]
  exact sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (hsu k).adm.mass_nonneg)

theorem mass_Bt_pos (hsu : ∀ m, SymUnimodal (c m) (m + ε)) (n j : ℕ) (hj : j ≤ n)
    (hpos : 0 < mass (c j) (j + ε)) : 0 < mass (Bt c n) (n + ε) := by
  rw [mass_Bt c ε (fun k => (hsu k).vanish) n]
  refine sum_pos' (fun k _ => ?_) ⟨j, mem_range.mpr (by omega), ?_⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (hsu k).adm.mass_nonneg)
  · have hc : (0 : ℝ) < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
    exact mul_pos hc (mul_pos (by positivity) hpos)

theorem Bt_zero (c : ℕ → ℝ[X]) : Bt c 0 = c 0 := by
  unfold Bt
  simp

/-! ### First comparison: `Bt c (n + 1)` against `(1 + X) Bt c n` -/

/-- `Bt c (n + 1)` is at least as concentrated as `(1 + X) Bt c n`. -/
theorem Bt_fwd (c : ℕ → ℝ[X]) (ε : ℕ) (hch : PChain c ε) (n : ℕ) :
    Narrower (Bt c (n + 1)) ((1 + X) * Bt c n) (n + 1 + ε) := by
  rw [one_add_X_mul_Bt]
  exact uniform_tail_poly (n + 2) n (n + 1 + ε) (fun k => (1 + X) ^ (n + 1 - k) * c k)
    (fun i j hij hj => hch (n + 1) i j hij (by omega))

/-! ### Second comparison: the shifted family -/

theorem choose_shift_succ (n k : ℕ) :
    ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) = ((n : ℝ) + 1) * (n.choose k : ℝ) := by
  have h : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq n k
  have h' : ((n : ℝ) + 1) * (n.choose k : ℝ)
      = ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast h
  linarith

/-- The weights `C(n, l - 1)` are `C(n + 1, l) l / (n + 1)`. -/
theorem shift_sum_identity (n : ℕ) (u : ℕ → ℝ) :
    ∑ l ∈ range (n + 2), ((n + 1).choose l : ℝ) * (l : ℝ) * u l
      = ((n : ℝ) + 1) * ∑ j ∈ range (n + 1), (n.choose j : ℝ) * u (j + 1) := by
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  refine sum_congr rfl fun j _ => ?_
  have h := choose_shift_succ n j
  push_cast
  linear_combination u (j + 1) * h

/-- The tilt for the shifted family, in terms of masses `m` and tails `t` of the terms. -/
theorem shift_tilt (n : ℕ) (m t : ℕ → ℝ)
    (hchain : ∀ i j, i ≤ j → j ≤ n + 1 → t j * m i ≤ t i * m j)
    (hm0 : ∀ l, l ≤ n + 1 → 0 ≤ m l) :
    (∑ j ∈ range (n + 1), (n.choose j : ℝ) * t (j + 1))
      * (∑ l ∈ range (n + 2), ((n + 1).choose l : ℝ) * m l)
    ≤ (∑ l ∈ range (n + 2), ((n + 1).choose l : ℝ) * t l)
      * (∑ j ∈ range (n + 1), (n.choose j : ℝ) * m (j + 1)) := by
  have hMG : 0 ≤ ∑ l ∈ range (n + 2), ((n + 1).choose l : ℝ) * m l :=
    sum_nonneg fun l hl =>
      mul_nonneg (Nat.cast_nonneg _) (hm0 l (by have := mem_range.mp hl; omega))
  have hw : ∀ i ∈ range (n + 2), ∀ j ∈ range (n + 2), i ≤ j →
      ((n + 1).choose i : ℝ) * (i : ℝ) * ((n + 1).choose j : ℝ)
        ≤ ((n + 1).choose j : ℝ) * (j : ℝ) * ((n + 1).choose i : ℝ) := by
    intro i _ j _ hij
    have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hc : (0 : ℝ) ≤ ((n + 1).choose i : ℝ) * ((n + 1).choose j : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h hc]
  have hτ : ∀ i ∈ range (n + 2), ∀ j ∈ range (n + 2), i ≤ j → t j * m i ≤ t i * m j := by
    intro i _ j hj hij
    exact hchain i j hij (by have := mem_range.mp hj; omega)
  have htilt : (∑ l ∈ range (n + 2), ((n + 1).choose l : ℝ) * (l : ℝ) * t l)
        * (∑ l ∈ range (n + 2), ((n + 1).choose l : ℝ) * m l)
      ≤ (∑ l ∈ range (n + 2), ((n + 1).choose l : ℝ) * t l)
        * (∑ l ∈ range (n + 2), ((n + 1).choose l : ℝ) * (l : ℝ) * m l) :=
    tilt_cross (range (n + 2)) m t (fun l => ((n + 1).choose l : ℝ))
      (fun l => ((n + 1).choose l : ℝ) * (l : ℝ)) hw hτ
  have hK : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine tilt_finish ((n : ℝ) + 1) _ _ _ _ _ _ hK hMG ?_ ?_ htilt
  · exact le_of_eq (shift_sum_identity n t).symm
  · exact (shift_sum_identity n m).symm

/-- **The binomial transform of the shifted family is at least as concentrated as the
binomial transform of the family, one index higher.** -/
theorem Bt_shift_narrower (c : ℕ → ℝ[X]) (ε : ℕ) (hsu : ∀ m, SymUnimodal (c m) (m + ε))
    (hch : PChain c ε) (n : ℕ) :
    Narrower (Bt (fun k => c (k + 1)) n) (Bt c (n + 1)) (n + 1 + ε) := by
  intro k
  have hL : Bt (fun k => c (k + 1)) n
      = ∑ j ∈ range (n + 1), (n.choose j : ℝ) • atomO c (n + 1) (j + 1) := by
    unfold Bt atomO
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_add_right]
  have hG : Bt c (n + 1) = ∑ l ∈ range (n + 2), ((n + 1).choose l : ℝ) • atomO c (n + 1) l :=
    rfl
  rw [hL, hG]
  simp only [tail_sum, tail_smul, mass_sum, mass_smul]
  exact shift_tilt n (fun l => mass (atomO c (n + 1) l) (n + 1 + ε))
    (fun l => tail (atomO c (n + 1) l) (n + 1 + ε) k)
    (fun i j hij hj => hch (n + 1) i j hij hj k)
    (fun l hl => (atomO_adm hsu (n + 1) l hl).mass_nonneg)

/-! ### Third comparison: the lifted family -/

/-- The lifted family `c_{m+2} + (1 + X) c_{m+1} + X c_m`. -/
noncomputable def lift (c : ℕ → ℝ[X]) (m : ℕ) : ℝ[X] :=
  c (m + 2) + (1 + X) * c (m + 1) + X * c m

/-- The binomial transform of the lifted family is the second difference
`Bt c (n + 2) - (1 + X) Bt c (n + 1) + X Bt c n`. -/
theorem Bt_lift (c : ℕ → ℝ[X]) (n : ℕ) :
    Bt (lift c) n = Bt c (n + 2) - (1 + X) * Bt c (n + 1) + X * Bt c n := by
  have h1 : Bt c (n + 2) = (1 + X) * Bt c (n + 1) + Bt (fun k => c (k + 1)) (n + 1) :=
    Bt_succ c (n + 1)
  have h2 : Bt (fun k => c (k + 1)) (n + 1)
      = (1 + X) * Bt (fun k => c (k + 1)) n + Bt (fun k => c (k + 1 + 1)) n :=
    Bt_succ (fun k => c (k + 1)) n
  have h3 : Bt (lift c) n = Bt (fun k => c (k + 1 + 1)) n + (1 + X) * Bt (fun k => c (k + 1)) n
      + X * Bt c n := by
    have e : lift c = fun k => c (k + 1 + 1) + (1 + X) * c (k + 1) + X * c k := rfl
    rw [e, Bt_add, Bt_add, Bt_mul, Bt_mul]
  rw [h1, h2, h3]
  ring

theorem Bt_lift_eq_atoms (c : ℕ → ℝ[X]) (n : ℕ) :
    Bt (lift c) n = ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) • atomO c (n + 2) (j + 1)
      + ∑ j ∈ range (n + 1), (n.choose j : ℝ) • atomI c n j := by
  have h1 : Bt c (n + 2) = (1 + X) * Bt c (n + 1) + Bt (fun k => c (k + 1)) (n + 1) :=
    Bt_succ c (n + 1)
  have h2 : Bt (fun k => c (k + 1)) (n + 1)
      = ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) • atomO c (n + 2) (j + 1) := by
    unfold Bt atomO
    refine sum_congr rfl fun j _ => ?_
    rw [show n + 2 - (j + 1) = n + 1 - j by omega]
  have h3 : X * Bt c n = ∑ j ∈ range (n + 1), (n.choose j : ℝ) • atomI c n j := by
    unfold Bt atomI
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_smul_comm _ _ _
  rw [Bt_lift, h1, h2, h3]
  ring

/-- **The binomial transform of the lifted family is at least as concentrated as the binomial
transform of the family, two indices higher.** -/
theorem Bt_lift_narrower (c : ℕ → ℝ[X]) (ε : ℕ) (hsu : ∀ m, SymUnimodal (c m) (m + ε))
    (hch : PChain c ε) (n : ℕ) :
    Narrower (Bt (lift c) n) (Bt c (n + 2)) (n + 2 + ε) := by
  intro k
  have hG : Bt c (n + 2) = ∑ l ∈ range (n + 3), ((n + 2).choose l : ℝ) • atomO c (n + 2) l :=
    rfl
  rw [Bt_lift_eq_atoms, hG]
  simp only [tail_add, tail_sum, tail_smul, mass_add, mass_sum, mass_smul]
  exact binEul_tilt n (fun l => mass (atomO c (n + 2) l) (n + 2 + ε))
    (fun l => tail (atomO c (n + 2) l) (n + 2 + ε) k)
    (fun j => mass (atomI c n j) (n + 2 + ε)) (fun j => tail (atomI c n j) (n + 2 + ε) k)
    (fun i j hij hj => hch (n + 2) i j hij hj k)
    (fun l hl => (atomO_adm hsu (n + 2) l hl).mass_nonneg)
    (fun j hj => mass_atomO_atomI hsu n j hj)
    (fun j hj => tail_atomI_le hsu n j k hj)

theorem mass_lift (hsu : ∀ m, SymUnimodal (c m) (m + ε)) (m : ℕ) :
    mass (lift c m) (m + (ε + 2))
      = mass (c (m + 2)) (m + 2 + ε) + 2 * mass (c (m + 1)) (m + 1 + ε)
        + mass (c m) (m + ε) := by
  have e1 : mass ((1 + X) * c (m + 1)) (m + (ε + 2)) = 2 * mass (c (m + 1)) (m + 1 + ε) := by
    rw [show m + (ε + 2) = m + 1 + ε + 1 by omega]
    exact mass_one_add_X_mul (hsu (m + 1)).vanish
  have e2 : mass (X * c m) (m + (ε + 2)) = mass (c m) (m + ε) := by
    rw [show m + (ε + 2) = m + ε + 2 by omega]
    exact mass_X_mul (c m) (m + ε) ((hsu m).vanish (m + ε + 1) (by omega))
  have e3 : mass (c (m + 2)) (m + (ε + 2)) = mass (c (m + 2)) (m + 2 + ε) := by
    rw [show m + (ε + 2) = m + 2 + ε by omega]
  unfold lift
  rw [mass_add, mass_add, e1, e2, e3]

/-! ### The operator `Φ` on a binomial transform -/

theorem Phi_Bt (c : ℕ → ℝ[X]) (ε N : ℕ) :
    Phi (N + 1 + ε) (Bt c (N + 1))
      = Bt (fun k => Phi (k + ε) (c k)) (N + 1) + 2 * (((N : ℝ[X]) + 1) * (X * Bt c N)) := by
  have hterm : ∀ k ∈ range (N + 2),
      Phi (N + 1 + ε) (((N + 1).choose k : ℝ) • ((1 + X) ^ (N + 1 - k) * c k))
        = ((N + 1).choose k : ℝ) • ((1 + X) ^ (N + 1 - k) * Phi (k + ε) (c k))
          + ((N + 1).choose k : ℝ[X])
            * (Phi (N + 1 - k) ((1 + X) ^ (N + 1 - k)) * c k) := by
    intro k hk
    have hk' : k ≤ N + 1 := by have := mem_range.mp hk; omega
    have hsplit : Phi (N + 1 + ε) ((1 + X) ^ (N + 1 - k) * c k)
        = Phi (N + 1 - k) ((1 + X) ^ (N + 1 - k)) * c k
          + (1 + X) ^ (N + 1 - k) * Phi (k + ε) (c k) := by
      have h := Phi_mul (N + 1 - k) (k + ε) (((1 : ℝ[X]) + X) ^ (N + 1 - k)) (c k)
      rw [show N + 1 - k + (k + ε) = N + 1 + ε by omega] at h
      exact h
    rw [smul_eq_C_mul, map_natCast, Phi_natCast_mul, hsplit, smul_eq_C_mul, map_natCast]
    ring
  have hsecond : ∑ k ∈ range (N + 2),
        ((N + 1).choose k : ℝ[X]) * (Phi (N + 1 - k) ((1 + X) ^ (N + 1 - k)) * c k)
      = 2 * (((N : ℝ[X]) + 1) * (X * Bt c N)) := by
    rw [sum_range_succ _ (N + 1), Nat.sub_self, pow_zero, Phi_one_poly, Nat.cast_zero, zero_mul,
      zero_mul, mul_zero, add_zero]
    unfold Bt
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ N := by have := mem_range.mp hk; omega
    have hnat : N.choose k * (N + 1) = (N + 1).choose k * (N + 1 - k) :=
      Nat.choose_mul_succ_eq N k
    have hcast : (N.choose k : ℝ[X]) * ((N : ℝ[X]) + 1)
        = ((N + 1).choose k : ℝ[X]) * (((N - k : ℕ) : ℝ[X]) + 1) := by
      have e : N + 1 - k = (N - k) + 1 := by omega
      rw [e] at hnat
      exact_mod_cast hnat
    rw [show N + 1 - k = (N - k) + 1 by omega, Phi_pow_succ, smul_eq_C_mul, map_natCast]
    linear_combination (-(2 * X * ((1 : ℝ[X]) + X) ^ (N - k) * c k)) * hcast
  show Phi (N + 1 + ε)
      (∑ k ∈ range (N + 2), ((N + 1).choose k : ℝ) • ((1 + X) ^ (N + 1 - k) * c k))
    = ∑ k ∈ range (N + 2),
        ((N + 1).choose k : ℝ) • ((1 + X) ^ (N + 1 - k) * Phi (k + ε) (c k))
      + 2 * (((N : ℝ[X]) + 1) * (X * Bt c N))
  rw [Phi_sum, sum_congr rfl hterm, sum_add_distrib, hsecond]

end ChowTail

#print axioms ChowTail.SymUnimodal.one_add_X_mul
#print axioms ChowTail.Rat.one_add_X_mul
#print axioms ChowTail.mixture_narrower
#print axioms ChowTail.DerRec.fwd_rev
#print axioms ChowTail.DerRec.pchain_zero
#print axioms ChowTail.Bt_fwd
#print axioms ChowTail.Bt_shift_narrower
#print axioms ChowTail.Bt_lift_narrower
#print axioms ChowTail.Phi_Bt
