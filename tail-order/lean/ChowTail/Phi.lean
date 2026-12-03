import Mathlib
import ChowTail.Family

/-!
# Layer 4: the two comparisons from a coefficient recurrence, without roots

The operator `Φ_D`, `(Φ_D p)_i = i p_i + (D + 1 - i) p_{i-1}`, is the one in the recurrences of
the Eulerian polynomials (`t A_{n+1} = Φ_{n+1} (t A_n)`) and of the derangement polynomials
(`d_{n+1} = Φ_n d_n + n t d_{n-1}`).  For `p` symmetric unimodal of ambient degree `D`:

* `SymUnimodal.phi`: `Φ_D p` is symmetric unimodal of ambient degree `D + 1`;
* `Phi_mass`: its mass is `D` times that of `p`;
* `Phi_fwd`: `Φ_D p` is at least as concentrated as `(1 + X) p`   (forward comparison);
* `Phi_rev`: `X p` is at least as concentrated as `(1 + X) Φ_D p` (reverse comparison),
  provided `p` satisfies the ratio inequality `Rat`: `(j + 1) p_{j+1} ≤ (D - j) p_j` for
  `2 j + 1 ≥ D`;
* `Rat.phi`, `Rat.X_mul`, `Rat.add`, `Rat.smul`: the ratio inequality is inherited.

Both comparisons are telescoping sums of upper tails (`narrower_of_telescope`); no statement
about roots is used.
-/

open Finset Polynomial

namespace ChowTail

/-! ### Symmetric coefficients and upper tails -/

/-- Vanishing beyond `D` and symmetric coefficients. -/
structure Sym (p : ℝ[X]) (D : ℕ) : Prop where
  vanish : ∀ j, D < j → p.coeff j = 0
  symm : ∀ j, j ≤ D → p.coeff (D - j) = p.coeff j

theorem SymUnimodal.sym {u : ℝ[X]} {E : ℕ} (h : SymUnimodal u E) : Sym u E :=
  ⟨h.vanish, h.symm⟩

/-- For symmetric coefficients the two-sided tail is twice the upper tail. -/
theorem tail_of_symm {p : ℝ[X]} {D : ℕ} (hs : ∀ j, j ≤ D → p.coeff (D - j) = p.coeff j)
    (k : ℕ) (hk : 1 ≤ k) :
    tail p D k = 2 * ∑ i ∈ Ico ((D + k + 1) / 2) (D + 1), p.coeff i := by
  have up : ∑ i ∈ range (D + 1), (if (k : ℤ) ≤ pos D i then p.coeff i else 0)
      = ∑ i ∈ Ico ((D + k + 1) / 2) (D + 1), p.coeff i := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter, mem_range, mem_Ico, pos]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> omega
    · rintro ⟨h1, h2⟩; constructor <;> omega
  have low : ∑ i ∈ range (D + 1), (if (k : ℤ) ≤ -pos D i then p.coeff i else 0)
      = ∑ i ∈ range (D + 1), (if (k : ℤ) ≤ pos D i then p.coeff i else 0) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ D := by have := mem_range.mp hi; omega
    have e1 : D + 1 - 1 - i = D - i := by omega
    have e2 : -pos D (D - i) = pos D i := by unfold pos; omega
    rw [e1, e2, hs i hi']
  have hk' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  calc tail p D k
      = ∑ i ∈ range (D + 1), ((if (k : ℤ) ≤ pos D i then p.coeff i else 0)
          + (if (k : ℤ) ≤ -pos D i then p.coeff i else 0)) := by
        unfold tail
        refine sum_congr rfl fun i _ => ?_
        by_cases h1 : (k : ℤ) ≤ pos D i
        · have h2 : ¬ ((k : ℤ) ≤ -pos D i) := by omega
          have h3 : (k : ℤ) ≤ |pos D i| := le_trans h1 (le_abs_self _)
          simp [h1, h2, h3]
        · by_cases h2 : (k : ℤ) ≤ -pos D i
          · have h3 : (k : ℤ) ≤ |pos D i| := le_trans h2 (neg_le_abs _)
            simp [h1, h2, h3]
          · have h3 : ¬ ((k : ℤ) ≤ |pos D i|) := by
              intro h; rcases le_abs.mp h with h | h
              · exact h1 h
              · exact h2 h
            simp [h1, h2, h3]
    _ = 2 * ∑ i ∈ Ico ((D + k + 1) / 2) (D + 1), p.coeff i := by
        rw [sum_add_distrib, low, up]; ring

theorem sum_Ico_telescope (f : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    ∑ j ∈ Ico a b, (f (j + 1) - f j) = f b - f a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [sum_Ico_succ_top hb, ih]; ring

/-- **Telescoping criterion.**  `a`, `b` symmetric of ambient degree `N`.  If
`mass b * a_{j+1} - mass a * b_{j+1} = f (j+1) - f j`, `f N = 0`, and `f ≥ 0` from the centre on,
then `a` is at least as concentrated as `b`. -/
theorem narrower_of_telescope {a b : ℝ[X]} {N : ℕ} (ha : Sym a N) (hb : Sym b N)
    (f : ℕ → ℝ) (hfN : f N = 0)
    (hf : ∀ j, j < N →
      mass b N * a.coeff (j + 1) - mass a N * b.coeff (j + 1) = f (j + 1) - f j)
    (hpos : ∀ j, N ≤ 2 * j + 1 → 0 ≤ f j) :
    Narrower a b N := by
  intro k
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · rw [h0, tail_zero_cutoff, tail_zero_cutoff, mul_comm]
  · rw [tail_of_symm ha.symm k hk, tail_of_symm hb.symm k hk]
    obtain ⟨K, hK⟩ : ∃ K, (N + k + 1) / 2 = K + 1 := ⟨(N + k + 1) / 2 - 1, by omega⟩
    rw [hK]
    have shift : ∀ x : ℝ[X],
        ∑ i ∈ Ico (K + 1) (N + 1), x.coeff i = ∑ j ∈ Ico K N, x.coeff (j + 1) := by
      intro x; exact (sum_Ico_add' (fun i => x.coeff i) K N 1).symm
    rw [shift a, shift b]
    by_cases hKN : K ≤ N
    · have tel : mass b N * ∑ j ∈ Ico K N, a.coeff (j + 1)
          - mass a N * ∑ j ∈ Ico K N, b.coeff (j + 1) = f N - f K := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_Ico_telescope f K N hKN]
        exact sum_congr rfl fun j hj => hf j (mem_Ico.mp hj).2
      have hfK := hpos K (by omega)
      rw [hfN] at tel
      nlinarith
    · rw [Ico_eq_empty_of_le (by omega)]; simp

theorem one_add_X_mul_coeff_succ (q : ℝ[X]) (i : ℕ) :
    ((1 + X) * q).coeff (i + 1) = q.coeff (i + 1) + q.coeff i := by
  rw [add_mul, one_mul, coeff_add, coeff_X_mul]

theorem one_add_X_mul_coeff_zero (q : ℝ[X]) : ((1 + X) * q).coeff 0 = q.coeff 0 := by
  rw [add_mul, one_mul, coeff_add, coeff_X_mul_zero, add_zero]

theorem Sym.one_add_X_mul {p : ℝ[X]} {D : ℕ} (h : Sym p D) : Sym ((1 + X) * p) (D + 1) where
  vanish := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [one_add_X_mul_coeff_succ, h.vanish (i + 1) (by omega), h.vanish i (by omega)]; ring
  symm := by
    intro j hj
    have hs0 := h.symm 0 (by omega)
    rw [Nat.sub_zero] at hs0
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, Nat.sub_zero, one_add_X_mul_coeff_succ, one_add_X_mul_coeff_zero,
        h.vanish (D + 1) (by omega), hs0]; ring
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rcases Nat.eq_or_lt_of_le (by omega : i ≤ D) with hiD | hiD
      · rw [show D + 1 - (i + 1) = 0 by omega, one_add_X_mul_coeff_zero,
          one_add_X_mul_coeff_succ, h.vanish (i + 1) (by omega), hiD, hs0]; ring
      · obtain ⟨m, hm⟩ : ∃ m, D + 1 - (i + 1) = m + 1 := ⟨D - i - 1, by omega⟩
        rw [hm, one_add_X_mul_coeff_succ, one_add_X_mul_coeff_succ]
        have e1 : p.coeff (m + 1) = p.coeff i := by
          have := h.symm i (by omega); rwa [show D - i = m + 1 by omega] at this
        have e2 : p.coeff m = p.coeff (i + 1) := by
          have := h.symm (i + 1) (by omega); rwa [show D - (i + 1) = m by omega] at this
        rw [e1, e2]; ring

theorem Sym.X_mul {p : ℝ[X]} {D : ℕ} (h : Sym p D) : Sym (X * p) (D + 2) where
  vanish := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [coeff_X_mul, h.vanish i (by omega)]
  symm := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, Nat.sub_zero, coeff_X_mul p (D + 1), coeff_X_mul_zero, h.vanish (D + 1) (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rcases Nat.eq_or_lt_of_le (by omega : i ≤ D + 1) with hiD | hiD
      · rw [show D + 2 - (i + 1) = 0 by omega, coeff_X_mul_zero, coeff_X_mul,
          h.vanish i (by omega)]
      · obtain ⟨m, hm⟩ : ∃ m, D + 2 - (i + 1) = m + 1 := ⟨D - i, by omega⟩
        rw [hm, coeff_X_mul, coeff_X_mul]
        have := h.symm i (by omega)
        rwa [show D - i = m by omega] at this

/-! ### Closure of symmetric unimodality -/

theorem SymUnimodal.add {p q : ℝ[X]} {D : ℕ} (hp : SymUnimodal p D) (hq : SymUnimodal q D) :
    SymUnimodal (p + q) D where
  vanish := fun j hj => by rw [coeff_add, hp.vanish j hj, hq.vanish j hj]; ring
  symm := fun j hj => by rw [coeff_add, coeff_add, hp.symm j hj, hq.symm j hj]
  mono := fun j hj => by
    rw [coeff_add, coeff_add]; exact add_le_add (hp.mono j hj) (hq.mono j hj)
  nonneg := by rw [coeff_add]; exact add_nonneg hp.nonneg hq.nonneg

theorem SymUnimodal.smul {p : ℝ[X]} {D : ℕ} (t : ℝ) (ht : 0 ≤ t) (hp : SymUnimodal p D) :
    SymUnimodal (t • p) D where
  vanish := fun j hj => by rw [coeff_smul, hp.vanish j hj, smul_zero]
  symm := fun j hj => by rw [coeff_smul, coeff_smul, hp.symm j hj]
  mono := fun j hj => by
    rw [coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hp.mono j hj) ht
  nonneg := by rw [coeff_smul, smul_eq_mul]; exact mul_nonneg ht hp.nonneg

theorem symUnimodal_zero (D : ℕ) : SymUnimodal (0 : ℝ[X]) D where
  vanish := fun j _ => coeff_zero j
  symm := fun j _ => by simp
  mono := fun j _ => by simp
  nonneg := by simp

theorem SymUnimodal.X_mul {p : ℝ[X]} {D : ℕ} (h : SymUnimodal p D) :
    SymUnimodal (X * p) (D + 2) where
  vanish := h.sym.X_mul.vanish
  symm := h.sym.X_mul.symm
  nonneg := by rw [coeff_X_mul_zero]
  mono := by
    intro j hj
    cases j with
    | zero => rw [coeff_X_mul_zero, coeff_X_mul]; exact h.coeff_nonneg 0
    | succ i => rw [coeff_X_mul, coeff_X_mul]; exact h.mono i (by omega)

/-! ### The recurrence operator -/

/-- `(Φ_D p)_i = i p_i + (D + 1 - i) p_{i-1}`, that is `Φ_D p = D X p + X (1 - X) p'`. -/
noncomputable def Phi (D : ℕ) (p : ℝ[X]) : ℝ[X] :=
  C (D : ℝ) * (X * p) + X * derivative p - X * (X * derivative p)

theorem Phi_coeff_zero (D : ℕ) (p : ℝ[X]) : (Phi D p).coeff 0 = 0 := by
  simp [Phi]

theorem Phi_coeff_succ (D : ℕ) (p : ℝ[X]) (j : ℕ) :
    (Phi D p).coeff (j + 1) = ((j : ℝ) + 1) * p.coeff (j + 1) + ((D : ℝ) - j) * p.coeff j := by
  have h1 : (C (D : ℝ) * (X * p)).coeff (j + 1) = (D : ℝ) * p.coeff j := by
    rw [coeff_C_mul, coeff_X_mul]
  have h2 : (X * derivative p).coeff (j + 1) = p.coeff (j + 1) * ((j : ℝ) + 1) := by
    rw [coeff_X_mul, coeff_derivative]
  have h3 : (X * (X * derivative p)).coeff (j + 1) = p.coeff j * (j : ℝ) := by
    rw [coeff_X_mul]
    cases j with
    | zero => simp
    | succ i => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  unfold Phi
  rw [coeff_sub, coeff_add, h1, h2, h3]; ring

theorem Phi_vanish {p : ℝ[X]} {D : ℕ} (hp : ∀ j, D < j → p.coeff j = 0) :
    ∀ j, D + 1 < j → (Phi D p).coeff j = 0 := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Phi_coeff_succ, hp (i + 1) (by omega), hp i (by omega)]; ring

theorem mass_eq_eval {p : ℝ[X]} {D : ℕ} (hp : ∀ j, D < j → p.coeff j = 0) :
    mass p D = p.eval 1 := by
  have hdeg : p.natDegree < D + 1 := by
    have : p.natDegree ≤ D := natDegree_le_iff_coeff_eq_zero.mpr hp
    omega
  rw [eval_eq_sum_range' hdeg]
  simp [mass]

theorem Phi_mass {p : ℝ[X]} {D : ℕ} (hp : ∀ j, D < j → p.coeff j = 0) :
    mass (Phi D p) (D + 1) = (D : ℝ) * mass p D := by
  rw [mass_eq_eval (Phi_vanish hp), mass_eq_eval hp]
  simp [Phi]

theorem Sym.phi {p : ℝ[X]} {D : ℕ} (h : Sym p D) : Sym (Phi D p) (D + 1) where
  vanish := Phi_vanish h.vanish
  symm := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, Nat.sub_zero, Phi_coeff_succ, Phi_coeff_zero, h.vanish (D + 1) (by omega)]; ring
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rcases Nat.eq_or_lt_of_le (by omega : i ≤ D) with hiD | hiD
      · rw [show D + 1 - (i + 1) = 0 by omega, Phi_coeff_zero, Phi_coeff_succ,
          h.vanish (i + 1) (by omega), hiD]; ring
      · obtain ⟨m, hm⟩ : ∃ m, D + 1 - (i + 1) = m + 1 := ⟨D - i - 1, by omega⟩
        rw [hm, Phi_coeff_succ, Phi_coeff_succ]
        have e1 : p.coeff (m + 1) = p.coeff i := by
          have := h.symm i (by omega); rwa [show D - i = m + 1 by omega] at this
        have e2 : p.coeff m = p.coeff (i + 1) := by
          have := h.symm (i + 1) (by omega); rwa [show D - (i + 1) = m by omega] at this
        have e3 : (m : ℝ) = (D : ℝ) - i - 1 := by
          have : m + i + 1 = D := by omega
          rw [← this]; push_cast; ring
        rw [e1, e2, e3]; ring

theorem SymUnimodal.phi {p : ℝ[X]} {D : ℕ} (h : SymUnimodal p D) :
    SymUnimodal (Phi D p) (D + 1) where
  vanish := Phi_vanish h.vanish
  symm := h.sym.phi.symm
  nonneg := by rw [Phi_coeff_zero]
  mono := by
    intro k hk
    have hnn := h.coeff_nonneg
    cases k with
    | zero =>
      rw [Phi_coeff_zero, Phi_coeff_succ]
      refine add_nonneg (mul_nonneg (by positivity) (hnn _)) (mul_nonneg ?_ (hnn _))
      simp
    | succ i =>
      rw [Phi_coeff_succ, Phi_coeff_succ]
      have h2 : p.coeff i ≤ p.coeff (i + 1) := h.mono i (by omega)
      have h1 : p.coeff (i + 1) ≤ p.coeff (i + 1 + 1) := by
        rcases Nat.lt_or_ge (2 * i + 3) D with hlt | hge
        · exact h.mono (i + 1) (by omega)
        · have := h.symm (i + 1) (by omega)
          rw [show D - (i + 1) = i + 1 + 1 by omega] at this
          rw [this]
      have c1 : (0 : ℝ) ≤ (D : ℝ) - i := by
        have : (i : ℝ) ≤ D := by exact_mod_cast (by omega : i ≤ D)
        linarith
      have c2 : (0 : ℝ) ≤ (i : ℝ) + 2 := by positivity
      push_cast
      nlinarith [mul_nonneg c2 (sub_nonneg.mpr h1), mul_nonneg c1 (sub_nonneg.mpr h2)]

/-! ### The ratio inequality -/

/-- `(j + 1) p_{j+1} ≤ (D - j) p_j` from the centre on: the coefficients decrease at least as
fast as the binomial coefficients `C(D, j)`. -/
def Rat (p : ℝ[X]) (D : ℕ) : Prop :=
  ∀ j, D ≤ 2 * j + 1 → ((j : ℝ) + 1) * p.coeff (j + 1) ≤ ((D : ℝ) - j) * p.coeff j

theorem Rat.add {p q : ℝ[X]} {D : ℕ} (hp : Rat p D) (hq : Rat q D) : Rat (p + q) D := by
  intro j hj; rw [coeff_add, coeff_add]; nlinarith [hp j hj, hq j hj]

theorem Rat.smul {p : ℝ[X]} {D : ℕ} (t : ℝ) (ht : 0 ≤ t) (hp : Rat p D) : Rat (t • p) D := by
  intro j hj
  rw [coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hp j hj) ht]

theorem Rat.zero (D : ℕ) : Rat (0 : ℝ[X]) D := by intro j _; simp

theorem rat_X : Rat (X : ℝ[X]) 2 := by
  intro j hj
  rw [coeff_X, coeff_X, if_neg (by omega)]
  split_ifs with h
  · have hj1 : j = 1 := by omega
    subst hj1; norm_num
  · simp

theorem Rat.X_mul {p : ℝ[X]} {D : ℕ} (h0 : ∀ j, 0 ≤ p.coeff j) (hp : Rat p D) :
    Rat (X * p) (D + 2) := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [coeff_X_mul, coeff_X_mul]
  have h1 := hp i (by omega)
  have hDi : (D : ℝ) - i ≤ (i : ℝ) + 1 := by
    have : (D : ℝ) ≤ 2 * (i : ℝ) + 1 := by exact_mod_cast (by omega : D ≤ 2 * i + 1)
    linarith
  have h2 : p.coeff (i + 1) ≤ p.coeff i := by
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hpos, mul_le_mul_of_nonneg_right hDi (h0 i)]
  push_cast
  nlinarith [h1, h2]

theorem Rat.phi {p : ℝ[X]} {D : ℕ} (h : SymUnimodal p D) (hp : Rat p D) :
    Rat (Phi D p) (D + 1) := by
  intro j hj
  have hnn := h.coeff_nonneg
  cases j with
  | zero =>
    have hD : D = 0 := by omega
    rw [Phi_coeff_succ, Phi_coeff_zero, h.vanish (0 + 1) (by omega), hD]
    simp
  | succ i =>
    rw [Phi_coeff_succ, Phi_coeff_succ]
    by_cases hi : D < i + 1
    · rw [h.vanish (i + 1) hi, h.vanish (i + 1 + 1) (by omega)]
      rcases Nat.lt_or_ge D i with h1 | h1
      · rw [h.vanish i h1]; simp
      · have hiD : i = D := by omega
        rw [hiD]; simp
    · push Not at hi
      rcases Nat.lt_or_ge (2 * i + 1) D with hlt | hge
      · have hD : D = 2 * i + 2 := by omega
        have hs := h.symm i (by omega)
        rw [show D - i = i + 1 + 1 by omega] at hs
        have eD : (D : ℝ) = 2 * (i : ℝ) + 2 := by rw [hD]; push_cast; ring
        push_cast
        rw [hs, eD]
        exact le_of_eq (by ring)
      · have r1 := hp (i + 1) (by omega)
        have r0 := hp i hge
        have c1 : (0 : ℝ) ≤ (D : ℝ) - i := by
          have : (i : ℝ) ≤ D := by exact_mod_cast (by omega : i ≤ D)
          linarith
        have c2 : (0 : ℝ) ≤ (i : ℝ) + 2 := by positivity
        have c3 : (0 : ℝ) ≤ 2 * (i : ℝ) + 2 - D := by
          have : (D : ℝ) ≤ 2 * (i : ℝ) + 1 := by exact_mod_cast hge
          linarith
        push_cast at r1 ⊢
        nlinarith [mul_le_mul_of_nonneg_left r1 c2, mul_le_mul_of_nonneg_left r0 c1,
          mul_nonneg c3 (hnn (i + 1))]

/-! ### The two comparisons -/

/-- **Forward comparison from the recurrence.** -/
theorem Phi_fwd {p : ℝ[X]} {D : ℕ} (h : SymUnimodal p D) :
    Narrower (Phi D p) ((1 + X) * p) (D + 1) := by
  have hnn := h.coeff_nonneg
  have hm : 0 ≤ mass p D := mass_nonneg hnn D
  have mb : mass ((1 + X) * p) (D + 1) = 2 * mass p D := by
    have := mass_mul (1 + X) p 1 D symUnimodal_one_add_X.vanish h.vanish
    rw [mass_one_add_X, show 1 + D = D + 1 by omega] at this
    exact this
  have ma : mass (Phi D p) (D + 1) = (D : ℝ) * mass p D := Phi_mass h.vanish
  have hfN : mass p D * ((2 * ((D + 1 : ℕ) : ℝ) - D) * p.coeff (D + 1)) = 0 := by
    rw [h.vanish (D + 1) (by omega)]; ring
  have hf : ∀ j, j < D + 1 →
      mass ((1 + X) * p) (D + 1) * (Phi D p).coeff (j + 1)
        - mass (Phi D p) (D + 1) * ((1 + X) * p).coeff (j + 1)
      = mass p D * ((2 * ((j + 1 : ℕ) : ℝ) - D) * p.coeff (j + 1))
        - mass p D * ((2 * (j : ℝ) - D) * p.coeff j) := by
    intro j _
    rw [mb, ma, Phi_coeff_succ, one_add_X_mul_coeff_succ]
    push_cast; ring
  have hpos : ∀ j, D + 1 ≤ 2 * j + 1 → 0 ≤ mass p D * ((2 * (j : ℝ) - D) * p.coeff j) := by
    intro j hj
    have : (0 : ℝ) ≤ 2 * (j : ℝ) - D := by
      have : (D : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (by omega : D ≤ 2 * j)
      linarith
    exact mul_nonneg hm (mul_nonneg this (hnn j))
  exact narrower_of_telescope h.sym.phi h.sym.one_add_X_mul
    (fun j => mass p D * ((2 * (j : ℝ) - D) * p.coeff j)) hfN hf hpos

/-- **Reverse comparison from the recurrence**, given the ratio inequality. -/
theorem Phi_rev {p : ℝ[X]} {D : ℕ} (h : SymUnimodal p D) (hr : Rat p D) :
    Narrower (X * p) ((1 + X) * Phi D p) (D + 2) := by
  have hnn := h.coeff_nonneg
  have hm : 0 ≤ mass p D := mass_nonneg hnn D
  have ma : mass (X * p) (D + 2) = mass p D := mass_X_mul p D (h.vanish (D + 1) (by omega))
  have mb : mass ((1 + X) * Phi D p) (D + 2) = 2 * ((D : ℝ) * mass p D) := by
    have := mass_mul (1 + X) (Phi D p) 1 (D + 1) symUnimodal_one_add_X.vanish
      (Phi_vanish h.vanish)
    rw [mass_one_add_X, Phi_mass h.vanish, show 1 + (D + 1) = D + 2 by omega] at this
    exact this
  have hfN : mass p D * (((D : ℝ) + 1 - ((D + 2 : ℕ) : ℝ)) * (X * p).coeff (D + 2)
      - ((D + 2 : ℕ) : ℝ) * p.coeff (D + 2)) = 0 := by
    rw [coeff_X_mul p (D + 1), h.vanish (D + 1) (by omega), h.vanish (D + 2) (by omega)]; ring
  have hf : ∀ j, j < D + 2 →
      mass ((1 + X) * Phi D p) (D + 2) * (X * p).coeff (j + 1)
        - mass (X * p) (D + 2) * ((1 + X) * Phi D p).coeff (j + 1)
      = mass p D * (((D : ℝ) + 1 - ((j + 1 : ℕ) : ℝ)) * (X * p).coeff (j + 1)
          - ((j + 1 : ℕ) : ℝ) * p.coeff (j + 1))
        - mass p D * (((D : ℝ) + 1 - (j : ℝ)) * (X * p).coeff j - (j : ℝ) * p.coeff j) := by
    intro j _
    rw [mb, ma, coeff_X_mul, one_add_X_mul_coeff_succ, Phi_coeff_succ]
    cases j with
    | zero => rw [Phi_coeff_zero, coeff_X_mul_zero]; push_cast; ring
    | succ i => rw [Phi_coeff_succ, coeff_X_mul]; push_cast; ring
  have hpos : ∀ j, D + 2 ≤ 2 * j + 1 →
      0 ≤ mass p D * (((D : ℝ) + 1 - (j : ℝ)) * (X * p).coeff j - (j : ℝ) * p.coeff j) := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [coeff_X_mul]
    have := hr i (by omega)
    push_cast
    exact mul_nonneg hm (by linarith)
  exact narrower_of_telescope h.sym.X_mul h.sym.phi.one_add_X_mul
    (fun j => mass p D * (((D : ℝ) + 1 - (j : ℝ)) * (X * p).coeff j - (j : ℝ) * p.coeff j))
    hfN hf hpos

end ChowTail

#print axioms ChowTail.narrower_of_telescope
#print axioms ChowTail.SymUnimodal.phi
#print axioms ChowTail.Rat.phi
#print axioms ChowTail.Phi_fwd
#print axioms ChowTail.Phi_rev
