import Mathlib
import ChowTail.CoreOrd

/-!
# The binomial transform, the binomial Eulerian polynomials and the family `y_k`

Preparations for the augmented rank-three core.

* `Bt c n = ∑_{k ≤ n} C(n, k) (1 + X)^{n-k} c_k`, the binomial transform with respect to
  `1 + X`; `Bt_succ`: `Bt c (n+1) = (1 + X) Bt c n + Bt (c ∘ succ) n`.
* `binEul n = Bt der n`: the binomial Eulerian polynomial `1 + X ∑_{s ≥ 1} C(n, s) A_s` written
  in the basis of the derangement polynomials (the identification of the two forms is not
  used here).
* `E2 n = binEul (n+2) - (1 + X) binEul (n+1) + X binEul n`, twice the polynomial `E_{n+2}` of
  the augmented deletion formula.
* `yF k = d_{k+2} + (1 + X) d_{k+1} + X d_k`, with `E2 n = Bt yF n` (`E2_eq_Bt`).  The family
  `yF` satisfies `yF 0 = 2 X`, `yF 1 = Φ_2 (yF 0)` and
  `yF (k+2) = Φ_{k+3} (yF (k+1)) + (k + 1) X yF k` (`yF_succ`), the recurrence of the
  derangement polynomials with shifted parameters.  Hence, exactly as for `der`: symmetric
  unimodality, the ratio inequality, the forward and the reverse comparison (`yF_fwd_rev`),
  and `mass (yF (k+1)) ≥ 2 mass (yF k) > 0`.
-/

open Finset Polynomial

namespace ChowTail

/-! ### Small additions to the calculus -/

theorem vanish_mul {p u : ℝ[X]} {D E : ℕ} (hp : ∀ i, D < i → p.coeff i = 0)
    (hu : ∀ i, E < i → u.coeff i = 0) : ∀ i, D + E < i → (p * u).coeff i = 0 := by
  intro n hn
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  have hsum := mem_antidiagonal.mp hx
  by_cases h1 : D < x.1
  · rw [hp x.1 h1]; ring
  · rw [hu x.2 (by omega)]; ring

/-- From an ordering and the ratio of the masses, an inequality between the tails themselves. -/
theorem tail_le_of_narrower {a b : ℝ[X]} {D : ℕ} {θ : ℝ} (ha : ∀ i, 0 ≤ a.coeff i)
    (hb : ∀ i, 0 ≤ b.coeff i) (hm : mass b D = θ * mass a D) (h : Narrower a b D) (k : ℕ) :
    θ * tail a D k ≤ tail b D k := by
  have h1 := h k
  rw [hm] at h1
  have ta0 := tail_nonneg ha D k
  have ta1 := tail_le_mass ha D k
  have tb0 := tail_nonneg hb D k
  rcases (mass_nonneg ha D).eq_or_lt with h0 | hpos
  · have hz : tail a D k = 0 := by linarith
    rw [hz, mul_zero]; exact tb0
  · by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hpos]

/-! ### Powers of `1 + X` -/

theorem symUnimodal_pow (m : ℕ) : SymUnimodal (((1 : ℝ[X]) + X) ^ m) m where
  vanish := fun j hj => by
    rw [coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero]
  symm := fun j hj => by
    rw [coeff_one_add_X_pow, coeff_one_add_X_pow, Nat.choose_symm hj]
  mono := fun j hj => by
    rw [coeff_one_add_X_pow, coeff_one_add_X_pow]
    exact_mod_cast Nat.choose_le_succ_of_lt_half_left (by omega)
  nonneg := by rw [coeff_one_add_X_pow]; positivity

theorem mass_pow (m : ℕ) : mass (((1 : ℝ[X]) + X) ^ m) m = 2 ^ m := by
  rw [mass_eq_eval (symUnimodal_pow m).vanish]
  simp only [eval_pow, eval_add, eval_one, eval_X]
  norm_num

theorem mass_pow_mul {c : ℝ[X]} {E : ℕ} (m : ℕ) (hc : ∀ j, E < j → c.coeff j = 0) :
    mass ((1 + X) ^ m * c) (m + E) = 2 ^ m * mass c E := by
  rw [mass_mul _ _ m E (symUnimodal_pow m).vanish hc, mass_pow]

/-- `X` is at least as concentrated as `(1 + X)^2`. -/
theorem X_narrower_sq : Narrower (X : ℝ[X]) ((1 + X) ^ 2) 2 := by
  have e : ((1 : ℝ[X]) + X) ^ 2 = (X + X) + (1 + X ^ 2) := by ring
  rw [e]
  exact Narrower.add_right (Narrower.add_right (Narrower.refl X 2) (Narrower.refl X 2))
    (narrower_endpoints X_coeff_nonneg 2)

/-! ### The binomial transform -/

/-- `Bt c n = ∑_{k ≤ n} C(n, k) (1 + X)^{n-k} c_k`. -/
noncomputable def Bt (c : ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) • ((1 + X) ^ (n - k) * c k)

theorem Bt_add (a b : ℕ → ℝ[X]) (n : ℕ) : Bt (fun k => a k + b k) n = Bt a n + Bt b n := by
  unfold Bt
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_add, smul_add]

theorem Bt_mul (u : ℝ[X]) (c : ℕ → ℝ[X]) (n : ℕ) : Bt (fun k => u * c k) n = u * Bt c n := by
  unfold Bt
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm]
  congr 1
  ring

theorem one_add_X_mul_Bt (c : ℕ → ℝ[X]) (n : ℕ) :
    (1 + X) * Bt c n
      = ∑ k ∈ range (n + 2), (n.choose k : ℝ) • ((1 + X) ^ (n + 1 - k) * c k) := by
  rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_smul, add_zero]
  unfold Bt
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  rw [mul_smul_comm, show n + 1 - k = (n - k) + 1 by omega, pow_succ]
  congr 1
  ring

theorem Bt_succ (c : ℕ → ℝ[X]) (n : ℕ) :
    Bt c (n + 1) = (1 + X) * Bt c n + Bt (fun k => c (k + 1)) n := by
  rw [one_add_X_mul_Bt]
  unfold Bt
  rw [sum_range_succ' _ (n + 1), sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ', Nat.choose_zero_right, Nat.add_sub_add_right, Nat.sub_zero,
    Nat.cast_add, Nat.cast_one, add_smul, one_smul, sum_add_distrib]
  abel

theorem Bt_vanish (c : ℕ → ℝ[X]) (ε : ℕ) (hv : ∀ k j, k + ε < j → (c k).coeff j = 0) (n : ℕ) :
    ∀ j, n + ε < j → (Bt c n).coeff j = 0 := by
  intro j hj
  unfold Bt
  rw [finsetSum_coeff]
  refine sum_eq_zero fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  rw [coeff_smul, vanish_mul (symUnimodal_pow (n - k)).vanish (hv k) j (by omega), smul_zero]

theorem mass_Bt (c : ℕ → ℝ[X]) (ε : ℕ) (hv : ∀ k j, k + ε < j → (c k).coeff j = 0) (n : ℕ) :
    mass (Bt c n) (n + ε)
      = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (2 ^ (n - k) * mass (c k) (k + ε)) := by
  unfold Bt
  rw [mass_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  have h := mass_pow_mul (n - k) (hv k)
  rw [show n - k + (k + ε) = n + ε by omega] at h
  rw [mass_smul, h]

/-- Chains of the terms `(1 + X)^{N-s} c_s` of a binomial transform: from the forward
comparison of the family `c`, each term is at least as concentrated as the earlier ones. -/
theorem pchain (c : ℕ → ℝ[X]) (ε N a : ℕ)
    (hsu : ∀ s, a ≤ s → SymUnimodal (c s) (s + ε))
    (hpos : ∀ s, a ≤ s → 0 < mass (c s) (s + ε))
    (hfwd : ∀ s, a ≤ s → Narrower (c (s + 1)) ((1 + X) * c s) (s + 1 + ε)) :
    ∀ i j, a ≤ i → i ≤ j → j ≤ N →
      Narrower ((1 + X) ^ (N - j) * c j) ((1 + X) ^ (N - i) * c i) (N + ε) := by
  refine chain_of_steps (fun s => (1 + X) ^ (N - s) * c s) (N + ε) a N ?_ ?_
  · intro s hs hsN
    show 0 < mass ((1 + X) ^ (N - s) * c s) (N + ε)
    have h := mass_pow_mul (N - s) (hsu s hs).vanish
    rw [show N - s + (s + ε) = N + ε by omega] at h
    rw [h]
    exact mul_pos (by positivity) (hpos s hs)
  · intro s hs hsN
    show Narrower ((1 + X) ^ (N - (s + 1)) * c (s + 1)) ((1 + X) ^ (N - s) * c s) (N + ε)
    obtain ⟨m, hm⟩ : ∃ m, N - s = m + 1 := ⟨N - s - 1, by omega⟩
    have hm' : N - (s + 1) = m := by omega
    rw [hm, hm']
    have a1 : Adm ((1 + X) * c s) (s + 1 + ε) :=
      (symUnimodal_one_add_X.adm.mul (hsu s hs).adm).of_eq (by omega)
    have h := Narrower.mul_left (hsu (s + 1) (by omega)).vanish a1.vanish
      (symUnimodal_pow m) (hfwd s hs)
    exact h.of_eq rfl (by rw [pow_succ]; ring) (by omega)

/-! ### The binomial Eulerian polynomials -/

/-- The binomial Eulerian polynomial `∑_k C(n, k) (1 + X)^{n-k} d_k`, ambient degree `n`. -/
noncomputable def binEul (n : ℕ) : ℝ[X] := Bt der n

theorem mass_binEul_nonneg (N : ℕ) : 0 ≤ mass (binEul N) N := by
  have h := mass_Bt der 0 (fun k => (der_su k).vanish) N
  show 0 ≤ mass (Bt der N) (N + 0)
  rw [h]
  exact sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (mass_nonneg (der_coeff_nonneg k) _))

/-- `2 E_{n+2}`, where `2 E_r = G_r - (1 + X) G_{r-1} + X G_{r-2}`; ambient degree `n + 2`. -/
noncomputable def E2 (n : ℕ) : ℝ[X] :=
  binEul (n + 2) - (1 + X) * binEul (n + 1) + X * binEul n

/-! ### The family `y_k = d_{k+2} + (1 + X) d_{k+1} + X d_k` -/

/-- `y_k = d_{k+2} + (1 + X) d_{k+1} + X d_k`, ambient degree `k + 2`. -/
noncomputable def yF (k : ℕ) : ℝ[X] := der (k + 2) + (1 + X) * der (k + 1) + X * der k

theorem E2_eq_Bt (n : ℕ) : E2 n = Bt yF n := by
  have h1 : Bt der (n + 2) = (1 + X) * Bt der (n + 1) + Bt (fun k => der (k + 1)) (n + 1) :=
    Bt_succ der (n + 1)
  have h2 : Bt (fun k => der (k + 1)) (n + 1)
      = (1 + X) * Bt (fun k => der (k + 1)) n + Bt (fun k => der (k + 1 + 1)) n :=
    Bt_succ (fun k => der (k + 1)) n
  have h3 : Bt yF n = Bt (fun k => der (k + 1 + 1)) n + (1 + X) * Bt (fun k => der (k + 1)) n
      + X * Bt der n := by
    have e : yF = fun k => der (k + 1 + 1) + (1 + X) * der (k + 1) + X * der k := rfl
    rw [e, Bt_add, Bt_add, Bt_mul, Bt_mul]
  unfold E2 binEul
  rw [h1, h2, h3]
  ring

theorem Phi_one_add_X : Phi 1 ((1 : ℝ[X]) + X) = 2 * X := by
  rw [Phi_eq, derivative_add, derivative_one, derivative_X]
  push_cast
  ring

theorem yF_zero : yF 0 = X + X := by
  show der 2 + (1 + X) * der 1 + X * der 0 = X + X
  rw [der_two, der_one, der_zero]
  ring

theorem yF_one : yF 1 = Phi 2 (yF 0) := by
  rw [yF_zero, Phi_add, Phi_X]
  show der 3 + (1 + X) * der 2 + X * der 1 = X + X ^ 2 + (X + X ^ 2)
  rw [der_three, der_two, der_one]
  ring

/-- The recurrence of the family `y`: that of the derangement polynomials, with the parameters
shifted by two. -/
theorem yF_succ (k : ℕ) :
    yF (k + 2) = Phi (k + 3) (yF (k + 1)) + ((k : ℝ) + 1) • (X * yF k) := by
  have h4 : der (k + 4)
      = Phi (k + 3) (der (k + 3)) + (((k + 2 : ℕ) : ℝ) + 1) • (X * der (k + 2)) :=
    der_succ (k + 2)
  have h3 : der (k + 3)
      = Phi (k + 2) (der (k + 2)) + (((k + 1 : ℕ) : ℝ) + 1) • (X * der (k + 1)) :=
    der_succ (k + 1)
  have h2 : der (k + 2) = Phi (k + 1) (der (k + 1)) + ((k : ℝ) + 1) • (X * der k) :=
    der_succ k
  have p1 : Phi (k + 3) ((1 + X) * der (k + 2))
      = 2 * X * der (k + 2) + (1 + X) * Phi (k + 2) (der (k + 2)) := by
    have h := Phi_mul 1 (k + 2) (1 + X) (der (k + 2))
    rw [Phi_one_add_X, show 1 + (k + 2) = k + 3 by omega] at h
    exact h
  have p2 : Phi (k + 3) (X * der (k + 1))
      = (X + X ^ 2) * der (k + 1) + X * Phi (k + 1) (der (k + 1)) := by
    have h := Phi_mul 2 (k + 1) X (der (k + 1))
    rw [Phi_X, show 2 + (k + 1) = k + 3 by omega] at h
    exact h
  show der (k + 4) + (1 + X) * der (k + 3) + X * der (k + 2)
    = Phi (k + 3) (der (k + 3) + (1 + X) * der (k + 2) + X * der (k + 1))
      + ((k : ℝ) + 1) • (X * (der (k + 2) + (1 + X) * der (k + 1) + X * der k))
  rw [Phi_add, Phi_add, p1, p2, smul_natCast_add_one]
  rw [smul_natCast_add_one] at h4 h3 h2
  push_cast at h4 h3
  linear_combination h4 + (1 + X) * h3 + X * h2

theorem yF_su_rat (k : ℕ) :
    (SymUnimodal (yF k) (k + 2) ∧ Rat (yF k) (k + 2))
    ∧ (SymUnimodal (yF (k + 1)) (k + 3) ∧ Rat (yF (k + 1)) (k + 3)) := by
  have s0 : SymUnimodal (yF 0) 2 := by rw [yF_zero]; exact symUnimodal_X.add symUnimodal_X
  have r0 : Rat (yF 0) 2 := by rw [yF_zero]; exact rat_X.add rat_X
  induction k with
  | zero =>
    refine ⟨⟨s0, r0⟩, ?_, ?_⟩
    · show SymUnimodal (yF 1) (2 + 1)
      rw [yF_one]; exact s0.phi
    · show Rat (yF 1) (2 + 1)
      rw [yF_one]; exact Rat.phi s0 r0
  | succ k ih =>
    obtain ⟨⟨sa, ra⟩, sb, rb⟩ := ih
    refine ⟨⟨sb, rb⟩, ?_, ?_⟩
    · show SymUnimodal (yF (k + 2)) (k + 4)
      rw [yF_succ k]
      exact sb.phi.add (sa.X_mul.smul _ (by positivity))
    · show Rat (yF (k + 2)) (k + 4)
      rw [yF_succ k]
      exact (Rat.phi sb rb).add ((Rat.X_mul sa.coeff_nonneg ra).smul _ (by positivity))

theorem yF_su (k : ℕ) : SymUnimodal (yF k) (k + 2) := (yF_su_rat k).1.1

theorem yF_rat (k : ℕ) : Rat (yF k) (k + 2) := (yF_su_rat k).1.2

/-- The forward and the reverse comparison for the family `y`. -/
theorem yF_fwd_rev (k : ℕ) :
    Narrower (yF (k + 1)) ((1 + X) * yF k) (k + 3)
    ∧ Narrower (X * yF k) ((1 + X) * yF (k + 1)) (k + 4) := by
  induction k with
  | zero =>
    constructor
    · show Narrower (yF 1) ((1 + X) * yF 0) (2 + 1)
      rw [yF_one]; exact Phi_fwd (yF_su 0)
    · show Narrower (X * yF 0) ((1 + X) * yF 1) (2 + 2)
      rw [yF_one]; exact Phi_rev (yF_su 0) (yF_rat 0)
  | succ k ih =>
    obtain ⟨f1, f2⟩ := ih
    have s1 : SymUnimodal (yF (k + 1)) (k + 3) := yF_su (k + 1)
    have r1 : Rat (yF (k + 1)) (k + 3) := yF_rat (k + 1)
    have s0 : SymUnimodal (yF k) (k + 2) := yF_su k
    constructor
    · show Narrower (yF (k + 2)) ((1 + X) * yF (k + 1)) (k + 3 + 1)
      rw [yF_succ k]
      exact Narrower.add (Phi_fwd s1) (Narrower.smul_left _ (by positivity) f2)
    · show Narrower (X * yF (k + 1)) ((1 + X) * yF (k + 2)) (k + 3 + 2)
      rw [yF_succ k, mul_add, mul_smul_comm]
      refine Narrower.add_right (Phi_rev s1 r1) (Narrower.smul_right _ (by positivity) ?_)
      have h := Narrower.mul_left s1.vanish s0.sym.one_add_X_mul.vanish symUnimodal_X f1
      exact h.of_eq rfl (by ring) (by omega)

/-! ### Masses of the family `y` -/

theorem mass_yF_zero : mass (yF 0) 2 = 2 := by
  rw [yF_zero, mass_add, mass_X]; norm_num

theorem mass_yF_one : mass (yF 1) 3 = 4 := by
  show mass (yF 1) (2 + 1) = 4
  rw [yF_one, Phi_mass (yF_su 0).vanish, mass_yF_zero]; norm_num

theorem mass_yF_succ (k : ℕ) :
    mass (yF (k + 2)) (k + 4)
      = ((k : ℝ) + 3) * mass (yF (k + 1)) (k + 3) + ((k : ℝ) + 1) * mass (yF k) (k + 2) := by
  rw [yF_succ k, mass_add, mass_smul]
  show mass (Phi (k + 3) (yF (k + 1))) (k + 3 + 1)
      + ((k : ℝ) + 1) * mass (X * yF k) (k + 2 + 2) = _
  rw [Phi_mass (yF_su (k + 1)).vanish,
    mass_X_mul (yF k) (k + 2) ((yF_su k).vanish (k + 3) (by omega))]
  push_cast
  ring

/-- The masses of the family `y` are positive and at least double at each step. -/
theorem mass_yF_pos_double (k : ℕ) :
    0 < mass (yF k) (k + 2) ∧ 2 * mass (yF k) (k + 2) ≤ mass (yF (k + 1)) (k + 3) := by
  induction k with
  | zero =>
    constructor
    · show 0 < mass (yF 0) 2
      rw [mass_yF_zero]; norm_num
    · show 2 * mass (yF 0) 2 ≤ mass (yF 1) 3
      rw [mass_yF_zero, mass_yF_one]; norm_num
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h2 : 0 < mass (yF (k + 1)) (k + 3) := by linarith
    refine ⟨h2, ?_⟩
    show 2 * mass (yF (k + 1)) (k + 3) ≤ mass (yF (k + 2)) (k + 4)
    rw [mass_yF_succ]
    nlinarith [mul_nonneg hk h2.le, mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) h0.le]

end ChowTail

#print axioms ChowTail.Bt_succ
#print axioms ChowTail.E2_eq_Bt
#print axioms ChowTail.yF_succ
#print axioms ChowTail.yF_fwd_rev
#print axioms ChowTail.mass_yF_pos_double
#print axioms ChowTail.pchain
