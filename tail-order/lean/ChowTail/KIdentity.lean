import Mathlib
import ChowTail.Weights

/-!
# Layer 3, third part: the K-identities

For both families the last Boolean term is a binomial combination of the `g`-terms:
* ordinary:  `d_{k+2} = ∑_{s+l=k} C(k+2, s) X d_s S_{l+1}`                       (`der_K`);
* augmented: `X A_{k+2} = X S_{k+2} + ∑_{s+l=k} C(k+2, s+1) X (X A_{s+1}) S_l`  (`eulA_K`).
In the notation of the paving decomposition this is `q_{r-1} = ∑_{s ≤ r-3} C(r-1, s) g_s`
(`hK_ord`, `hK_aug`), the hypothesis `hK` of `paving_tail_family`.

Both are proved by induction from the recurrences, using that `Phi` is additive and satisfies
the Leibniz rule `Phi (D + E) (p q) = Phi D p * q + p * Phi E q`, together with
`Phi 2 X = X + X^2`, `Phi m S_{m+1} = (m + 1) X S_m`, the identity
`(1 + X) S_{l+1} = S_{l+2} + X S_l`, Pascal's rule and the absorption identity.
-/

open Finset Polynomial

namespace ChowTail

/-! ### `Phi` is additive and satisfies the Leibniz rule -/

theorem Phi_eq (D : ℕ) (p : ℝ[X]) :
    Phi D p = (D : ℝ[X]) * (X * p) + X * derivative p - X * (X * derivative p) := by
  unfold Phi; rw [map_natCast]

theorem Phi_add (D : ℕ) (p q : ℝ[X]) : Phi D (p + q) = Phi D p + Phi D q := by
  rw [Phi_eq, Phi_eq, Phi_eq, derivative_add]; ring

theorem Phi_sum {ι : Type*} (D : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    Phi D (∑ a ∈ s, f a) = ∑ a ∈ s, Phi D (f a) :=
  map_sum (AddMonoidHom.mk' (Phi D) (Phi_add D)) f s

/-- Leibniz rule: the ambient degrees add. -/
theorem Phi_mul (D E : ℕ) (p q : ℝ[X]) :
    Phi (D + E) (p * q) = Phi D p * q + p * Phi E q := by
  rw [Phi_eq, Phi_eq, Phi_eq, derivative_mul]; push_cast; ring

theorem Phi_natCast_mul (D n : ℕ) (p : ℝ[X]) :
    Phi D ((n : ℝ[X]) * p) = (n : ℝ[X]) * Phi D p := by
  rw [Phi_eq, Phi_eq, derivative_mul, derivative_natCast]; ring

theorem Phi_X : Phi 2 (X : ℝ[X]) = X + X ^ 2 := by
  rw [Phi_eq, derivative_X]; push_cast; ring

theorem Phi_S (m : ℕ) : Phi m (S (m + 1)) = ((m : ℝ[X]) + 1) * (X * S m) := by
  have e : ((m : ℝ[X]) + 1) = C ((m : ℝ) + 1) := by rw [map_add, map_natCast, map_one]
  ext i
  cases i with
  | zero => rw [Phi_coeff_zero, e, coeff_C_mul, coeff_X_mul_zero, mul_zero]
  | succ j =>
    rw [Phi_coeff_succ, S_coeff, S_coeff, e, coeff_C_mul, coeff_X_mul, S_coeff]
    split_ifs <;>
      first
        | ring1
        | (exfalso; omega)
        | (have hjm : j = m := by omega
           subst hjm; ring1)

theorem smul_natCast_add_one (j : ℕ) (q : ℝ[X]) :
    ((j : ℝ) + 1) • q = ((j : ℝ[X]) + 1) * q := by
  rw [smul_eq_C_mul, map_add, map_natCast, map_one]

/-! ### Ordinary case -/

/-- `dm s = s X d_{s-1}`, the second term of the recurrence of the derangement polynomials. -/
noncomputable def dm : ℕ → ℝ[X]
  | 0 => 0
  | (s + 1) => ((s : ℝ[X]) + 1) * (X * der s)

theorem der_succ_dm (s : ℕ) : der (s + 1) = Phi s (der s) + dm s := by
  cases s with
  | zero =>
    show der 1 = Phi 0 (der 0) + 0
    rw [der_one, der_zero, Phi_eq, derivative_one]; simp
  | succ j =>
    show der (j + 2) = Phi (j + 1) (der (j + 1)) + ((j : ℝ[X]) + 1) * (X * der j)
    rw [der_succ, smul_natCast_add_one]

theorem Phi_term_der (s l : ℕ) :
    Phi (s + l + 2) (X * der s * S (l + 1))
      = X * der s * S (l + 2) + X * der s * (X * S l) + X * der (s + 1) * S (l + 1)
        - X * dm s * S (l + 1) + ((l : ℝ[X]) + 1) * (X * der s * (X * S l)) := by
  have hg := one_add_X_mul_S l
  have hd := der_succ_dm s
  rw [show s + l + 2 = (2 + s) + l by ring, Phi_mul (2 + s) l, Phi_mul 2 s, Phi_X, Phi_S]
  linear_combination (X * der s) * hg - (X * S (l + 1)) * hd

/-- **K-identity, ordinary case**: `d_{k+2} = ∑_{s+l=k} C(k+2, s) X d_s S_{l+1}`. -/
theorem der_K (k : ℕ) :
    der (k + 2) = ∑ p ∈ antidiagonal k,
      ((k + 2).choose p.1 : ℝ[X]) * (X * der p.1 * S (p.2 + 1)) := by
  induction k with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, sum_singleton]
    show der 2 = ((2 : ℕ).choose 0 : ℝ[X]) * (X * der 0 * S 1)
    rw [der_two, der_zero, S_one, Nat.choose_zero_right]; simp
  | succ k ih =>
    show der (k + 3) = ∑ p ∈ antidiagonal (k + 1),
      ((k + 3).choose p.1 : ℝ[X]) * (X * der p.1 * S (p.2 + 1))
    obtain ⟨S1, hS1⟩ : ∃ a : ℝ[X], a = ∑ p ∈ antidiagonal k,
        ((k + 2).choose p.1 : ℝ[X]) * (X * der p.1 * S (p.2 + 2)) := ⟨_, rfl⟩
    obtain ⟨S2, hS2⟩ : ∃ a : ℝ[X], a = ∑ p ∈ antidiagonal k,
        ((k + 2).choose p.1 : ℝ[X]) * (X * der p.1 * (X * S p.2)) := ⟨_, rfl⟩
    obtain ⟨S3, hS3⟩ : ∃ a : ℝ[X], a = ∑ p ∈ antidiagonal k,
        ((k + 2).choose p.1 : ℝ[X]) * (X * der (p.1 + 1) * S (p.2 + 1)) := ⟨_, rfl⟩
    obtain ⟨S4, hS4⟩ : ∃ a : ℝ[X], a = ∑ p ∈ antidiagonal k,
        ((k + 2).choose p.1 : ℝ[X]) * (X * dm p.1 * S (p.2 + 1)) := ⟨_, rfl⟩
    obtain ⟨S5, hS5⟩ : ∃ a : ℝ[X], a = ∑ p ∈ antidiagonal k,
        ((k + 2).choose p.1 : ℝ[X]) * (((p.2 : ℝ[X]) + 1) * (X * der p.1 * (X * S p.2))) :=
      ⟨_, rfl⟩
    obtain ⟨S6, hS6⟩ : ∃ a : ℝ[X], a = ∑ p ∈ antidiagonal k,
        ((k + 2).choose (p.1 + 1) : ℝ[X]) * (X * der (p.1 + 1) * S (p.2 + 1)) := ⟨_, rfl⟩
    -- (a) the operator applied to the induction hypothesis
    have ha : Phi (k + 2) (der (k + 2)) = S1 + S2 + S3 - S4 + S5 := by
      rw [ih, Phi_sum, hS1, hS2, hS3, hS4, hS5, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      have hk : p.1 + p.2 = k := mem_antidiagonal.mp hp
      rw [Phi_natCast_mul, show k + 2 = p.1 + p.2 + 2 by omega, Phi_term_der]
      ring
    -- (b) two ways of splitting a sum over the antidiagonal of `k + 1`
    have hb : ((k + 2 : ℕ) : ℝ[X]) * (X * der (k + 1)) + S1 = X * S (k + 2) + S6 := by
      have e1 : ∑ p ∈ antidiagonal (k + 1),
          ((k + 2).choose p.1 : ℝ[X]) * (X * der p.1 * S (p.2 + 1))
          = ((k + 2).choose (k + 1) : ℝ[X]) * (X * der (k + 1) * S 1) + S1 := by
        rw [hS1]; exact Finset.Nat.sum_antidiagonal_succ'
      have e2 : ∑ p ∈ antidiagonal (k + 1),
          ((k + 2).choose p.1 : ℝ[X]) * (X * der p.1 * S (p.2 + 1))
          = ((k + 2).choose 0 : ℝ[X]) * (X * der 0 * S (k + 2)) + S6 := by
        rw [hS6]; exact Finset.Nat.sum_antidiagonal_succ
      have c1 : (k + 2).choose (k + 1) = k + 2 := Nat.choose_succ_self_right (k + 1)
      rw [e1, c1, Nat.choose_zero_right, der_zero, S_one, Nat.cast_one] at e2
      linear_combination e2
    -- (c) the same for the sum with `dm`, and the absorption identity
    have hc : S4 = S2 + S5 := by
      have g1 : ∑ p ∈ antidiagonal (k + 1),
          ((k + 2).choose p.1 : ℝ[X]) * (X * dm p.1 * S p.2)
          = ((k + 2).choose (k + 1) : ℝ[X]) * (X * dm (k + 1) * S 0) + S4 := by
        rw [hS4]; exact Finset.Nat.sum_antidiagonal_succ'
      have g2 : ∑ p ∈ antidiagonal (k + 1),
          ((k + 2).choose p.1 : ℝ[X]) * (X * dm p.1 * S p.2)
          = ((k + 2).choose 0 : ℝ[X]) * (X * dm 0 * S (k + 1))
            + ∑ p ∈ antidiagonal k,
              ((k + 2).choose (p.1 + 1) : ℝ[X]) * (X * dm (p.1 + 1) * S p.2) :=
        Finset.Nat.sum_antidiagonal_succ
      rw [g1, S_zero, show dm 0 = 0 from rfl] at g2
      have g3 : S4 = ∑ p ∈ antidiagonal k,
          ((k + 2).choose (p.1 + 1) : ℝ[X]) * (X * dm (p.1 + 1) * S p.2) := by
        linear_combination g2
      rw [g3, hS2, hS5, ← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      have hk : p.1 + p.2 = k := mem_antidiagonal.mp hp
      have hnat : (k + 2).choose (p.1 + 1) * (p.1 + 1) = (k + 2).choose p.1 * (p.2 + 2) := by
        have := Nat.choose_succ_right_eq (k + 2) p.1
        rw [show k + 2 - p.1 = p.2 + 2 by omega] at this
        exact this
      have habs : ((k + 2).choose (p.1 + 1) : ℝ[X]) * ((p.1 : ℝ[X]) + 1)
          = ((k + 2).choose p.1 : ℝ[X]) * ((p.2 : ℝ[X]) + 2) := by exact_mod_cast hnat
      show ((k + 2).choose (p.1 + 1) : ℝ[X]) * (X * (((p.1 : ℝ[X]) + 1) * (X * der p.1)) * S p.2)
        = _
      linear_combination (X * der p.1 * (X * S p.2)) * habs
    -- (d) the right-hand side, by Pascal's rule
    have hd : ∑ p ∈ antidiagonal (k + 1),
        ((k + 3).choose p.1 : ℝ[X]) * (X * der p.1 * S (p.2 + 1))
        = X * S (k + 2) + S3 + S6 := by
      have d1 : ∑ p ∈ antidiagonal (k + 1),
          ((k + 3).choose p.1 : ℝ[X]) * (X * der p.1 * S (p.2 + 1))
          = ((k + 3).choose 0 : ℝ[X]) * (X * der 0 * S (k + 2))
            + ∑ p ∈ antidiagonal k,
              ((k + 3).choose (p.1 + 1) : ℝ[X]) * (X * der (p.1 + 1) * S (p.2 + 1)) :=
        Finset.Nat.sum_antidiagonal_succ
      have d2 : ∑ p ∈ antidiagonal k,
          ((k + 3).choose (p.1 + 1) : ℝ[X]) * (X * der (p.1 + 1) * S (p.2 + 1)) = S3 + S6 := by
        rw [hS3, hS6, ← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        have hp : ((k + 3).choose (p.1 + 1) : ℝ[X])
            = ((k + 2).choose p.1 : ℝ[X]) + ((k + 2).choose (p.1 + 1) : ℝ[X]) := by
          exact_mod_cast Nat.choose_succ_succ' (k + 2) p.1
        rw [hp]; ring
      rw [d1, d2, Nat.choose_zero_right, der_zero, Nat.cast_one]; ring
    have hL : der (k + 3)
        = Phi (k + 2) (der (k + 2)) + ((k + 2 : ℕ) : ℝ[X]) * (X * der (k + 1)) := by
      have h := der_succ (k + 1)
      rw [smul_natCast_add_one] at h
      have e : (((k + 1 : ℕ) : ℝ[X]) + 1) = ((k + 2 : ℕ) : ℝ[X]) := by push_cast; ring
      rw [e] at h
      exact h
    rw [hL, hd, ha]
    linear_combination hb - hc

/-- The K-identity as the hypothesis `hK` of `paving_tail_family`, ordinary case, rank `ρ + 3`. -/
theorem hK_ord (ρ : ℕ) :
    qOrd (ρ + 3) (ρ + 2) = ∑ s ∈ range (ρ + 1), ((ρ + 2).choose s : ℝ) • gOrd (ρ + 3) s := by
  have h : der (ρ + 2) = ∑ s ∈ range (ρ + 1),
      ((ρ + 2).choose s : ℝ[X]) * (X * der s * S (ρ - s + 1)) := by
    rw [der_K ρ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hq : qOrd (ρ + 3) (ρ + 2) = der (ρ + 2) := by
    show der (ρ + 2) * S (ρ + 3 - (ρ + 2)) = der (ρ + 2)
    rw [show ρ + 3 - (ρ + 2) = 1 by omega, S_one, mul_one]
  rw [hq, h]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.mp hs
  show ((ρ + 2).choose s : ℝ[X]) * (X * der s * S (ρ - s + 1))
    = ((ρ + 2).choose s : ℝ) • (X * der s * S (ρ + 3 - 2 - s))
  rw [show ρ + 3 - 2 - s = ρ - s + 1 by omega, smul_eq_C_mul, map_natCast]

/-! ### Augmented case -/

theorem Phi_term_eul (s l : ℕ) :
    Phi (s + l + 4) (X * eulA (s + 1) * S (l + 1))
      = X * eulA (s + 1) * S (l + 2) + X * eulA (s + 1) * (X * S l)
        + X * eulA (s + 2) * S (l + 1) + ((l : ℝ[X]) + 1) * (X * eulA (s + 1) * (X * S l)) := by
  have hg := one_add_X_mul_S l
  rw [show s + l + 4 = (2 + (s + 2)) + l by ring, Phi_mul (2 + (s + 2)) l, Phi_mul 2 (s + 2),
    Phi_X, Phi_S, ← eulA_succ s]
  linear_combination (X * eulA (s + 1)) * hg

/-- **K-identity, augmented case**, two consecutive instances (the induction needs both):
`X A_{k+2} = X S_{k+2} + ∑_{s+l=k} C(k+2, s+1) X (X A_{s+1}) S_l`. -/
theorem eulA_K (k : ℕ) :
    (eulA (k + 2) = X * S (k + 2) + ∑ p ∈ antidiagonal k,
        ((k + 2).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S p.2))
    ∧ (eulA (k + 3) = X * S (k + 3) + ∑ p ∈ antidiagonal (k + 1),
        ((k + 3).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S p.2)) := by
  induction k with
  | zero =>
    constructor
    · rw [Finset.Nat.antidiagonal_zero, sum_singleton]
      show eulA 2 = X * S 2 + ((2 : ℕ).choose 1 : ℝ[X]) * (X * eulA 1 * S 0)
      rw [S_zero, eulA_two, S_two]; ring
    · rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, sum_singleton]
      show eulA 3 = X * S 3 + (((3 : ℕ).choose 1 : ℝ[X]) * (X * eulA 1 * S 1)
        + ((3 : ℕ).choose 2 : ℝ[X]) * (X * eulA 2 * S 0))
      have c31 : (3 : ℕ).choose 1 = 3 := by decide
      rw [S_zero, S_one, eulA_three, S_three, eulA_one, c31]
      push_cast; ring
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h1, ?_⟩
    show eulA (k + 4) = X * S (k + 4) + ∑ p ∈ antidiagonal (k + 2),
      ((k + 4).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S p.2)
    obtain ⟨B0, hB0⟩ : ∃ a : ℝ[X], a = ∑ p ∈ antidiagonal k,
        ((k + 2).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S p.2) := ⟨_, rfl⟩
    obtain ⟨B1, hB1⟩ : ∃ a : ℝ[X], a = ∑ p ∈ antidiagonal k,
        ((k + 3).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S (p.2 + 1)) := ⟨_, rfl⟩
    obtain ⟨A1, hA1⟩ : ∃ a : ℝ[X], a = ∑ p ∈ antidiagonal k,
        ((k + 3).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S (p.2 + 2)) := ⟨_, rfl⟩
    obtain ⟨A2, hA2⟩ : ∃ a : ℝ[X], a = ∑ p ∈ antidiagonal k,
        ((k + 3).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * (X * S p.2)) := ⟨_, rfl⟩
    obtain ⟨A3, hA3⟩ : ∃ a : ℝ[X], a = ∑ p ∈ antidiagonal k,
        ((k + 3).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 2) * S (p.2 + 1)) := ⟨_, rfl⟩
    obtain ⟨A5, hA5⟩ : ∃ a : ℝ[X], a = ∑ p ∈ antidiagonal k,
        ((k + 3).choose (p.1 + 1) : ℝ[X])
          * (((p.2 : ℝ[X]) + 1) * (X * eulA (p.1 + 1) * (X * S p.2))) := ⟨_, rfl⟩
    rw [← hB0] at h0
    -- the hypothesis for `k + 1` without the term containing `S 0`
    have h1' : eulA (k + 3) = X * S (k + 3) + B1 := by
      have e : ∑ p ∈ antidiagonal (k + 1),
          ((k + 3).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S p.2)
          = ((k + 3).choose (k + 2) : ℝ[X]) * (X * eulA (k + 2) * S 0) + B1 := by
        rw [hB1]; exact Finset.Nat.sum_antidiagonal_succ'
      rw [h1, e, S_zero]; ring
    -- (a) the operator applied to it
    have ha : Phi (k + 4) (eulA (k + 3))
        = (X + X ^ 2) * S (k + 3) + X * (((k : ℝ[X]) + 3) * (X * S (k + 2)))
          + A1 + A2 + A3 + A5 := by
      have t0 : Phi (k + 4) (X * S (k + 3))
          = (X + X ^ 2) * S (k + 3) + X * (((k : ℝ[X]) + 3) * (X * S (k + 2))) := by
        have t := Phi_mul 2 (k + 2) X (S (k + 2 + 1))
        rw [Phi_X, Phi_S] at t
        have e : (((k + 2 : ℕ) : ℝ[X]) + 1) = (k : ℝ[X]) + 3 := by push_cast; ring
        rw [e] at t
        have t' : Phi (k + 4) (X * S (k + 3))
            = (X + X ^ 2) * S (k + 3) + X * (((k : ℝ[X]) + 3) * (X * S (k + 2))) := by
          rw [show k + 4 = 2 + (k + 2) by ring]; exact t
        exact t'
      have t1 : Phi (k + 4) B1 = A1 + A2 + A3 + A5 := by
        rw [hB1, Phi_sum, hA1, hA2, hA3, hA5, ← sum_add_distrib, ← sum_add_distrib,
          ← sum_add_distrib]
        refine sum_congr rfl fun p hp => ?_
        have hk : p.1 + p.2 = k := mem_antidiagonal.mp hp
        rw [Phi_natCast_mul, show k + 4 = p.1 + p.2 + 4 by omega, Phi_term_eul]
        ring
      rw [h1', Phi_add, t0, t1]; ring
    -- (c) absorption, and the hypothesis for `k`
    have hc : A2 + A5 = ((k : ℝ[X]) + 3) * X * B0 := by
      rw [hA2, hA5, hB0, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have hk : p.1 + p.2 = k := mem_antidiagonal.mp hp
      have hnat : (k + 2).choose (p.1 + 1) * (k + 3) = (k + 3).choose (p.1 + 1) * (p.2 + 2) := by
        have := Nat.choose_mul_succ_eq (k + 2) (p.1 + 1)
        rw [show k + 2 + 1 - (p.1 + 1) = p.2 + 2 by omega] at this
        exact this
      have habs : ((k + 2).choose (p.1 + 1) : ℝ[X]) * ((k : ℝ[X]) + 3)
          = ((k + 3).choose (p.1 + 1) : ℝ[X]) * ((p.2 : ℝ[X]) + 2) := by exact_mod_cast hnat
      linear_combination (-(X * eulA (p.1 + 1) * (X * S p.2))) * habs
    -- (d) the right-hand side
    have hd : ∑ p ∈ antidiagonal (k + 2),
        ((k + 4).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S p.2)
        = ((k : ℝ[X]) + 3) * (X * eulA (k + 2)) + A1 + (X * X * S (k + 2) + A3) := by
      have d0 : ∑ p ∈ antidiagonal (k + 2),
          ((k + 4).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S p.2)
          = ((k + 4).choose (k + 3) : ℝ[X]) * (X * eulA (k + 3) * S 0)
            + ∑ p ∈ antidiagonal (k + 1),
              ((k + 4).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S (p.2 + 1)) :=
        Finset.Nat.sum_antidiagonal_succ'
      have d1 : ∑ p ∈ antidiagonal (k + 1),
          ((k + 4).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S (p.2 + 1))
          = ∑ p ∈ antidiagonal (k + 1),
              ((k + 3).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S (p.2 + 1))
            + ∑ p ∈ antidiagonal (k + 1),
              ((k + 3).choose p.1 : ℝ[X]) * (X * eulA (p.1 + 1) * S (p.2 + 1)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        have hp : ((k + 4).choose (p.1 + 1) : ℝ[X])
            = ((k + 3).choose p.1 : ℝ[X]) + ((k + 3).choose (p.1 + 1) : ℝ[X]) := by
          exact_mod_cast Nat.choose_succ_succ' (k + 3) p.1
        rw [hp]; ring
      have d2 : ∑ p ∈ antidiagonal (k + 1),
          ((k + 3).choose (p.1 + 1) : ℝ[X]) * (X * eulA (p.1 + 1) * S (p.2 + 1))
          = ((k + 3).choose (k + 2) : ℝ[X]) * (X * eulA (k + 2) * S 1) + A1 := by
        rw [hA1]; exact Finset.Nat.sum_antidiagonal_succ'
      have d3 : ∑ p ∈ antidiagonal (k + 1),
          ((k + 3).choose p.1 : ℝ[X]) * (X * eulA (p.1 + 1) * S (p.2 + 1))
          = ((k + 3).choose 0 : ℝ[X]) * (X * eulA 1 * S (k + 2)) + A3 := by
        rw [hA3]; exact Finset.Nat.sum_antidiagonal_succ
      have c1 : (k + 3).choose (k + 2) = k + 3 := Nat.choose_succ_self_right (k + 2)
      rw [d0, d1, d2, d3, S_zero, S_one, c1, Nat.choose_zero_right, eulA_one]
      push_cast; ring
    have hL : eulA (k + 4) = Phi (k + 4) (eulA (k + 3)) := eulA_succ (k + 2)
    have hg : (1 + X) * S (k + 3) = S (k + 4) + X * S (k + 2) := one_add_X_mul_S (k + 2)
    rw [hL, hd, ha]
    linear_combination X * hg + hc - ((k : ℝ[X]) + 3) * X * h0

/-- The K-identity as the hypothesis `hK` of `paving_tail_family`, augmented case. -/
theorem hK_aug (ρ : ℕ) :
    qAug (ρ + 3) (ρ + 2) = ∑ s ∈ range (ρ + 1), ((ρ + 2).choose s : ℝ) • gAug (ρ + 3) s := by
  have h : eulA (ρ + 2) = X * S (ρ + 2)
      + (∑ x ∈ range ρ, ((ρ + 2).choose (x + 1) : ℝ[X]) * (X * eulA (x + 1) * S (ρ - x))
        + ((ρ + 2).choose (ρ + 1) : ℝ[X]) * (X * eulA (ρ + 1) * S (ρ - ρ))) := by
    rw [(eulA_K ρ).1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  rw [Nat.sub_self, S_zero, mul_zero, mul_zero, add_zero] at h
  have hq : qAug (ρ + 3) (ρ + 2) = eulA (ρ + 2) := by
    show (if ρ + 2 = 0 then S (ρ + 3 + 1) else eulA (ρ + 2) * S (ρ + 3 - (ρ + 2))) = eulA (ρ + 2)
    rw [if_neg (by omega), show ρ + 3 - (ρ + 2) = 1 by omega, S_one, mul_one]
  have hg0 : ((ρ + 2).choose 0 : ℝ) • gAug (ρ + 3) 0 = X * S (ρ + 2) := by
    show ((ρ + 2).choose 0 : ℝ) • (if (0 : ℕ) = 0 then X * S (ρ + 3 - 1)
      else X * eulA 0 * S (ρ + 3 - 2 - 0)) = X * S (ρ + 2)
    rw [if_pos rfl, Nat.choose_zero_right, Nat.cast_one, one_smul,
      show ρ + 3 - 1 = ρ + 2 by omega]
  have hsum : ∑ s ∈ range ρ, ((ρ + 2).choose (s + 1) : ℝ) • gAug (ρ + 3) (s + 1)
      = ∑ x ∈ range ρ, ((ρ + 2).choose (x + 1) : ℝ[X]) * (X * eulA (x + 1) * S (ρ - x)) := by
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_range.mp hs
    show ((ρ + 2).choose (s + 1) : ℝ) • (if s + 1 = 0 then X * S (ρ + 3 - 1)
      else X * eulA (s + 1) * S (ρ + 3 - 2 - (s + 1))) = _
    rw [if_neg (by omega), show ρ + 3 - 2 - (s + 1) = ρ - s by omega, smul_eq_C_mul,
      map_natCast]
  rw [hq, h, sum_range_succ', hg0, hsum, add_comm]

end ChowTail

#print axioms ChowTail.Phi_mul
#print axioms ChowTail.Phi_S
#print axioms ChowTail.der_K
#print axioms ChowTail.eulA_K
#print axioms ChowTail.hK_ord
#print axioms ChowTail.hK_aug
