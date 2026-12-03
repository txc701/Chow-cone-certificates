import Mathlib
import ChowTail.CoreAug

/-!
# The Boolean reference polynomials

The statements for uniform and paving matroids compare with the Boolean polynomials written as
`∑_{s<r} C(r, s) q_s` (`qOrd`, `qAug`); the statements for the rank-three core compare with
`eulA r = X A_r` and with `binEul r`.  This file identifies them.

* `eulA_eq_sum_der`: `X A_n = X ∑_{s ≤ n} C(n, s) d_s`  (permutations by their fixed points).
* `boolean_ordinary_all`: `X ∑_{s<r} C(r, s) d_s S_{r-s} = X A_r`  for `r ≥ 1`.
* `refAug r = 1 + ∑_{1 ≤ s ≤ r} C(r, s) X A_s`: the binomial Eulerian polynomial in its usual
  form.
* `boolean_augmented_all`: `∑_{s<r} C(r, s) qAug r s = refAug r`  for `r ≥ 1`.
* `binEul_eq_refAug`: `∑_k C(n, k) (1 + X)^{n-k} d_k = 1 + ∑_{s ≥ 1} C(n, s) X A_s`.  Both
  sides satisfy `G_{n+2} = (1 + X) G_{n+1} + Φ_{n+1} G_{n+1} - (n + 1) X G_n`
  (`binEul_rec`, `refAug_rec`).
* `core_tail_augmented_ref`, `E2_eq_refAug`: the augmented core statement with `refAug`.
* `uniform_tail_ordinary_eul`, `uniform_tail_augmented_ref`, `paving_tail_ordinary_eul`,
  `paving_tail_augmented_ref`, `paving_tail_ordinary_blocks_eul`,
  `paving_tail_augmented_blocks_ref`: the statements for uniform and paving matroids with
  `eulA r` (ordinary, multiplied by `X`) and `refAug r` (augmented) as the reference, so that
  all statements of the library compare with the same two families.
-/

open Finset Polynomial

namespace ChowTail

theorem S_succ_eq (L : ℕ) : S (L + 1) = 1 + X * S L := by
  unfold S
  rw [sum_range_succ', mul_sum, pow_zero]
  have h : ∑ i ∈ range L, (X : ℝ[X]) ^ (i + 1) = ∑ i ∈ range L, X * X ^ i :=
    sum_congr rfl fun i _ => pow_succ' X i
  rw [h]
  ring

/-! ### More on `Phi` -/

theorem Phi_shift (D D' : ℕ) (p : ℝ[X]) :
    Phi D p = Phi D' p + ((D : ℝ[X]) - (D' : ℝ[X])) * (X * p) := by
  rw [Phi_eq, Phi_eq]
  ring

theorem Phi_one_poly (D : ℕ) : Phi D (1 : ℝ[X]) = (D : ℝ[X]) * X := by
  rw [Phi_eq, derivative_one]
  ring

theorem Phi_pow_succ (m : ℕ) :
    Phi (m + 1) (((1 : ℝ[X]) + X) ^ (m + 1)) = ((m : ℝ[X]) + 1) * (2 * X * (1 + X) ^ m) := by
  induction m with
  | zero => simp [Phi_one_add_X]
  | succ m ih =>
    have h := Phi_mul (m + 1) 1 (((1 : ℝ[X]) + X) ^ (m + 1)) (1 + X)
    rw [ih, Phi_one_add_X] at h
    rw [pow_succ ((1 : ℝ[X]) + X) (m + 1), h]
    push_cast
    ring

theorem Phi_X_mul_der (n s : ℕ) :
    Phi (n + 1) (X * der s)
      = X * der s + X * Phi s (der s) + ((n : ℝ[X]) - (s : ℝ[X])) * (X ^ 2 * der s) := by
  rw [Phi_eq, Phi_eq, derivative_mul, derivative_X]
  push_cast
  ring

/-! ### Ordinary case: `X A_n = X ∑ C(n, s) d_s` -/

theorem sum_der_step (n : ℕ) :
    Phi (n + 1) (X * ∑ s ∈ range (n + 1), (n.choose s : ℝ[X]) * der s)
      = X * ∑ s ∈ range (n + 2), ((n + 1).choose s : ℝ[X]) * der s := by
  have hL : Phi (n + 1) (X * ∑ s ∈ range (n + 1), (n.choose s : ℝ[X]) * der s)
      = ∑ s ∈ range (n + 1), (n.choose s : ℝ[X])
          * (X * der s + X * Phi s (der s) + ((n : ℝ[X]) - (s : ℝ[X])) * (X ^ 2 * der s)) := by
    rw [mul_sum, Phi_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [show X * ((n.choose s : ℝ[X]) * der s) = (n.choose s : ℝ[X]) * (X * der s) by ring,
      Phi_natCast_mul, Phi_X_mul_der]
  have e1 : ∑ s ∈ range (n + 1), (n.choose s : ℝ[X]) * der s
      = ∑ s ∈ range (n + 1), (n.choose (s + 1) : ℝ[X]) * der (s + 1) + der 0 := by
    rw [sum_range_succ' _ n, sum_range_succ _ n, Nat.choose_succ_self, Nat.choose_zero_right]
    simp
  have hP : ∑ s ∈ range (n + 2), ((n + 1).choose s : ℝ[X]) * der s
      = ∑ s ∈ range (n + 1), (n.choose s : ℝ[X]) * der s
        + ∑ s ∈ range (n + 1), (n.choose s : ℝ[X]) * der (s + 1) := by
    rw [sum_range_succ' _ (n + 1), e1]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
    ring
  have hA : ∑ s ∈ range (n + 1), (n.choose s : ℝ[X]) * dm s
      = ∑ s ∈ range (n + 1), (n.choose s : ℝ[X]) * (((n : ℝ[X]) - (s : ℝ[X])) * (X * der s)) := by
    have z : (n.choose n : ℝ[X]) * (((n : ℝ[X]) - (n : ℝ[X])) * (X * der n)) = 0 := by ring
    rw [sum_range_succ' _ n, sum_range_succ _ n, z, add_zero, show dm 0 = 0 from rfl, mul_zero,
      add_zero]
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_range.mp hs
    have hnat : n.choose (s + 1) * (s + 1) = n.choose s * (n - s) :=
      Nat.choose_succ_right_eq n s
    have hcast : (n.choose (s + 1) : ℝ[X]) * ((s : ℝ[X]) + 1)
        = (n.choose s : ℝ[X]) * ((n : ℝ[X]) - (s : ℝ[X])) := by
      have e : ((n - s : ℕ) : ℝ[X]) = (n : ℝ[X]) - s := Nat.cast_sub (by omega)
      rw [← e]
      exact_mod_cast hnat
    show (n.choose (s + 1) : ℝ[X]) * (((s : ℝ[X]) + 1) * (X * der s)) = _
    linear_combination (X * der s) * hcast
  have hD : ∑ s ∈ range (n + 1), (n.choose s : ℝ[X]) * der (s + 1)
      = ∑ s ∈ range (n + 1), (n.choose s : ℝ[X]) * Phi s (der s)
        + ∑ s ∈ range (n + 1), (n.choose s : ℝ[X]) * dm s := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by rw [der_succ_dm]; ring
  rw [hL, hP, hD, hA, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-- **`X A_n = X ∑_{s ≤ n} C(n, s) d_s`** (`n = r + 1`). -/
theorem eulA_eq_sum_der (r : ℕ) :
    eulA (r + 1) = X * ∑ s ∈ range (r + 2), ((r + 1).choose s : ℝ[X]) * der s := by
  induction r with
  | zero =>
    show eulA 1 = X * ∑ s ∈ range 2, ((1 : ℕ).choose s : ℝ[X]) * der s
    rw [sum_range_succ, sum_range_one, der_zero, der_one, eulA_one]
    simp
  | succ r ih =>
    show eulA (r + 2) = X * ∑ s ∈ range (r + 3), ((r + 2).choose s : ℝ[X]) * der s
    rw [eulA_succ, ih]
    exact sum_der_step (r + 1)

/-- **The ordinary Boolean reference polynomial is the Eulerian polynomial**, rank `k + 2`:
`X ∑_{s<r} C(r, s) d_s S_{r-s} = X A_r`. -/
theorem boolean_ordinary (k : ℕ) :
    X * ∑ s ∈ range (k + 2), ((k + 2).choose s : ℝ) • qOrd (k + 2) s = eulA (k + 2) := by
  have hK : der (k + 2) = ∑ s ∈ range (k + 1),
      ((k + 2).choose s : ℝ[X]) * (X * der s * S (k - s + 1)) := by
    rw [der_K k, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hE : eulA (k + 2) = X * ∑ s ∈ range (k + 3), ((k + 2).choose s : ℝ[X]) * der s :=
    eulA_eq_sum_der (k + 1)
  have hterm : ∀ s ∈ range (k + 2), ((k + 2).choose s : ℝ) • qOrd (k + 2) s
      = ((k + 2).choose s : ℝ[X]) * der s
        + ((k + 2).choose s : ℝ[X]) * (X * der s * S (k + 1 - s)) := by
    intro s hs
    have hs' := mem_range.mp hs
    show ((k + 2).choose s : ℝ) • (der s * S (k + 2 - s)) = _
    rw [show k + 2 - s = (k + 1 - s) + 1 by omega, S_succ_eq, smul_eq_C_mul, map_natCast]
    ring
  have hlast : ∑ s ∈ range (k + 2), ((k + 2).choose s : ℝ[X]) * (X * der s * S (k + 1 - s))
      = der (k + 2) := by
    rw [sum_range_succ, Nat.sub_self, S_zero, mul_zero, mul_zero, add_zero, hK]
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_range.mp hs
    rw [show k + 1 - s = k - s + 1 by omega]
  rw [hE, sum_congr rfl hterm, sum_add_distrib, hlast, sum_range_succ _ (k + 2),
    Nat.choose_self, Nat.cast_one, one_mul]

/-- The same for every rank `r ≥ 1`. -/
theorem boolean_ordinary_all (r : ℕ) (hr : 1 ≤ r) :
    X * ∑ s ∈ range r, (r.choose s : ℝ) • qOrd r s = eulA r := by
  rcases Nat.lt_or_ge r 2 with h | h
  · have h1 : r = 1 := by omega
    subst h1
    rw [sum_range_one]
    show X * (((1 : ℕ).choose 0 : ℝ) • (der 0 * S 1)) = X
    rw [der_zero, S_one, Nat.choose_zero_right, Nat.cast_one, one_smul, mul_one, mul_one]
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    exact boolean_ordinary k

/-! ### Augmented case: the binomial Eulerian polynomial -/

/-- The binomial Eulerian polynomial `1 + ∑_{1 ≤ s ≤ N} C(N, s) X A_s`. -/
noncomputable def refAug (N : ℕ) : ℝ[X] :=
  1 + ∑ s ∈ range N, (N.choose (s + 1) : ℝ) • eulA (s + 1)

theorem refAug_eq (N : ℕ) :
    refAug N = 1 + ∑ s ∈ range N, (N.choose (s + 1) : ℝ[X]) * eulA (s + 1) := by
  unfold refAug
  congr 1
  exact sum_congr rfl fun s _ => by rw [smul_eq_C_mul, map_natCast]

/-- **The augmented Boolean reference polynomial is the binomial Eulerian polynomial**, rank
`k + 2`: `S_{r+1} + ∑_{1 ≤ s<r} C(r, s) X A_s S_{r-s} = 1 + ∑_{1 ≤ s ≤ r} C(r, s) X A_s`. -/
theorem boolean_augmented (k : ℕ) :
    ∑ s ∈ range (k + 2), ((k + 2).choose s : ℝ) • qAug (k + 2) s = refAug (k + 2) := by
  have hK : eulA (k + 2) = X * S (k + 2)
      + ∑ x ∈ range (k + 1),
          ((k + 2).choose (x + 1) : ℝ[X]) * (X * eulA (x + 1) * S (k - x)) := by
    rw [(eulA_K k).1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h0 : ((k + 2).choose 0 : ℝ) • qAug (k + 2) 0 = 1 + X * S (k + 2) := by
    show ((k + 2).choose 0 : ℝ)
      • (if (0 : ℕ) = 0 then S (k + 2 + 1) else eulA 0 * S (k + 2 - 0)) = _
    rw [if_pos rfl, Nat.choose_zero_right, Nat.cast_one, one_smul, S_succ_eq]
  have hterm : ∀ s ∈ range (k + 1), ((k + 2).choose (s + 1) : ℝ) • qAug (k + 2) (s + 1)
      = ((k + 2).choose (s + 1) : ℝ[X]) * eulA (s + 1)
        + ((k + 2).choose (s + 1) : ℝ[X]) * (X * eulA (s + 1) * S (k - s)) := by
    intro s hs
    have hs' := mem_range.mp hs
    show ((k + 2).choose (s + 1) : ℝ)
      • (if s + 1 = 0 then S (k + 2 + 1) else eulA (s + 1) * S (k + 2 - (s + 1))) = _
    rw [if_neg (by omega), show k + 2 - (s + 1) = (k - s) + 1 by omega, S_succ_eq,
      smul_eq_C_mul, map_natCast]
    ring
  rw [refAug_eq, sum_range_succ', sum_range_succ _ (k + 1), sum_congr rfl hterm,
    sum_add_distrib, h0, Nat.choose_self, Nat.cast_one, one_mul, hK]
  ring

/-- The same for every rank `r ≥ 1`. -/
theorem boolean_augmented_all (r : ℕ) (hr : 1 ≤ r) :
    ∑ s ∈ range r, (r.choose s : ℝ) • qAug r s = refAug r := by
  rcases Nat.lt_or_ge r 2 with h | h
  · have h1 : r = 1 := by omega
    subst h1
    unfold refAug
    rw [sum_range_one, sum_range_one]
    show ((1 : ℕ).choose 0 : ℝ) • S 2 = 1 + ((1 : ℕ).choose 1 : ℝ) • eulA 1
    rw [S_two, eulA_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul,
      one_smul]
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    exact boolean_augmented k

/-! ### The recurrence of `binEul` -/

theorem Bt_dm (N : ℕ) : Bt dm (N + 1) = ((N : ℝ[X]) + 1) * (X * binEul N) := by
  unfold binEul Bt
  rw [sum_range_succ' _ (N + 1), show dm 0 = 0 from rfl, mul_zero, smul_zero, add_zero,
    mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h : (N + 1) * N.choose k = (N + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq N k
  have h' : ((N : ℝ[X]) + 1) * (N.choose k : ℝ[X])
      = ((N + 1).choose (k + 1) : ℝ[X]) * ((k : ℝ[X]) + 1) := by
    exact_mod_cast h
  show ((N + 1).choose (k + 1) : ℝ)
    • ((1 + X) ^ (N + 1 - (k + 1)) * (((k : ℝ[X]) + 1) * (X * der k))) = _
  rw [Nat.add_sub_add_right, smul_eq_C_mul, map_natCast, smul_eq_C_mul, map_natCast]
  linear_combination (-(((1 : ℝ[X]) + X) ^ (N - k) * (X * der k))) * h'

theorem Phi_binEul (N : ℕ) :
    Phi (N + 1) (binEul (N + 1))
      = Bt (fun k => Phi k (der k)) (N + 1) + 2 * (((N : ℝ[X]) + 1) * (X * binEul N)) := by
  have hterm : ∀ k ∈ range (N + 2),
      Phi (N + 1) (((N + 1).choose k : ℝ) • ((1 + X) ^ (N + 1 - k) * der k))
        = ((N + 1).choose k : ℝ) • ((1 + X) ^ (N + 1 - k) * Phi k (der k))
          + ((N + 1).choose k : ℝ[X])
            * (Phi (N + 1 - k) ((1 + X) ^ (N + 1 - k)) * der k) := by
    intro k hk
    have hk' : k ≤ N + 1 := by have := mem_range.mp hk; omega
    have hsplit : Phi (N + 1) ((1 + X) ^ (N + 1 - k) * der k)
        = Phi (N + 1 - k) ((1 + X) ^ (N + 1 - k)) * der k
          + (1 + X) ^ (N + 1 - k) * Phi k (der k) := by
      have h := Phi_mul (N + 1 - k) k (((1 : ℝ[X]) + X) ^ (N + 1 - k)) (der k)
      rw [Nat.sub_add_cancel hk'] at h
      exact h
    rw [smul_eq_C_mul, map_natCast, Phi_natCast_mul, hsplit, smul_eq_C_mul, map_natCast]
    ring
  have hsecond : ∑ k ∈ range (N + 2),
        ((N + 1).choose k : ℝ[X]) * (Phi (N + 1 - k) ((1 + X) ^ (N + 1 - k)) * der k)
      = 2 * (((N : ℝ[X]) + 1) * (X * binEul N)) := by
    rw [sum_range_succ _ (N + 1), Nat.sub_self, pow_zero, Phi_one_poly, Nat.cast_zero, zero_mul,
      zero_mul, mul_zero, add_zero]
    unfold binEul Bt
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
    linear_combination (-(2 * X * ((1 : ℝ[X]) + X) ^ (N - k) * der k)) * hcast
  show Phi (N + 1)
      (∑ k ∈ range (N + 2), ((N + 1).choose k : ℝ) • ((1 + X) ^ (N + 1 - k) * der k))
    = ∑ k ∈ range (N + 2), ((N + 1).choose k : ℝ) • ((1 + X) ^ (N + 1 - k) * Phi k (der k))
      + 2 * (((N : ℝ[X]) + 1) * (X * binEul N))
  rw [Phi_sum, sum_congr rfl hterm, sum_add_distrib, hsecond]

/-- **Recurrence of the binomial Eulerian polynomials** (derangement form). -/
theorem binEul_rec (N : ℕ) :
    binEul (N + 2) = (1 + X) * binEul (N + 1) + Phi (N + 1) (binEul (N + 1))
      - ((N : ℝ[X]) + 1) * (X * binEul N) := by
  have h1 : binEul (N + 2) = (1 + X) * binEul (N + 1) + Bt (fun k => der (k + 1)) (N + 1) :=
    Bt_succ der (N + 1)
  have h2 : Bt (fun k => der (k + 1)) (N + 1)
      = Bt (fun k => Phi k (der k)) (N + 1) + Bt dm (N + 1) := by
    rw [← Bt_add]
    congr 1
    funext k
    exact der_succ_dm k
  rw [h1, h2, Bt_dm, Phi_binEul]
  ring

/-! ### The recurrence of `refAug` -/

theorem refAug_succ (n : ℕ) :
    refAug (n + 1)
      = refAug n + X + ∑ s ∈ range n, (n.choose (s + 1) : ℝ[X]) * eulA (s + 2) := by
  have e1 : ∑ s ∈ range (n + 1), (n.choose s : ℝ[X]) * eulA (s + 1)
      = ∑ s ∈ range n, (n.choose (s + 1) : ℝ[X]) * eulA (s + 2) + X := by
    rw [sum_range_succ' _ n]
    show ∑ s ∈ range n, (n.choose (s + 1) : ℝ[X]) * eulA (s + 2)
      + (n.choose 0 : ℝ[X]) * X = _
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have e2 : ∑ s ∈ range (n + 1), (n.choose (s + 1) : ℝ[X]) * eulA (s + 1)
      = ∑ s ∈ range n, (n.choose (s + 1) : ℝ[X]) * eulA (s + 1) := by
    rw [sum_range_succ _ n, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  have e3 : ∑ s ∈ range (n + 1), ((n + 1).choose (s + 1) : ℝ[X]) * eulA (s + 1)
      = ∑ s ∈ range (n + 1), (n.choose s : ℝ[X]) * eulA (s + 1)
        + ∑ s ∈ range (n + 1), (n.choose (s + 1) : ℝ[X]) * eulA (s + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [Nat.choose_succ_succ' n s]
    push_cast
    ring
  rw [refAug_eq, refAug_eq, e3, e1, e2]
  ring

theorem refAug_abs (N : ℕ) :
    ∑ s ∈ range (N + 1), ((N + 1).choose (s + 1) : ℝ[X]) * (((N : ℝ[X]) - (s : ℝ[X])) * eulA (s + 1))
      = ((N : ℝ[X]) + 1) * (refAug N - 1) := by
  have z : ((N + 1).choose (N + 1) : ℝ[X]) * (((N : ℝ[X]) - (N : ℝ[X])) * eulA (N + 1)) = 0 := by
    ring
  rw [sum_range_succ _ N, z, add_zero, refAug_eq, add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.mp hs
  have hnat : N.choose (s + 1) * (N + 1) = (N + 1).choose (s + 1) * (N - s) := by
    have h := Nat.choose_mul_succ_eq N (s + 1)
    rw [Nat.add_sub_add_right] at h
    exact h
  have hcast : (N.choose (s + 1) : ℝ[X]) * ((N : ℝ[X]) + 1)
      = ((N + 1).choose (s + 1) : ℝ[X]) * ((N : ℝ[X]) - (s : ℝ[X])) := by
    have e : ((N - s : ℕ) : ℝ[X]) = (N : ℝ[X]) - s := Nat.cast_sub (by omega)
    rw [← e]
    exact_mod_cast hnat
  linear_combination (-eulA (s + 1)) * hcast

theorem Phi_refAug (N : ℕ) :
    Phi (N + 1) (refAug (N + 1))
      = refAug (N + 2) - (1 + X) * refAug (N + 1) + ((N : ℝ[X]) + 1) * (X * refAug N) := by
  have hS : refAug (N + 2) = refAug (N + 1) + X
      + ∑ s ∈ range (N + 1), ((N + 1).choose (s + 1) : ℝ[X]) * eulA (s + 2) :=
    refAug_succ (N + 1)
  have hA := refAug_abs N
  have hE := refAug_eq (N + 1)
  have hterm : ∀ s ∈ range (N + 1),
      Phi (N + 1) (((N + 1).choose (s + 1) : ℝ[X]) * eulA (s + 1))
        = ((N + 1).choose (s + 1) : ℝ[X]) * eulA (s + 2)
          + X * (((N + 1).choose (s + 1) : ℝ[X]) * (((N : ℝ[X]) - (s : ℝ[X])) * eulA (s + 1)))
          - X * (((N + 1).choose (s + 1) : ℝ[X]) * eulA (s + 1)) := by
    intro s _
    rw [Phi_natCast_mul, Phi_shift (N + 1) (s + 2) (eulA (s + 1)), ← eulA_succ s]
    push_cast
    ring
  have hP : Phi (N + 1) (refAug (N + 1)) = ((N : ℝ[X]) + 1) * X
      + ∑ s ∈ range (N + 1), ((N + 1).choose (s + 1) : ℝ[X]) * eulA (s + 2)
      + X * ∑ s ∈ range (N + 1),
          ((N + 1).choose (s + 1) : ℝ[X]) * (((N : ℝ[X]) - (s : ℝ[X])) * eulA (s + 1))
      - X * ∑ s ∈ range (N + 1), ((N + 1).choose (s + 1) : ℝ[X]) * eulA (s + 1) := by
    rw [hE, Phi_add, Phi_one_poly, Phi_sum, sum_congr rfl hterm, sum_sub_distrib,
      sum_add_distrib, mul_sum, mul_sum]
    push_cast
    ring
  rw [hP]
  linear_combination (-1 : ℝ[X]) * hS + X * hA + X * hE

/-- **Recurrence of the binomial Eulerian polynomials** (usual form). -/
theorem refAug_rec (N : ℕ) :
    refAug (N + 2) = (1 + X) * refAug (N + 1) + Phi (N + 1) (refAug (N + 1))
      - ((N : ℝ[X]) + 1) * (X * refAug N) := by
  rw [Phi_refAug]
  ring

/-! ### The two forms agree -/

/-- **`∑_k C(n, k) (1 + X)^{n-k} d_k = 1 + ∑_{s ≥ 1} C(n, s) X A_s`.** -/
theorem binEul_eq_refAug (N : ℕ) : binEul N = refAug N := by
  have key : ∀ M, binEul M = refAug M ∧ binEul (M + 1) = refAug (M + 1) := by
    intro M
    induction M with
    | zero =>
      constructor
      · show ∑ k ∈ range 1, ((0 : ℕ).choose k : ℝ) • ((1 + X) ^ (0 - k) * der k)
          = 1 + ∑ s ∈ range 0, ((0 : ℕ).choose (s + 1) : ℝ) • eulA (s + 1)
        rw [sum_range_one, sum_range_zero, der_zero]
        simp
      · show ∑ k ∈ range 2, ((1 : ℕ).choose k : ℝ) • ((1 + X) ^ (1 - k) * der k)
          = 1 + ∑ s ∈ range 1, ((1 : ℕ).choose (s + 1) : ℝ) • eulA (s + 1)
        rw [sum_range_succ, sum_range_one, sum_range_one, der_zero, der_one]
        show ((1 : ℕ).choose 0 : ℝ) • ((1 + X) ^ 1 * 1) + ((1 : ℕ).choose 1 : ℝ) • ((1 + X) ^ 0 * 0)
          = 1 + ((1 : ℕ).choose 1 : ℝ) • X
        simp
    | succ M ih =>
      refine ⟨ih.2, ?_⟩
      show binEul (M + 2) = refAug (M + 2)
      rw [binEul_rec, refAug_rec, ih.1, ih.2]
  exact (key N).1

/-- The augmented Boolean reference polynomial in the form used for the core. -/
theorem boolean_augmented_binEul (r : ℕ) (hr : 1 ≤ r) :
    ∑ s ∈ range r, (r.choose s : ℝ) • qAug r s = binEul r := by
  rw [boolean_augmented_all r hr, binEul_eq_refAug]

theorem E2_eq_refAug (n : ℕ) :
    E2 n = refAug (n + 2) - (1 + X) * refAug (n + 1) + X * refAug n := by
  unfold E2
  rw [binEul_eq_refAug, binEul_eq_refAug, binEul_eq_refAug]

/-- **Rank-three core plus coloops, augmented Chow polynomial**, with the binomial Eulerian
polynomial in its usual form `1 + ∑ C(r, s) X A_s`. -/
theorem core_tail_augmented_ref (n : ℕ) {ι : Type*} (s : Finset ι) (c j0 : ι → ℝ)
    (hc : ∀ a ∈ s, 2 ≤ c a) (hj : ∀ a ∈ s, 0 ≤ j0 a) (hj' : ∀ a ∈ s, j0 a ≤ 2 * c a - 3) :
    Narrower (refAug (n + 3) + ∑ a ∈ s, incAug n (c a) (j0 a)) (refAug (n + 3)) (n + 3) := by
  rw [← binEul_eq_refAug]
  exact core_tail_augmented n s c j0 hc hj hj'

/-! ### The uniform and paving statements with the classical reference polynomials

The ordinary statements are multiplied by `X` (ambient degree `r + 1`), which is the
normalisation of `core_tail_ordinary`; the augmented statements are unchanged. -/

theorem Narrower.X_mul {p q : ℝ[X]} {D : ℕ} (hp : ∀ i, D < i → p.coeff i = 0)
    (hq : ∀ i, D < i → q.coeff i = 0) (h : Narrower p q D) :
    Narrower (X * p) (X * q) (D + 2) :=
  (Narrower.mul_left hp hq symUnimodal_X h).of_eq rfl rfl (add_comm 2 D)

theorem qOrd_vanish (r s D : ℕ) (hs : s < r) (hD : r ≤ D + 1) :
    ∀ i, D < i → (qOrd r s).coeff i = 0 := by
  intro i hi
  obtain ⟨m, hm⟩ : ∃ m, r - s = m + 1 := ⟨r - s - 1, by omega⟩
  show (der s * S (r - s)).coeff i = 0
  rw [hm]
  exact vanish_mul (der_su s).vanish (S_symUnimodal m).vanish i (by omega)

theorem gOrd_vanish (r s D : ℕ) (hs : s + 2 < r) (hD : r ≤ D + 1) :
    ∀ i, D < i → (gOrd r s).coeff i = 0 := by
  intro i hi
  obtain ⟨m, hm⟩ : ∃ m, r - 2 - s = m + 1 := ⟨r - 2 - s - 1, by omega⟩
  show (X * der s * S (r - 2 - s)).coeff i = 0
  rw [hm]
  exact vanish_mul (vanish_mul symUnimodal_X.vanish (der_su s).vanish) (S_symUnimodal m).vanish i
    (by omega)

theorem sum_qOrd_vanish (r m D : ℕ) (w : ℕ → ℝ) (hm : m ≤ r) (hD : r ≤ D + 1) :
    ∀ i, D < i → (∑ s ∈ range m, w s • qOrd r s).coeff i = 0 := by
  intro i hi
  rw [finsetSum_coeff]
  refine sum_eq_zero fun s hs => ?_
  rw [coeff_smul, qOrd_vanish r s D (by have := mem_range.mp hs; omega) hD i hi, smul_zero]

theorem sum_gOrd_vanish (r m D : ℕ) (w : ℕ → ℝ) (hm : m + 2 ≤ r) (hD : r ≤ D + 1) :
    ∀ i, D < i → (∑ s ∈ range m, w s • gOrd r s).coeff i = 0 := by
  intro i hi
  rw [finsetSum_coeff]
  refine sum_eq_zero fun s hs => ?_
  rw [coeff_smul, gOrd_vanish r s D (by have := mem_range.mp hs; omega) hD i hi, smul_zero]

/-- **Uniform matroids, ordinary Chow polynomial, against the Eulerian polynomial**
(every rank `r ≥ 1`, every `n ≥ r`). -/
theorem uniform_tail_ordinary_eul (r n : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) :
    Narrower (X * ∑ s ∈ range r, (n.choose s : ℝ) • qOrd r s) (eulA r) (r + 1) := by
  have h := uniform_tail_ordinary_all r n hr hn
  have h' := Narrower.X_mul
    (sum_qOrd_vanish r r (r - 1) (fun s => (n.choose s : ℝ)) le_rfl (by omega))
    (sum_qOrd_vanish r r (r - 1) (fun s => (r.choose s : ℝ)) le_rfl (by omega)) h
  exact h'.of_eq rfl (boolean_ordinary_all r hr) (by omega)

/-- **Uniform matroids, augmented Chow polynomial, against the binomial Eulerian polynomial**
(every rank `r ≥ 1`, every `n ≥ r`). -/
theorem uniform_tail_augmented_ref (r n : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) :
    Narrower (∑ s ∈ range r, (n.choose s : ℝ) • qAug r s) (refAug r) r :=
  (uniform_tail_augmented_all r n hr hn).of_eq rfl (boolean_augmented_all r hr) rfl

/-- The ordinary paving statement, multiplied by `X` and with the Eulerian polynomial as the
reference. -/
theorem paving_shape_eul (ρ n : ℕ) (J : ℕ → ℝ)
    (h : Narrower
      (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qOrd (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gOrd (ρ + 3) s)
      (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qOrd (ρ + 3) s) (ρ + 2)) :
    Narrower
      (X * (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qOrd (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gOrd (ρ + 3) s))
      (eulA (ρ + 3)) (ρ + 4) := by
  have hv1 : ∀ i, ρ + 2 < i →
      (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qOrd (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gOrd (ρ + 3) s).coeff i = 0 := by
    intro i hi
    have e1 := sum_qOrd_vanish (ρ + 3) (ρ + 2) (ρ + 2) (fun s => (n.choose s : ℝ)) (by omega)
      (by omega) i hi
    have e2 := sum_gOrd_vanish (ρ + 3) (ρ + 1) (ρ + 2) J (by omega) (by omega) i hi
    rw [coeff_add, e1, e2, add_zero]
  have hv2 := sum_qOrd_vanish (ρ + 3) (ρ + 3) (ρ + 2) (fun s => ((ρ + 3).choose s : ℝ)) le_rfl
    (by omega)
  exact (Narrower.X_mul hv1 hv2 h).of_eq rfl (boolean_ordinary_all (ρ + 3) (by omega)) (by omega)

/-- **Paving matroids, ordinary Chow polynomial, against the Eulerian polynomial**
(rank `r = ρ + 3`, numerical hypotheses on `J`). -/
theorem paving_tail_ordinary_eul (ρ n : ℕ) (hn : ρ + 3 ≤ n) (J : ℕ → ℝ)
    (hJ : ∀ s < ρ + 1, ((s : ℝ) + 1) * (n.choose (s + 1) : ℝ) ≤ J s)
    (hu : ∀ s, s + 1 < ρ + 1 →
      J s * ((ρ + 2).choose (s + 1) : ℝ) ≤ J (s + 1) * ((ρ + 2).choose s : ℝ)) :
    Narrower
      (X * (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qOrd (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gOrd (ρ + 3) s))
      (eulA (ρ + 3)) (ρ + 4) :=
  paving_shape_eul ρ n J (paving_tail_ordinary ρ n hn J hJ hu)

/-- **Paving matroids, augmented Chow polynomial, against the binomial Eulerian polynomial**
(rank `r = ρ + 3`, numerical hypotheses on `J`). -/
theorem paving_tail_augmented_ref (ρ n : ℕ) (hn : ρ + 3 ≤ n) (J : ℕ → ℝ)
    (hJ : ∀ s < ρ + 1, ((s : ℝ) + 1) * (n.choose (s + 1) : ℝ) ≤ J s)
    (hu : ∀ s, s + 1 < ρ + 1 →
      J s * ((ρ + 2).choose (s + 1) : ℝ) ≤ J (s + 1) * ((ρ + 2).choose s : ℝ)) :
    Narrower
      (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • qAug (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), J s • gAug (ρ + 3) s)
      (refAug (ρ + 3)) (ρ + 3) :=
  (paving_tail_augmented ρ n hn J hJ hu).of_eq rfl (boolean_augmented_all (ρ + 3) (by omega)) rfl

section Blocks

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **Paving matroids, ordinary Chow polynomial, against the Eulerian polynomial**, from the
axioms of the family `H` of hyperplanes (rank `r = ρ + 3`, `J_s = ∑_{h ∈ H} C(|h|, s)`). -/
theorem paving_tail_ordinary_blocks_eul (ρ : ℕ) (hn : ρ + 3 ≤ Fintype.card α)
    (H : Finset (Finset α)) (hP : PavingBlocks H (ρ + 2)) :
    Narrower
      (X * (∑ s ∈ range (ρ + 2), ((Fintype.card α).choose s : ℝ) • qOrd (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), (Jsum H s : ℝ) • gOrd (ρ + 3) s))
      (eulA (ρ + 3)) (ρ + 4) :=
  paving_shape_eul ρ (Fintype.card α) (fun s => (Jsum H s : ℝ))
    (paving_tail_ordinary_blocks ρ hn H hP)

/-- **Paving matroids, augmented Chow polynomial, against the binomial Eulerian polynomial**,
from the axioms of the family `H` of hyperplanes. -/
theorem paving_tail_augmented_blocks_ref (ρ : ℕ) (hn : ρ + 3 ≤ Fintype.card α)
    (H : Finset (Finset α)) (hP : PavingBlocks H (ρ + 2)) :
    Narrower
      (∑ s ∈ range (ρ + 2), ((Fintype.card α).choose s : ℝ) • qAug (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), (Jsum H s : ℝ) • gAug (ρ + 3) s)
      (refAug (ρ + 3)) (ρ + 3) :=
  (paving_tail_augmented_blocks ρ hn H hP).of_eq rfl
    (boolean_augmented_all (ρ + 3) (by omega)) rfl

end Blocks

end ChowTail

#print axioms ChowTail.eulA_eq_sum_der
#print axioms ChowTail.boolean_ordinary_all
#print axioms ChowTail.boolean_augmented_all
#print axioms ChowTail.binEul_rec
#print axioms ChowTail.refAug_rec
#print axioms ChowTail.binEul_eq_refAug
#print axioms ChowTail.core_tail_augmented_ref
#print axioms ChowTail.uniform_tail_ordinary_eul
#print axioms ChowTail.uniform_tail_augmented_ref
#print axioms ChowTail.paving_tail_ordinary_eul
#print axioms ChowTail.paving_tail_augmented_ref
#print axioms ChowTail.paving_tail_ordinary_blocks_eul
#print axioms ChowTail.paving_tail_augmented_blocks_ref
