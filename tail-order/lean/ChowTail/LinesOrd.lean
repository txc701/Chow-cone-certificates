import Mathlib
import ChowTail.LinesAug

/-!
# Sums of lines, ordinary Chow polynomial

For `M = (⊕_{i ≤ b} U_{2, 2 + a_i}) ⊕ B_{r - 2b}` the Chow polynomial is `∑_k e_k(a) D_{r,k}`
(expansion outside Lean), with `D_{r,0} = A_r` the Eulerian polynomial and

  `2 D_{r,k+1} = D_{r,k} - (1 + X) D_{r-1,k}`.

As elsewhere in the library the ordinary statements are multiplied by `X`:
`lineOrd k n = 2^k X D_{n+1+k,k}` and `XDline r k = X D_{r,k}`, compared with `eulA r = X A_r`
in ambient degree `r + 1`.

* `dsq`: the polynomials `w_0 = 1`, `w_1 = 0`, `w_{m+2} = Φ_{m+1} w_{m+1} + 2 (m + 1) X w_m`.
  (They are the binomial convolution squares `∑_j C(m, j) d_j d_{m-j}` of the derangement
  polynomials; this description is not used and not proved here.)
* `eulA_eq_Bt_dsq`: `X A_{n+1} = X ∑_k C(n, k) (1 + X)^{n-k} w_k`: the Eulerian polynomials
  are the binomial transform of `w`.
* `lineOrd_eq_Bt`: `2^k D_{n+1+k,k}` is the binomial transform of the `k`-fold shift of `w`.
* `lineOrd_step`: `D_{r,k+1}` is at least as concentrated as `D_{r,k}`.
* `XDline_chain`: `D_{r,j}` is at least as concentrated as `D_{r,i}` for `i ≤ j`, `2 j ≤ r`.
* `lines_tail_ordinary`: every combination `∑_k e_k D_{r,k}` with `e_k ≥ 0` is at least as
  concentrated as the Eulerian polynomial `A_r`.
* `lines_compare_ordinary`: weights tilted towards larger `k` give a more concentrated
  combination.

No real roots, no interlacing and no gamma-positivity are used.
-/

open Finset Polynomial

namespace ChowTail

/-! ### The family `w` -/

/-- `w_0 = 1`, `w_1 = 0`, `w_{m+2} = Φ_{m+1} w_{m+1} + 2 (m + 1) X w_m`; ambient degree `m`. -/
noncomputable def dsq : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 0
  | (n + 2) => Phi (n + 1) (dsq (n + 1)) + (2 * ((n : ℝ) + 1)) • (X * dsq n)

theorem dsq_zero : dsq 0 = 1 := rfl

theorem dsq_one : dsq 1 = 0 := rfl

theorem dsq_succ (n : ℕ) :
    dsq (n + 2) = Phi (n + 1) (dsq (n + 1)) + (2 * ((n : ℝ) + 1)) • (X * dsq n) := rfl

theorem dsq_mu_pos : (0 : ℝ) < (fun m : ℕ => 2 * ((m : ℝ) + 1)) 0 := by
  show (0 : ℝ) < 2 * (((0 : ℕ) : ℝ) + 1)
  norm_num

theorem dsq_derRec : DerRec dsq 0 (fun m => 2 * ((m : ℝ) + 1)) where
  su0 := symUnimodal_one
  rat0 := rat_one
  base := by rw [dsq_one, dsq_zero, Phi_one_poly]; simp
  step := fun m => dsq_succ m
  mu_nonneg := fun m => by
    show (0 : ℝ) ≤ 2 * ((m : ℝ) + 1)
    positivity

theorem dsq_su (m : ℕ) : SymUnimodal (dsq m) m := dsq_derRec.su m

theorem dsq_pchain : PChain dsq 0 := dsq_derRec.pchain_zero dsq_zero dsq_mu_pos

theorem dsq_mass_pos (s : ℕ) (hs : 2 ≤ s) : 0 < mass (dsq s) s :=
  dsq_derRec.mass_pos_zero dsq_zero dsq_mu_pos s hs

theorem dsq_shift_su (k m : ℕ) : SymUnimodal (shiftN k dsq m) (m + k) := by
  rw [shiftN_apply]; exact dsq_su (m + k)

theorem dsq_shift_pchain (k : ℕ) : PChain (shiftN k dsq) k := by
  have h := dsq_pchain.shiftN k
  rwa [Nat.zero_add] at h

/-! ### The Eulerian polynomials as a binomial transform -/

/-- The second term of the recurrence of `w`. -/
noncomputable def dsqm : ℕ → ℝ[X]
  | 0 => 0
  | (s + 1) => (2 * ((s : ℝ[X]) + 1)) * (X * dsq s)

theorem dsq_succ_dsqm (s : ℕ) : dsq (s + 1) = Phi s (dsq s) + dsqm s := by
  cases s with
  | zero =>
    show dsq 1 = Phi 0 (dsq 0) + 0
    rw [dsq_one, dsq_zero, Phi_one_poly]; simp
  | succ j =>
    show dsq (j + 2) = Phi (j + 1) (dsq (j + 1)) + (2 * ((j : ℝ[X]) + 1)) * (X * dsq j)
    rw [dsq_succ, mul_smul, smul_natCast_add_one, two_smul]
    ring

theorem Bt_dsqm (N : ℕ) : Bt dsqm (N + 1) = 2 * (((N : ℝ[X]) + 1) * (X * Bt dsq N)) := by
  unfold Bt
  rw [sum_range_succ' _ (N + 1), show dsqm 0 = 0 from rfl, mul_zero, smul_zero, add_zero,
    mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h : (N + 1) * N.choose k = (N + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq N k
  have h' : ((N : ℝ[X]) + 1) * (N.choose k : ℝ[X])
      = ((N + 1).choose (k + 1) : ℝ[X]) * ((k : ℝ[X]) + 1) := by
    exact_mod_cast h
  show ((N + 1).choose (k + 1) : ℝ)
    • ((1 + X) ^ (N + 1 - (k + 1)) * ((2 * ((k : ℝ[X]) + 1)) * (X * dsq k))) = _
  rw [Nat.add_sub_add_right, smul_eq_C_mul, map_natCast, smul_eq_C_mul, map_natCast]
  linear_combination (-(2 * ((1 : ℝ[X]) + X) ^ (N - k) * (X * dsq k))) * h'

theorem Bt_dsq_rec (N : ℕ) :
    Bt dsq (N + 2) = (1 + X) * Bt dsq (N + 1) + Phi (N + 1) (Bt dsq (N + 1)) := by
  have h1 : Bt dsq (N + 2) = (1 + X) * Bt dsq (N + 1) + Bt (fun k => dsq (k + 1)) (N + 1) :=
    Bt_succ dsq (N + 1)
  have h2 : Bt (fun k => dsq (k + 1)) (N + 1)
      = Bt (fun k => Phi k (dsq k)) (N + 1) + Bt dsqm (N + 1) := by
    rw [← Bt_add]
    congr 1
    funext k
    exact dsq_succ_dsqm k
  have h3 : Phi (N + 1) (Bt dsq (N + 1))
      = Bt (fun k => Phi k (dsq k)) (N + 1) + 2 * (((N : ℝ[X]) + 1) * (X * Bt dsq N)) :=
    Phi_Bt dsq 0 N
  rw [h1, h2, Bt_dsqm, h3]

/-- The recurrence `W_{n+1} = (1 + X) W_n + Φ_n W_n` of the binomial transform of `w`. -/
theorem Bt_dsq_rec' (n : ℕ) : Bt dsq (n + 1) = (1 + X) * Bt dsq n + Phi n (Bt dsq n) := by
  cases n with
  | zero =>
    have h1 : Bt dsq (0 + 1) = (1 + X) * Bt dsq 0 + Bt (fun k => dsq (k + 1)) 0 := Bt_succ dsq 0
    have h2 : Bt (fun k => dsq (k + 1)) 0 = dsq 1 := Bt_zero _
    rw [h1, h2, Bt_zero, dsq_zero, dsq_one, Phi_one_poly]
    simp
  | succ N => exact Bt_dsq_rec N

/-- **The Eulerian polynomials are the binomial transform of `w`:**
`X A_{n+1} = X ∑_k C(n, k) (1 + X)^{n-k} w_k`. -/
theorem eulA_eq_Bt_dsq (n : ℕ) : eulA (n + 1) = X * Bt dsq n := by
  induction n with
  | zero => rw [Bt_zero, dsq_zero, mul_one]; rfl
  | succ n ih =>
    have hrec : Bt dsq (n + 1) = (1 + X) * Bt dsq n + Phi n (Bt dsq n) := Bt_dsq_rec' n
    have hm := Phi_mul 2 n X (Bt dsq n)
    rw [Phi_X, show 2 + n = n + 2 by omega] at hm
    show eulA (n + 2) = X * Bt dsq (n + 1)
    rw [eulA_succ, ih, hm, hrec]
    ring

/-! ### The mixed coefficients -/

/-- `2^k X D_{n+1+k,k}`: `lineOrd 0 n = X A_{n+1}` and
`lineOrd (k+1) n = lineOrd k (n+1) - (1 + X) lineOrd k n`. -/
noncomputable def lineOrd : ℕ → ℕ → ℝ[X]
  | 0, n => eulA (n + 1)
  | (k + 1), n => lineOrd k (n + 1) - (1 + X) * lineOrd k n

theorem lineOrd_zero (n : ℕ) : lineOrd 0 n = eulA (n + 1) := rfl

theorem lineOrd_succ (k n : ℕ) :
    lineOrd (k + 1) n = lineOrd k (n + 1) - (1 + X) * lineOrd k n := rfl

/-- **`2^k D_{n+1+k,k}` is the binomial transform of the `k`-fold shift of `w`.** -/
theorem lineOrd_eq_Bt (k : ℕ) : ∀ n, lineOrd k n = X * Bt (shiftN k dsq) n := by
  induction k with
  | zero => intro n; exact eulA_eq_Bt_dsq n
  | succ k ih =>
    intro n
    have hs : Bt (shiftN k dsq) (n + 1)
        = (1 + X) * Bt (shiftN k dsq) n + Bt (shiftN (k + 1) dsq) n :=
      Bt_succ (shiftN k dsq) n
    rw [lineOrd_succ, ih, ih, hs]
    ring

theorem Bt_shift_dsq_vanish (k n : ℕ) :
    ∀ j, n + k < j → (Bt (shiftN k dsq) n).coeff j = 0 :=
  Bt_vanish (shiftN k dsq) k (fun m => (dsq_shift_su k m).vanish) n

theorem lineOrd_vanish (k n : ℕ) : ∀ j, n + k + 2 < j → (lineOrd k n).coeff j = 0 := by
  rw [lineOrd_eq_Bt]
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [coeff_X_mul]
  exact Bt_shift_dsq_vanish k n i (by omega)

theorem lineOrd_mass (k n : ℕ) :
    mass (lineOrd k n) (n + k + 2) = mass (Bt (shiftN k dsq) n) (n + k) := by
  rw [lineOrd_eq_Bt]
  exact mass_X_mul _ (n + k) (Bt_shift_dsq_vanish k n (n + k + 1) (by omega))

theorem mass_Bt_shift_dsq_pos (k n : ℕ) (h : k ≠ 1 ∨ 1 ≤ n) :
    0 < mass (Bt (shiftN k dsq) n) (n + k) := by
  by_cases hk : k = 1
  · have hn : 1 ≤ n := by
      rcases h with h | h
      · exact absurd hk h
      · exact h
    refine mass_Bt_pos (dsq_shift_su k) n 1 hn ?_
    rw [shiftN_apply]
    exact dsq_mass_pos (1 + k) (by omega)
  · refine mass_Bt_pos (dsq_shift_su k) n 0 (Nat.zero_le n) ?_
    rw [shiftN_apply]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      have e : mass (dsq 0) 0 = 1 := by rw [dsq_zero]; simp [mass]
      show 0 < mass (dsq 0) 0
      rw [e]; norm_num
    · exact dsq_mass_pos (0 + k) (by omega)

theorem lineOrd_mass_nonneg (k n : ℕ) : 0 ≤ mass (lineOrd k n) (n + k + 2) := by
  rw [lineOrd_mass]
  exact mass_Bt_nonneg (dsq_shift_su k) n

/-- The mixed coefficients have positive mass, except `D_{2,1} = 0`. -/
theorem lineOrd_mass_pos (k n : ℕ) (h : k ≠ 1 ∨ 1 ≤ n) :
    0 < mass (lineOrd k n) (n + k + 2) := by
  rw [lineOrd_mass]
  exact mass_Bt_shift_dsq_pos k n h

/-- **`D_{r,k+1}` is at least as concentrated as `D_{r,k}`** (`r = n + k + 2`). -/
theorem lineOrd_step (k n : ℕ) :
    Narrower (lineOrd (k + 1) n) (lineOrd k (n + 1)) (n + k + 3) := by
  rw [lineOrd_eq_Bt, lineOrd_eq_Bt]
  have h : Narrower (Bt (shiftN (k + 1) dsq) n) (Bt (shiftN k dsq) (n + 1)) (n + 1 + k) :=
    Bt_shift_narrower (shiftN k dsq) k (dsq_shift_su k) (dsq_shift_pchain k) n
  have hv1 : ∀ j, n + 1 + k < j → (Bt (shiftN (k + 1) dsq) n).coeff j = 0 :=
    fun j hj => Bt_shift_dsq_vanish (k + 1) n j (by omega)
  have hv2 : ∀ j, n + 1 + k < j → (Bt (shiftN k dsq) (n + 1)).coeff j = 0 :=
    Bt_shift_dsq_vanish k (n + 1)
  exact (Narrower.X_mul hv1 hv2 h).of_eq rfl rfl (by omega)

/-- `D_{r,k}` is at least as concentrated as `(1 + X) D_{r-1,k}`. -/
theorem lineOrd_fwd (k n : ℕ) :
    Narrower (lineOrd k (n + 1)) ((1 + X) * lineOrd k n) (n + k + 3) := by
  rw [lineOrd_eq_Bt, lineOrd_eq_Bt]
  have h : Narrower (Bt (shiftN k dsq) (n + 1)) ((1 + X) * Bt (shiftN k dsq) n) (n + 1 + k) :=
    Bt_fwd (shiftN k dsq) k (dsq_shift_pchain k) n
  have hv1 : ∀ j, n + 1 + k < j → (Bt (shiftN k dsq) (n + 1)).coeff j = 0 :=
    Bt_shift_dsq_vanish k (n + 1)
  have hv2 : ∀ j, n + 1 + k < j → ((1 + X) * Bt (shiftN k dsq) n).coeff j = 0 := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [one_add_X_mul_coeff_succ, Bt_shift_dsq_vanish k n (i + 1) (by omega),
      Bt_shift_dsq_vanish k n i (by omega), add_zero]
  exact (Narrower.X_mul hv1 hv2 h).of_eq rfl (by ring) (by omega)

/-- `X D_{r,k}`, with `D_{r,k}` the mixed coefficient of the ordinary expansion for sums of
lines (`1 ≤ r`, `2 k ≤ r`). -/
noncomputable def XDline (r k : ℕ) : ℝ[X] := (1 / 2 : ℝ) ^ k • lineOrd k (r - 1 - k)

theorem XDline_zero (r : ℕ) (hr : 1 ≤ r) : XDline r 0 = eulA r := by
  unfold XDline
  rw [pow_zero, one_smul, lineOrd_zero]
  congr 1
  omega

/-- The rank-shift recurrence `2 D_{r,k+1} = D_{r,k} - (1 + X) D_{r-1,k}`. -/
theorem XDline_succ (r k : ℕ) (h : 2 * (k + 1) ≤ r) :
    (2 : ℝ) • XDline r (k + 1) = XDline r k - (1 + X) * XDline (r - 1) k := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + k + 2 := ⟨r - k - 2, by omega⟩
  have e : (2 : ℝ) * (1 / 2) ^ (k + 1) = (1 / 2) ^ k := by rw [pow_succ]; ring
  unfold XDline
  rw [show n + k + 2 - 1 - (k + 1) = n by omega, show n + k + 2 - 1 - k = n + 1 by omega,
    show n + k + 2 - 1 - 1 - k = n by omega, lineOrd_succ, smul_smul, e, mul_smul_comm,
    ← smul_sub]

/-- **The mixed coefficients become more concentrated with the number of lines.** -/
theorem XDline_chain (r i j : ℕ) (hr : 1 ≤ r) (hij : i ≤ j) (hj : 2 * j ≤ r) :
    Narrower (XDline r j) (XDline r i) (r + 1) := by
  have hdeg : ∀ s, s ≤ j → r - 1 - s + s + 2 = r + 1 := by intro s hs; omega
  have hnn : ∀ s, 0 ≤ s → s ≤ j → 0 ≤ mass (lineOrd s (r - 1 - s)) (r + 1) := by
    intro s _ hs
    have h := lineOrd_mass_nonneg s (r - 1 - s)
    rwa [hdeg s hs] at h
  have hpos : ∀ s, 0 < s → s < j → 0 < mass (lineOrd s (r - 1 - s)) (r + 1) := by
    intro s hs0 hs
    have h := lineOrd_mass_pos s (r - 1 - s) (Or.inr (by omega))
    rwa [hdeg s hs.le] at h
  have hstep : ∀ s, 0 ≤ s → s + 1 ≤ j →
      Narrower (lineOrd (s + 1) (r - 1 - (s + 1))) (lineOrd s (r - 1 - s)) (r + 1) := by
    intro s _ hs
    have h := lineOrd_step s (r - 1 - (s + 1))
    refine h.of_eq rfl ?_ (by omega)
    congr 1
    omega
  have key : Narrower (lineOrd j (r - 1 - j)) (lineOrd i (r - 1 - i)) (r + 1) :=
    chain_of_steps' (fun s => lineOrd s (r - 1 - s)) (r + 1) 0 j hnn hpos hstep i j
      (Nat.zero_le i) hij (le_refl j)
  unfold XDline
  exact Narrower.smul_left _ (by positivity) (Narrower.smul_right _ (by positivity) key)

/-! ### The statements -/

/-- **Sums of lines, ordinary Chow polynomial.**  For `1 ≤ r`, `2 b ≤ r` and weights
`e_k ≥ 0`, the polynomial `∑_{k ≤ b} e_k D_{r,k}` is at least as concentrated as the Eulerian
polynomial `A_r` (both multiplied by `X`). -/
theorem lines_tail_ordinary (r b : ℕ) (hr : 1 ≤ r) (hb : 2 * b ≤ r) (e : ℕ → ℝ)
    (he : ∀ k, 0 ≤ e k) :
    Narrower (∑ k ∈ range (b + 1), e k • XDline r k) (eulA r) (r + 1) := by
  refine Narrower.sum _ _ _ _ fun k hk => ?_
  have hk' : k ≤ b := by have := mem_range.mp hk; omega
  have h := XDline_chain r 0 k hr (Nat.zero_le k) (by omega)
  rw [XDline_zero r hr] at h
  exact Narrower.smul_left _ (he k) h

/-- **Comparison of two sums of lines of the same rank, ordinary Chow polynomial.**  If the
weights `e'` are tilted towards larger `k` compared with `e` (likelihood-ratio order), then
`∑ e'_k D_{r,k}` is at least as concentrated as `∑ e_k D_{r,k}`. -/
theorem lines_compare_ordinary (r b : ℕ) (hr : 1 ≤ r) (hb : 2 * b ≤ r) (e e' : ℕ → ℝ)
    (hw : ∀ i j, i ≤ j → j ≤ b → e' i * e j ≤ e' j * e i) :
    Narrower (∑ k ∈ range (b + 1), e' k • XDline r k) (∑ k ∈ range (b + 1), e k • XDline r k)
      (r + 1) :=
  mixture_narrower (fun k => XDline r k) (r + 1) b
    (fun i j hij hj => XDline_chain r i j hr hij (by omega)) e e' hw

end ChowTail

#print axioms ChowTail.dsq_derRec
#print axioms ChowTail.eulA_eq_Bt_dsq
#print axioms ChowTail.lineOrd_eq_Bt
#print axioms ChowTail.lineOrd_step
#print axioms ChowTail.XDline_succ
#print axioms ChowTail.XDline_chain
#print axioms ChowTail.lines_tail_ordinary
#print axioms ChowTail.lines_compare_ordinary
