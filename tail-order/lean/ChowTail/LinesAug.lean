import Mathlib
import ChowTail.Transform

/-!
# Sums of lines, augmented Chow polynomial

For `M = (⊕_{i ≤ b} U_{2, 2 + a_i}) ⊕ B_{r - 2b}` the augmented Chow polynomial is
`∑_k e_k(a) E_{r,k}` (expansion outside Lean), with `E_{r,0} = G_r` the binomial Eulerian
polynomial and

  `2 E_{r,k+1} = E_{r,k} - (1 + X) E_{r-1,k} + X E_{r-2,k}`.

Here `lineAug k n = 2^k E_{n+2k,k}` and `Eline r k = E_{r,k}`.

* `DerRec.lift`: if `c` has the derangement recurrence with multipliers `m + 1`, so has the
  lifted family `c_{m+2} + (1 + X) c_{m+1} + X c_m`, with the ambient degrees raised by two.
* `lineAug_eq_Bt`: `2^k E_{n+2k,k}` is the binomial transform of the `k`-fold lift of the
  derangement polynomials.
* `lineAug_step`: `E_{r,k+1}` is at least as concentrated as `E_{r,k}`.
* `Eline_chain`: `E_{r,j}` is at least as concentrated as `E_{r,i}` for `i ≤ j`, `2 j ≤ r`.
* `lines_tail_augmented`: every combination `∑_k e_k E_{r,k}` with `e_k ≥ 0` is at least as
  concentrated as the binomial Eulerian polynomial `G_r`.
* `lines_compare_augmented`: weights tilted towards larger `k` give a more concentrated
  combination.

No real roots, no interlacing and no gamma-positivity are used.
-/

open Finset Polynomial

namespace ChowTail

/-! ### Lifting the derangement recurrence -/

theorem DerRec.step' {c : ℕ → ℝ[X]} {ε : ℕ} (h : DerRec c ε (fun m => (m : ℝ) + 1)) (m : ℕ) :
    c (m + 2) = Phi (m + 1 + ε) (c (m + 1)) + ((m : ℝ[X]) + 1) * (X * c m) := by
  have hs : c (m + 2) = Phi (m + 1 + ε) (c (m + 1)) + ((m : ℝ) + 1) • (X * c m) := h.step m
  rw [smul_natCast_add_one] at hs
  exact hs

/-- **The lifted family has the derangement recurrence**, with ambient degrees raised by
two. -/
theorem DerRec.lift {c : ℕ → ℝ[X]} {ε : ℕ} (h : DerRec c ε (fun m => (m : ℝ) + 1)) :
    DerRec (lift c) (ε + 2) (fun m => (m : ℝ) + 1) where
  su0 := by
    have s0 : SymUnimodal (c 0) ε := h.su0
    have s1 : SymUnimodal (c 1) (1 + ε) := h.su 1
    have s2 : SymUnimodal (c 2) (2 + ε) := h.su 2
    show SymUnimodal (c 2 + (1 + X) * c 1 + X * c 0) (ε + 2)
    exact ((s2.of_eq (by omega)).add (s1.one_add_X_mul.of_eq (by omega))).add s0.X_mul
  rat0 := by
    have s0 : SymUnimodal (c 0) ε := h.su0
    have r0 : Rat (c 0) ε := h.rat0
    have s1 : SymUnimodal (c 1) (1 + ε) := h.su 1
    have r1 : Rat (c 1) (1 + ε) := h.rat 1
    have r2 : Rat (c 2) (2 + ε) := h.rat 2
    show Rat (c 2 + (1 + X) * c 1 + X * c 0) (ε + 2)
    exact ((r2.of_eq (by omega)).add ((Rat.one_add_X_mul s1.sym r1).of_eq (by omega))).add
      (Rat.X_mul s0.coeff_nonneg r0)
  base := by
    have e1 : c 1 = Phi ε (c 0) := h.base
    have e2 : c 2 = Phi (1 + ε) (c 1) + (((0 : ℕ) : ℝ[X]) + 1) * (X * c 0) := h.step' 0
    have e3 : c 3 = Phi (2 + ε) (c 2) + (((1 : ℕ) : ℝ[X]) + 1) * (X * c 1) := h.step' 1
    have p1 : Phi (2 + ε) ((1 + X) * c 1) = 2 * X * c 1 + (1 + X) * Phi (1 + ε) (c 1) := by
      have hh := Phi_mul 1 (1 + ε) (1 + X) (c 1)
      rw [Phi_one_add_X, show 1 + (1 + ε) = 2 + ε by omega] at hh
      exact hh
    have p2 : Phi (2 + ε) (X * c 0) = (X + X ^ 2) * c 0 + X * Phi ε (c 0) := by
      have hh := Phi_mul 2 ε X (c 0)
      rw [Phi_X] at hh
      exact hh
    show c 3 + (1 + X) * c 2 + X * c 1 = Phi (ε + 2) (c 2 + (1 + X) * c 1 + X * c 0)
    rw [show ε + 2 = 2 + ε by omega, Phi_add, Phi_add, p1, p2, ← e1]
    push_cast at e2 e3
    linear_combination e3 + (1 + X) * e2
  step := by
    intro m
    have h4 : c (m + 4)
        = Phi (m + 3 + ε) (c (m + 3)) + (((m + 2 : ℕ) : ℝ[X]) + 1) * (X * c (m + 2)) :=
      h.step' (m + 2)
    have h3 : c (m + 3)
        = Phi (m + 2 + ε) (c (m + 2)) + (((m + 1 : ℕ) : ℝ[X]) + 1) * (X * c (m + 1)) :=
      h.step' (m + 1)
    have h2 : c (m + 2) = Phi (m + 1 + ε) (c (m + 1)) + ((m : ℝ[X]) + 1) * (X * c m) :=
      h.step' m
    have p1 : Phi (m + 3 + ε) ((1 + X) * c (m + 2))
        = 2 * X * c (m + 2) + (1 + X) * Phi (m + 2 + ε) (c (m + 2)) := by
      have hh := Phi_mul 1 (m + 2 + ε) (1 + X) (c (m + 2))
      rw [Phi_one_add_X, show 1 + (m + 2 + ε) = m + 3 + ε by omega] at hh
      exact hh
    have p2 : Phi (m + 3 + ε) (X * c (m + 1))
        = (X + X ^ 2) * c (m + 1) + X * Phi (m + 1 + ε) (c (m + 1)) := by
      have hh := Phi_mul 2 (m + 1 + ε) X (c (m + 1))
      rw [Phi_X, show 2 + (m + 1 + ε) = m + 3 + ε by omega] at hh
      exact hh
    show c (m + 4) + (1 + X) * c (m + 3) + X * c (m + 2)
      = Phi (m + 1 + (ε + 2)) (c (m + 3) + (1 + X) * c (m + 2) + X * c (m + 1))
        + ((m : ℝ) + 1) • (X * (c (m + 2) + (1 + X) * c (m + 1) + X * c m))
    rw [show m + 1 + (ε + 2) = m + 3 + ε by omega, Phi_add, Phi_add, p1, p2,
      smul_natCast_add_one]
    push_cast at h4 h3
    linear_combination h4 + (1 + X) * h3 + X * h2
  mu_nonneg := fun m => by
    show (0 : ℝ) ≤ (m : ℝ) + 1
    positivity

/-- The `k`-fold lift of a family. -/
noncomputable def liftN : ℕ → (ℕ → ℝ[X]) → ℕ → ℝ[X]
  | 0, c => c
  | (k + 1), c => lift (liftN k c)

theorem der_derRec : DerRec der 0 (fun m => (m : ℝ) + 1) where
  su0 := symUnimodal_one
  rat0 := rat_one
  base := by rw [der_one, der_zero, Phi_one_poly]; simp
  step := fun m => der_succ m
  mu_nonneg := fun m => by
    show (0 : ℝ) ≤ (m : ℝ) + 1
    positivity

theorem liftN_derRec (k : ℕ) : DerRec (liftN k der) (2 * k) (fun m => (m : ℝ) + 1) := by
  induction k with
  | zero => exact der_derRec
  | succ k ih => exact ih.lift

theorem liftN_su (k m : ℕ) : SymUnimodal (liftN k der m) (m + 2 * k) := (liftN_derRec k).su m

/-- From the first lift on, all members have positive mass. -/
theorem liftN_mass_pos (k : ℕ) : ∀ m, 0 < mass (liftN (k + 1) der m) (m + 2 * (k + 1)) := by
  induction k with
  | zero =>
    intro m
    have e := mass_lift (c := der) (ε := 0) (fun j => der_su j) m
    have h2 : 0 < mass (der (m + 2)) (m + 2 + 0) := by
      show 0 < mass (der (m + 2)) (m + 2)
      rw [der_mass]; exact_mod_cast numDerangements_pos' m
    have h1 : 0 ≤ mass (der (m + 1)) (m + 1 + 0) := (der_su (m + 1)).adm.mass_nonneg
    have h0 : 0 ≤ mass (der m) (m + 0) := (der_su m).adm.mass_nonneg
    show 0 < mass (lift der m) (m + (0 + 2))
    rw [e]; linarith
  | succ k ih =>
    intro m
    have e := mass_lift (c := liftN (k + 1) der) (ε := 2 * (k + 1)) (liftN_su (k + 1)) m
    have h2 := ih (m + 2)
    have h1 := (ih (m + 1)).le
    have h0 := (ih m).le
    show 0 < mass (lift (liftN (k + 1) der) m) (m + (2 * (k + 1) + 2))
    rw [e]; linarith

theorem liftN_zero_mass_pos (k : ℕ) : 0 < mass (liftN k der 0) (0 + 2 * k) := by
  cases k with
  | zero =>
    have e : mass (der 0) 0 = 1 := by rw [der_zero]; simp [mass]
    show 0 < mass (der 0) 0
    rw [e]; norm_num
  | succ k => exact liftN_mass_pos k 0

theorem liftN_pchain (k : ℕ) : PChain (liftN k der) (2 * k) := by
  cases k with
  | zero => exact fun N i j hij hj => Oat_chain N i j hij hj
  | succ k => exact (liftN_derRec (k + 1)).pchain_of_pos (liftN_mass_pos k)

/-! ### The mixed coefficients -/

/-- `2^k E_{n+2k,k}`: `lineAug 0 n = G_n` and
`lineAug (k+1) n = lineAug k (n+2) - (1 + X) lineAug k (n+1) + X lineAug k n`. -/
noncomputable def lineAug : ℕ → ℕ → ℝ[X]
  | 0, n => binEul n
  | (k + 1), n => lineAug k (n + 2) - (1 + X) * lineAug k (n + 1) + X * lineAug k n

theorem lineAug_zero (n : ℕ) : lineAug 0 n = binEul n := rfl

theorem lineAug_succ (k n : ℕ) :
    lineAug (k + 1) n = lineAug k (n + 2) - (1 + X) * lineAug k (n + 1) + X * lineAug k n :=
  rfl

/-- The first mixed coefficient is the polynomial `2 E_r` of the rank-three core. -/
theorem lineAug_one (n : ℕ) : lineAug 1 n = E2 n := rfl

/-- **`2^k E_{n+2k,k}` is the binomial transform of the `k`-fold lift of the derangement
polynomials.** -/
theorem lineAug_eq_Bt (k : ℕ) : ∀ n, lineAug k n = Bt (liftN k der) n := by
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    rw [lineAug_succ, ih, ih, ih]
    exact (Bt_lift (liftN k der) n).symm

theorem lineAug_vanish (k n : ℕ) : ∀ j, n + 2 * k < j → (lineAug k n).coeff j = 0 := by
  rw [lineAug_eq_Bt]
  exact Bt_vanish (liftN k der) (2 * k) (fun m => (liftN_su k m).vanish) n

theorem lineAug_mass_pos (k n : ℕ) : 0 < mass (lineAug k n) (n + 2 * k) := by
  rw [lineAug_eq_Bt]
  exact mass_Bt_pos (liftN_su k) n 0 (Nat.zero_le n) (liftN_zero_mass_pos k)

/-- **`E_{r,k+1}` is at least as concentrated as `E_{r,k}`** (`r = n + 2 k + 2`). -/
theorem lineAug_step (k n : ℕ) :
    Narrower (lineAug (k + 1) n) (lineAug k (n + 2)) (n + 2 + 2 * k) := by
  rw [lineAug_eq_Bt, lineAug_eq_Bt]
  exact Bt_lift_narrower (liftN k der) (2 * k) (liftN_su k) (liftN_pchain k) n

/-- `E_{r,k}` is at least as concentrated as `(1 + X) E_{r-1,k}`. -/
theorem lineAug_fwd (k n : ℕ) :
    Narrower (lineAug k (n + 1)) ((1 + X) * lineAug k n) (n + 1 + 2 * k) := by
  rw [lineAug_eq_Bt, lineAug_eq_Bt]
  exact Bt_fwd (liftN k der) (2 * k) (liftN_pchain k) n

/-- The mixed coefficient `E_{r,k}` of the augmented expansion for sums of lines
(`2 k ≤ r`). -/
noncomputable def Eline (r k : ℕ) : ℝ[X] := (1 / 2 : ℝ) ^ k • lineAug k (r - 2 * k)

theorem Eline_zero (r : ℕ) : Eline r 0 = binEul r := by
  unfold Eline
  simp [lineAug_zero]

/-- The rank-shift recurrence `2 E_{r,k+1} = E_{r,k} - (1 + X) E_{r-1,k} + X E_{r-2,k}`. -/
theorem Eline_succ (r k : ℕ) (h : 2 * (k + 1) ≤ r) :
    (2 : ℝ) • Eline r (k + 1) = Eline r k - (1 + X) * Eline (r - 1) k + X * Eline (r - 2) k := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 * (k + 1) := ⟨r - 2 * (k + 1), by omega⟩
  have e : (2 : ℝ) * (1 / 2) ^ (k + 1) = (1 / 2) ^ k := by rw [pow_succ]; ring
  unfold Eline
  rw [show n + 2 * (k + 1) - 2 * (k + 1) = n by omega,
    show n + 2 * (k + 1) - 2 * k = n + 2 by omega,
    show n + 2 * (k + 1) - 1 - 2 * k = n + 1 by omega,
    show n + 2 * (k + 1) - 2 - 2 * k = n by omega,
    lineAug_succ, smul_smul, e, mul_smul_comm, mul_smul_comm, ← smul_sub, ← smul_add]

/-- **The mixed coefficients become more concentrated with the number of lines.** -/
theorem Eline_chain (r i j : ℕ) (hij : i ≤ j) (hj : 2 * j ≤ r) :
    Narrower (Eline r j) (Eline r i) r := by
  have hpos : ∀ s, 0 ≤ s → s ≤ j → 0 < mass (lineAug s (r - 2 * s)) r := by
    intro s _ hs
    have h := lineAug_mass_pos s (r - 2 * s)
    rwa [show r - 2 * s + 2 * s = r by omega] at h
  have hstep : ∀ s, 0 ≤ s → s + 1 ≤ j →
      Narrower (lineAug (s + 1) (r - 2 * (s + 1))) (lineAug s (r - 2 * s)) r := by
    intro s _ hs
    have h := lineAug_step s (r - 2 * (s + 1))
    refine h.of_eq rfl ?_ (by omega)
    congr 1
    omega
  have key : Narrower (lineAug j (r - 2 * j)) (lineAug i (r - 2 * i)) r :=
    chain_of_steps (fun s => lineAug s (r - 2 * s)) r 0 j hpos hstep i j (Nat.zero_le i) hij
      (le_refl j)
  unfold Eline
  exact Narrower.smul_left _ (by positivity) (Narrower.smul_right _ (by positivity) key)

/-! ### The statements -/

/-- **Sums of lines, augmented Chow polynomial.**  For `2 b ≤ r` and weights `e_k ≥ 0`, the
polynomial `∑_{k ≤ b} e_k E_{r,k}` is at least as concentrated as the binomial Eulerian
polynomial `G_r`. -/
theorem lines_tail_augmented (r b : ℕ) (hb : 2 * b ≤ r) (e : ℕ → ℝ) (he : ∀ k, 0 ≤ e k) :
    Narrower (∑ k ∈ range (b + 1), e k • Eline r k) (binEul r) r := by
  refine Narrower.sum _ _ _ _ fun k hk => ?_
  have hk' : k ≤ b := by have := mem_range.mp hk; omega
  have h := Eline_chain r 0 k (Nat.zero_le k) (by omega)
  rw [Eline_zero] at h
  exact Narrower.smul_left _ (he k) h

/-- The same with the binomial Eulerian polynomial in its usual form `1 + ∑ C(r, s) X A_s`. -/
theorem lines_tail_augmented_ref (r b : ℕ) (hb : 2 * b ≤ r) (e : ℕ → ℝ) (he : ∀ k, 0 ≤ e k) :
    Narrower (∑ k ∈ range (b + 1), e k • Eline r k) (refAug r) r := by
  rw [← binEul_eq_refAug]
  exact lines_tail_augmented r b hb e he

/-- **Comparison of two sums of lines of the same rank, augmented Chow polynomial.**  If the
weights `e'` are tilted towards larger `k` compared with `e` (likelihood-ratio order), then
`∑ e'_k E_{r,k}` is at least as concentrated as `∑ e_k E_{r,k}`. -/
theorem lines_compare_augmented (r b : ℕ) (hb : 2 * b ≤ r) (e e' : ℕ → ℝ)
    (hw : ∀ i j, i ≤ j → j ≤ b → e' i * e j ≤ e' j * e i) :
    Narrower (∑ k ∈ range (b + 1), e' k • Eline r k) (∑ k ∈ range (b + 1), e k • Eline r k) r :=
  mixture_narrower (fun k => Eline r k) r b
    (fun i j hij hj => Eline_chain r i j hij (by omega)) e e' hw

end ChowTail

#print axioms ChowTail.DerRec.lift
#print axioms ChowTail.lineAug_eq_Bt
#print axioms ChowTail.lineAug_step
#print axioms ChowTail.Eline_succ
#print axioms ChowTail.Eline_chain
#print axioms ChowTail.lines_tail_augmented
#print axioms ChowTail.lines_tail_augmented_ref
#print axioms ChowTail.lines_compare_augmented
