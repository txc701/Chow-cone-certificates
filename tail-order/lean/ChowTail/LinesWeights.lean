import Mathlib
import ChowTail.LinesOrd

/-!
# Sums of lines: the weights

For `M = (⊕_{i ≤ b} U_{2, 2 + a_i}) ⊕ B_{r - 2b}` the augmented and the ordinary Chow
polynomial are `∑_k e_k(a) E_{r,k}` and `∑_k e_k(a) D_{r,k}`, where `e_k(a)` is the `k`-th
elementary symmetric function of the excesses `a_1, …, a_b` (expansion outside Lean).
`LinesAug` and `LinesOrd` compare such sums for two weight sequences in likelihood-ratio
order.  This file supplies the weights and the resulting comparisons.

* `ew l k`: the `k`-th elementary symmetric function of the list `l`, built by adjoining one
  variable at a time (`ext1`); `ew_eq_esymm` identifies it with `Multiset.esymm`, and
  `ew_perm` shows that it does not depend on the order of the list.
* `TP2`: nonnegative sequences with `u_i u_{j+1} ≤ u_{i+1} u_j` for `i ≤ j`.  The weights of a
  list of nonnegative numbers are of this kind (`ew_tp2`).
* `ext1_lr`: raising one variable tilts the weights towards larger `k`.
* `ext2_lr`: replacing two variables by two with the same sum and a larger product tilts the
  weights towards larger `k`.
* `ew_lr_sum`: the weights of a list are tilted towards larger `k` compared with those of the
  one-element list holding its sum.
* `ChainFam P D b`: what is used of the families `E_{r,k}` and `X D_{r,k}`; `mixL P b l` is
  the mixture `∑_{k ≤ b} e_k(l) P_k`.
* `sumLinesAug r l = ∑_k e_k(l) E_{r,k}` and `sumLinesOrd r l = X ∑_k e_k(l) D_{r,k}`, with,
  for each of the two:
  - `_tail`: at least as concentrated as the Boolean reference polynomial;
  - `_monotone`: raising the excess of one line gives a more concentrated polynomial;
  - `_balance`: moving excess between two lines so that the sum is kept and the product grows
    gives a more concentrated polynomial;
  - `_one_line`: every configuration is at least as concentrated as the one with all the
    excess on a single line;
  - `_balanced`: among configurations of natural numbers with the same number of lines and
    the same total excess, a balanced one (entries differing by at most one) is at least as
    concentrated as every other.

"At least as concentrated" is the relation `Narrower`.  No strictness is claimed.
-/

open Finset Polynomial

namespace ChowTail

/-! ### Adjoining one variable -/

/-- The elementary symmetric values after adjoining one more variable `a`:
`e_k(a, x) = e_k(x) + a e_{k-1}(x)`. -/
noncomputable def ext1 (a : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | (k + 1) => u (k + 1) + a * u k

theorem ext1_zero (a : ℝ) (u : ℕ → ℝ) : ext1 a u 0 = u 0 := rfl

theorem ext1_succ (a : ℝ) (u : ℕ → ℝ) (k : ℕ) : ext1 a u (k + 1) = u (k + 1) + a * u k := rfl

theorem ext1_zero_left (u : ℕ → ℝ) : ext1 0 u = u := by
  funext k
  cases k with
  | zero => rfl
  | succ k => rw [ext1_succ, zero_mul, add_zero]

/-- A nonnegative sequence whose consecutive ratios decrease: `u_i u_{j+1} ≤ u_{i+1} u_j` for
`i ≤ j` (a Pólya frequency sequence of order two). -/
structure TP2 (u : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ u k
  tp : ∀ i j, i ≤ j → u i * u (j + 1) ≤ u (i + 1) * u j

theorem TP2.two_step {u : ℕ → ℝ} (h : TP2 u) (i j : ℕ) (hij : i ≤ j) :
    u i * u (j + 1 + 1) ≤ u (i + 1 + 1) * u j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_of_eq (mul_comm _ _)
  · exact (h.tp i (j + 1) (by omega)).trans (h.tp (i + 1) j (by omega))

/-- Adjoining a nonnegative variable preserves `TP2`. -/
theorem tp2_ext1 {u : ℕ → ℝ} (h : TP2 u) {a : ℝ} (ha : 0 ≤ a) : TP2 (ext1 a u) where
  nonneg := fun k => by
    cases k with
    | zero => exact h.nonneg 0
    | succ k =>
      show 0 ≤ u (k + 1) + a * u k
      exact add_nonneg (h.nonneg _) (mul_nonneg ha (h.nonneg _))
  tp := fun i j hij => by
    cases i with
    | zero =>
      cases j with
      | zero => exact le_of_eq (mul_comm _ _)
      | succ j =>
        show u 0 * (u (j + 1 + 1) + a * u (j + 1)) ≤ (u 1 + a * u 0) * (u (j + 1) + a * u j)
        have h1 : u 0 * u (j + 1 + 1) ≤ u 1 * u (j + 1) := h.tp 0 (j + 1) (Nat.zero_le _)
        have n0 := h.nonneg 0
        have n1 := h.nonneg 1
        have nj := h.nonneg j
        nlinarith [mul_nonneg ha (mul_nonneg n1 nj),
          mul_nonneg (mul_nonneg ha ha) (mul_nonneg n0 nj)]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have hij' : i ≤ j := by omega
        show (u (i + 1) + a * u i) * (u (j + 1 + 1) + a * u (j + 1))
            ≤ (u (i + 1 + 1) + a * u (i + 1)) * (u (j + 1) + a * u j)
        have h1 := h.tp (i + 1) (j + 1) (by omega)
        have h2 := h.two_step i j hij'
        have h3 := h.tp i j hij'
        nlinarith [mul_nonneg ha (sub_nonneg.mpr h2),
          mul_nonneg (mul_nonneg ha ha) (sub_nonneg.mpr h3)]

/-- Raising the adjoined variable tilts the sequence towards larger indices. -/
theorem ext1_lr {u : ℕ → ℝ} (h : TP2 u) {a a' : ℝ} (haa : a ≤ a') (i j : ℕ) (hij : i ≤ j) :
    ext1 a' u i * ext1 a u j ≤ ext1 a' u j * ext1 a u i := by
  cases i with
  | zero =>
    cases j with
    | zero => exact le_refl _
    | succ j =>
      show u 0 * (u (j + 1) + a * u j) ≤ (u (j + 1) + a' * u j) * u 0
      nlinarith [mul_nonneg (sub_nonneg.mpr haa) (mul_nonneg (h.nonneg j) (h.nonneg 0))]
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      show (u (i + 1) + a' * u i) * (u (j + 1) + a * u j)
          ≤ (u (j + 1) + a' * u j) * (u (i + 1) + a * u i)
      have h3 := h.tp i j (by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr haa) (sub_nonneg.mpr h3)]

/-! ### Adjoining two variables -/

/-- The elementary symmetric values after adjoining two variables with sum `s` and product
`p`: `e_k(a, c, x) = e_k(x) + s e_{k-1}(x) + p e_{k-2}(x)`. -/
noncomputable def ext2 (s p : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | 1 => u 1 + s * u 0
  | (k + 2) => u (k + 2) + s * u (k + 1) + p * u k

theorem ext1_ext1 (a c : ℝ) (u : ℕ → ℝ) : ext1 a (ext1 c u) = ext2 (a + c) (a * c) u := by
  funext k
  match k with
  | 0 => rfl
  | 1 =>
    show u 1 + c * u 0 + a * u 0 = u 1 + (a + c) * u 0
    ring
  | (k + 2) =>
    show u (k + 2) + c * u (k + 1) + a * (u (k + 1) + c * u k)
        = u (k + 2) + (a + c) * u (k + 1) + a * c * u k
    ring

theorem ext1_comm (a c : ℝ) (u : ℕ → ℝ) : ext1 a (ext1 c u) = ext1 c (ext1 a u) := by
  rw [ext1_ext1, ext1_ext1, add_comm c a, mul_comm c a]

/-- With the sum fixed and nonnegative, raising the product of the two adjoined variables
tilts the sequence towards larger indices. -/
theorem ext2_lr {u : ℕ → ℝ} (h : TP2 u) {s p p' : ℝ} (hs : 0 ≤ s) (hp : p ≤ p') (i j : ℕ)
    (hij : i ≤ j) : ext2 s p' u i * ext2 s p u j ≤ ext2 s p' u j * ext2 s p u i := by
  have hd := sub_nonneg.mpr hp
  match i, j, hij with
  | 0, 0, _ => exact le_refl _
  | 0, 1, _ =>
    show u 0 * (u 1 + s * u 0) ≤ (u 1 + s * u 0) * u 0
    exact le_of_eq (mul_comm _ _)
  | 0, (j + 2), _ =>
    show u 0 * (u (j + 2) + s * u (j + 1) + p * u j)
        ≤ (u (j + 2) + s * u (j + 1) + p' * u j) * u 0
    nlinarith [mul_nonneg hd (mul_nonneg (h.nonneg j) (h.nonneg 0))]
  | 1, 0, hij => omega
  | 1, 1, _ => exact le_refl _
  | 1, (j + 2), _ =>
    show (u 1 + s * u 0) * (u (j + 2) + s * u (j + 1) + p * u j)
        ≤ (u (j + 2) + s * u (j + 1) + p' * u j) * (u 1 + s * u 0)
    have hw : 0 ≤ u 1 + s * u 0 := add_nonneg (h.nonneg 1) (mul_nonneg hs (h.nonneg 0))
    nlinarith [mul_nonneg hd (mul_nonneg (h.nonneg j) hw)]
  | (i + 2), 0, hij => omega
  | (i + 2), 1, hij => omega
  | (i + 2), (j + 2), hij =>
    have hij' : i ≤ j := by omega
    show (u (i + 2) + s * u (i + 1) + p' * u i) * (u (j + 2) + s * u (j + 1) + p * u j)
        ≤ (u (j + 2) + s * u (j + 1) + p' * u j) * (u (i + 2) + s * u (i + 1) + p * u i)
    have h2 : u i * u (j + 2) ≤ u (i + 2) * u j := h.two_step i j hij'
    have h3 := h.tp i j hij'
    nlinarith [mul_nonneg hd (sub_nonneg.mpr h2),
      mul_nonneg hd (mul_nonneg hs (sub_nonneg.mpr h3))]

/-! ### The weights of a list -/

/-- The elementary symmetric functions `e_0, e_1, …` of the entries of a list. -/
noncomputable def ew : List ℝ → ℕ → ℝ
  | [] => fun k => if k = 0 then 1 else 0
  | (a :: l) => ext1 a (ew l)

theorem ew_nil (k : ℕ) : ew [] k = if k = 0 then 1 else 0 := rfl

theorem ew_cons (a : ℝ) (l : List ℝ) : ew (a :: l) = ext1 a (ew l) := rfl

theorem ew_zero (l : List ℝ) : ew l 0 = 1 := by
  induction l with
  | nil => simp [ew_nil]
  | cons a l ih => exact ih

theorem ew_one (l : List ℝ) : ew l 1 = l.sum := by
  induction l with
  | nil => simp [ew_nil]
  | cons a l ih =>
    show ew l 1 + a * ew l 0 = (a :: l).sum
    rw [ih, ew_zero, List.sum_cons]
    ring

/-- `e_k` vanishes beyond the number of variables. -/
theorem ew_vanish (l : List ℝ) : ∀ k, l.length < k → ew l k = 0 := by
  induction l with
  | nil =>
    intro k hk
    have hk0 : k ≠ 0 := by
      have : 0 < k := hk
      omega
    rw [ew_nil, if_neg hk0]
  | cons a l ih =>
    intro k hk
    cases k with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ k =>
      have hk' : l.length < k := by
        have : l.length + 1 < k + 1 := hk
        omega
      show ew l (k + 1) + a * ew l k = 0
      rw [ih (k + 1) (by omega), ih k hk', mul_zero, add_zero]

theorem ew_zero_cons (l : List ℝ) : ew (0 :: l) = ew l := ext1_zero_left (ew l)

/-- The weights do not depend on the order of the list. -/
theorem ew_perm {l l' : List ℝ} (h : l.Perm l') : ew l = ew l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [ew_cons, ew_cons, ih]
  | swap x y l => exact ext1_comm y x (ew l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem tp2_ew_nil : TP2 (ew []) where
  nonneg := fun k => by
    rw [ew_nil]
    split_ifs <;> norm_num
  tp := fun i j _ => by
    rw [ew_nil (j + 1), ew_nil (i + 1), if_neg (Nat.succ_ne_zero j), if_neg (Nat.succ_ne_zero i),
      mul_zero, zero_mul]

/-- The elementary symmetric functions of nonnegative numbers form a `TP2` sequence. -/
theorem ew_tp2 (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) : TP2 (ew l) := by
  induction l with
  | nil => exact tp2_ew_nil
  | cons a l ih =>
    rw [ew_cons]
    exact tp2_ext1 (ih fun x hx => hl x (List.mem_cons.mpr (Or.inr hx)))
      (hl a (List.mem_cons.mpr (Or.inl rfl)))

theorem ew_nonneg (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) (k : ℕ) : 0 ≤ ew l k :=
  (ew_tp2 l hl).nonneg k

/-- `ew` is the elementary symmetric function of Mathlib. -/
theorem ew_eq_esymm (l : List ℝ) : ∀ k, ew l k = (l : Multiset ℝ).esymm k := by
  induction l with
  | nil =>
    intro k
    cases k with
    | zero => simp [ew_nil, Multiset.esymm]
    | succ k => simp [ew_nil, Multiset.esymm]
  | cons a l ih =>
    intro k
    cases k with
    | zero =>
      show ew l 0 = _
      rw [ew_zero]
      simp [Multiset.esymm]
    | succ k =>
      show ew l (k + 1) + a * ew l k = _
      rw [ih (k + 1), ih k, ← Multiset.cons_coe]
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.map_map]
      congr 1
      rw [← Multiset.sum_map_mul_left]
      congr 1
      refine Multiset.map_congr rfl fun t _ => ?_
      simp

/-- The weights of a list are tilted towards larger indices compared with the weights of the
one-element list holding its sum. -/
theorem ew_lr_sum (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) (i j : ℕ) (hij : i ≤ j) :
    ew l i * ew [l.sum] j ≤ ew l j * ew [l.sum] i := by
  have hA : 0 ≤ l.sum := List.sum_nonneg hl
  have h1 := ew_nonneg l hl
  have h2 := ew_nonneg [l.sum] (by
    intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]
    exact hA)
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · match j, hlt with
    | 0, hlt => exact absurd hlt (Nat.not_lt_zero _)
    | 1, hlt =>
      have hi : i = 0 := by omega
      subst hi
      simp [ew_zero, ew_one]
    | (j + 2), _ =>
      rw [ew_vanish [l.sum] (j + 2) (by
        show 1 < j + 2
        omega), mul_zero]
      exact mul_nonneg (h1 _) (h2 _)

/-! ### Mixtures over a chain -/

/-- What is used of the families `E_{r,k}` and `X D_{r,k}`: a chain in the tail order up to
index `b`, with nonnegative masses and a first member of positive mass. -/
structure ChainFam (P : ℕ → ℝ[X]) (D b : ℕ) : Prop where
  chain : ∀ i j, i ≤ j → j ≤ b → Narrower (P j) (P i) D
  mass_nonneg : ∀ k, k ≤ b → 0 ≤ mass (P k) D
  mass_pos : 0 < mass (P 0) D

/-- The mixture `∑_{k ≤ b} e_k(l) P_k`. -/
noncomputable def mixL (P : ℕ → ℝ[X]) (b : ℕ) (l : List ℝ) : ℝ[X] :=
  ∑ k ∈ range (b + 1), ew l k • P k

theorem mixL_perm (P : ℕ → ℝ[X]) (b : ℕ) {l l' : List ℝ} (h : l.Perm l') :
    mixL P b l = mixL P b l' := by
  unfold mixL
  rw [ew_perm h]

theorem mixL_zero_cons (P : ℕ → ℝ[X]) (b : ℕ) (l : List ℝ) : mixL P b (0 :: l) = mixL P b l := by
  unfold mixL
  rw [ew_zero_cons]

/-- Terms beyond the length of the list vanish. -/
theorem mixL_eq_of_le (P : ℕ → ℝ[X]) (l : List ℝ) (b : ℕ) (hb : l.length ≤ b) :
    mixL P b l = mixL P l.length l := by
  unfold mixL
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · rw [mem_range] at hk ⊢
    omega
  · rw [mem_range] at hk
    rw [ew_vanish l k (by omega), zero_smul]

variable {P : ℕ → ℝ[X]} {D b : ℕ}

theorem ChainFam.mass_mixL_pos (hF : ChainFam P D b) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) :
    0 < mass (mixL P b l) D := by
  unfold mixL
  rw [mass_sum]
  refine Finset.sum_pos' (fun k hk => ?_) ⟨0, mem_range.mpr (Nat.succ_pos b), ?_⟩
  · rw [mass_smul]
    exact mul_nonneg (ew_nonneg l hl k)
      (hF.mass_nonneg k (by
        have := mem_range.mp hk
        omega))
  · rw [mass_smul, ew_zero, one_mul]
    exact hF.mass_pos

/-- Every mixture with nonnegative weights is at least as concentrated as the first member. -/
theorem ChainFam.tail (hF : ChainFam P D b) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) :
    Narrower (mixL P b l) (P 0) D := by
  unfold mixL
  refine Narrower.sum _ _ _ _ fun k hk => ?_
  have hk' : k ≤ b := by
    have := mem_range.mp hk
    omega
  exact Narrower.smul_left _ (ew_nonneg l hl k) (hF.chain 0 k (Nat.zero_le k) hk')

/-- Raising one entry gives a more concentrated mixture. -/
theorem ChainFam.monotone (hF : ChainFam P D b) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) {a a' : ℝ}
    (haa : a ≤ a') : Narrower (mixL P b (a' :: l)) (mixL P b (a :: l)) D :=
  mixture_narrower P D b hF.chain (ew (a :: l)) (ew (a' :: l))
    (fun i j hij _ => ext1_lr (ew_tp2 l hl) haa i j hij)

/-- Replacing two entries by two with the same sum and a larger product gives a more
concentrated mixture. -/
theorem ChainFam.balance (hF : ChainFam P D b) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x)
    {a c a' c' : ℝ} (hsum : a + c = a' + c') (hs : 0 ≤ a + c) (hprod : a * c ≤ a' * c') :
    Narrower (mixL P b (a' :: c' :: l)) (mixL P b (a :: c :: l)) D := by
  have e1 : ew (a :: c :: l) = ext2 (a + c) (a * c) (ew l) := ext1_ext1 a c (ew l)
  have e2 : ew (a' :: c' :: l) = ext2 (a + c) (a' * c') (ew l) := by
    rw [hsum]
    exact ext1_ext1 a' c' (ew l)
  unfold mixL
  rw [e1, e2]
  exact mixture_narrower P D b hF.chain _ _
    (fun i j hij _ => ext2_lr (ew_tp2 l hl) hs hprod i j hij)

/-- Every mixture is at least as concentrated as the one whose list is the single entry
`l.sum`. -/
theorem ChainFam.merge (hF : ChainFam P D b) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) :
    Narrower (mixL P b l) (mixL P b [l.sum]) D :=
  mixture_narrower P D b hF.chain (ew [l.sum]) (ew l)
    (fun i j hij _ => ew_lr_sum l hl i j hij)

/-! ### Balanced configurations of natural numbers -/

/-- A list of natural numbers whose entries differ by at most one. -/
def Balanced (l : List ℕ) : Prop := ∀ x ∈ l, ∀ y ∈ l, x ≤ y + 1

/-- The list of real numbers of a list of natural numbers. -/
noncomputable def castL (l : List ℕ) : List ℝ := l.map fun x : ℕ => (x : ℝ)

theorem castL_cons (x : ℕ) (l : List ℕ) : castL (x :: l) = (x : ℝ) :: castL l := rfl

theorem castL_length (l : List ℕ) : (castL l).length = l.length := by
  unfold castL
  rw [List.length_map]

theorem castL_nonneg (l : List ℕ) : ∀ x ∈ castL l, 0 ≤ x := by
  intro x hx
  unfold castL at hx
  rw [List.mem_map] at hx
  obtain ⟨n, _, rfl⟩ := hx
  exact Nat.cast_nonneg n

theorem castL_perm {l l' : List ℕ} (h : l.Perm l') : (castL l).Perm (castL l') := h.map _

/-- Sum of the squares of the entries: it drops under a balancing transfer. -/
def sqsum (l : List ℕ) : ℕ := (l.map fun x => x ^ 2).sum

theorem sqsum_cons (x : ℕ) (l : List ℕ) : sqsum (x :: l) = x ^ 2 + sqsum l := by
  unfold sqsum
  rw [List.map_cons, List.sum_cons]

theorem sqsum_perm {l l' : List ℕ} (h : l.Perm l') : sqsum l = sqsum l' := by
  unfold sqsum
  exact (h.map _).sum_eq

theorem Balanced.erase {l : List ℕ} (h : Balanced l) (a : ℕ) : Balanced (l.erase a) :=
  fun x hx y hy => h x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy)

/-- From any configuration a balanced one with the same length and sum is reached by
balancing transfers, and it gives a more concentrated mixture. -/
theorem ChainFam.exists_balanced (hF : ChainFam P D b) :
    ∀ n : ℕ, ∀ l : List ℕ, sqsum l = n → ∃ β : List ℕ, Balanced β ∧ β.length = l.length ∧
      β.sum = l.sum ∧ Narrower (mixL P b (castL β)) (mixL P b (castL l)) D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn
    by_cases hbal : Balanced l
    · exact ⟨l, hbal, rfl, rfl, Narrower.refl _ _⟩
    · unfold Balanced at hbal
      push Not at hbal
      obtain ⟨x, hx, y, hy, hxy⟩ := hbal
      have hne : y ≠ x := by omega
      have hp1 : l.Perm (x :: l.erase x) := List.perm_cons_erase hx
      have hy' : y ∈ l.erase x := (List.mem_erase_of_ne hne).mpr hy
      have hp2 : (l.erase x).Perm (y :: (l.erase x).erase y) := List.perm_cons_erase hy'
      have hp : l.Perm (x :: y :: (l.erase x).erase y) := hp1.trans (hp2.cons x)
      generalize (l.erase x).erase y = l'' at hp
      obtain ⟨d, rfl⟩ : ∃ d, x = y + 2 + d := ⟨x - (y + 2), by omega⟩
      have e0 : sqsum l = (y + 2 + d) ^ 2 + (y ^ 2 + sqsum l'') := by
        rw [sqsum_perm hp, sqsum_cons, sqsum_cons]
      have e1 : sqsum ((y + 1 + d) :: (y + 1) :: l'')
          = (y + 1 + d) ^ 2 + ((y + 1) ^ 2 + sqsum l'') := by
        rw [sqsum_cons, sqsum_cons]
      have hsq : sqsum ((y + 1 + d) :: (y + 1) :: l'') < n := by
        rw [← hn, e0, e1]
        nlinarith [Nat.zero_le d]
      obtain ⟨β, hβ, hlen, hsum, hnar⟩ := ih _ hsq ((y + 1 + d) :: (y + 1) :: l'') rfl
      refine ⟨β, hβ, ?_, ?_, ?_⟩
      · rw [hlen, hp.length_eq]
        simp
      · rw [hsum, hp.sum_eq]
        simp only [List.sum_cons]
        omega
      · have h1 : Narrower (mixL P b (castL ((y + 1 + d) :: (y + 1) :: l'')))
            (mixL P b (castL l)) D := by
          rw [mixL_perm P b (castL_perm hp)]
          show Narrower
            (mixL P b (((y + 1 + d : ℕ) : ℝ) :: ((y + 1 : ℕ) : ℝ) :: castL l''))
            (mixL P b (((y + 2 + d : ℕ) : ℝ) :: ((y : ℕ) : ℝ) :: castL l'')) D
          refine hF.balance (castL l'') (castL_nonneg l'') ?_ ?_ ?_
          · push_cast
            ring
          · positivity
          · push_cast
            nlinarith [Nat.cast_nonneg (α := ℝ) d]
        exact Narrower.trans (hF.mass_mixL_pos _ (castL_nonneg _))
          (hF.mass_mixL_pos _ (castL_nonneg _)).le (hF.mass_mixL_pos _ (castL_nonneg _)).le
          hnar h1

/-! ### Balanced lists with the same length and sum agree up to order -/

theorem length_mul_le_sum (l : List ℕ) (m : ℕ) (h : ∀ x ∈ l, m ≤ x) : l.length * m ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : m ≤ a := h a (List.mem_cons.mpr (Or.inl rfl))
    have h2 := ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    rw [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem sum_le_length_mul (l : List ℕ) (m : ℕ) (h : ∀ x ∈ l, x ≤ m) : l.sum ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : a ≤ m := h a (List.mem_cons.mpr (Or.inl rfl))
    have h2 := ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    rw [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem exists_min_mem (l : List ℕ) (h : l ≠ []) : ∃ m ∈ l, ∀ x ∈ l, m ≤ x := by
  have hne : l.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l h
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image l.toFinset id hne
  exact ⟨m, List.mem_toFinset.mp hm, fun x hx => hmin x (List.mem_toFinset.mpr hx)⟩

theorem Balanced.sum_bounds {l : List ℕ} (hl : Balanced l) {m : ℕ} (hm : m ∈ l)
    (hmin : ∀ x ∈ l, m ≤ x) : l.length * m ≤ l.sum ∧ l.sum < l.length * (m + 1) := by
  refine ⟨length_mul_le_sum l m hmin, ?_⟩
  have hp := List.perm_cons_erase hm
  have h1 : (l.erase m).sum ≤ (l.erase m).length * (m + 1) :=
    sum_le_length_mul _ _ fun x hx => hl x (List.mem_of_mem_erase hx) m hm
  rw [hp.sum_eq, hp.length_eq, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
  omega

theorem Balanced.min_eq {l β : List ℕ} (hl : Balanced l) (hβ : Balanced β)
    (hlen : l.length = β.length) (hsum : l.sum = β.sum) {m m' : ℕ} (hm : m ∈ l)
    (hmin : ∀ x ∈ l, m ≤ x) (hm' : m' ∈ β) (hmin' : ∀ x ∈ β, m' ≤ x) : m = m' := by
  obtain ⟨a1, a2⟩ := hl.sum_bounds hm hmin
  obtain ⟨b1, b2⟩ := hβ.sum_bounds hm' hmin'
  rw [hlen, hsum] at a1 a2
  have h1 : m < m' + 1 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt a1 b2)
  have h2 : m' < m + 1 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt b1 a2)
  omega

/-- Two balanced lists with the same length and the same sum are permutations of each other. -/
theorem balanced_perm_aux : ∀ (n : ℕ) (l β : List ℕ), l.length = n → β.length = n →
    Balanced l → Balanced β → l.sum = β.sum → l.Perm β := by
  intro n
  induction n with
  | zero =>
    intro l β hl hβ _ _ _
    rw [List.eq_nil_of_length_eq_zero hl, List.eq_nil_of_length_eq_zero hβ]
  | succ n ih =>
    intro l β hl hβ bl bβ hsum
    have hl0 : l ≠ [] := by
      intro h
      rw [h] at hl
      simp at hl
    have hβ0 : β ≠ [] := by
      intro h
      rw [h] at hβ
      simp at hβ
    obtain ⟨m, hm, hmin⟩ := exists_min_mem l hl0
    obtain ⟨m', hm', hmin'⟩ := exists_min_mem β hβ0
    have hmm : m = m' := Balanced.min_eq bl bβ (hl.trans hβ.symm) hsum hm hmin hm' hmin'
    subst hmm
    have p1 := List.perm_cons_erase hm
    have p2 := List.perm_cons_erase hm'
    have len1 : (l.erase m).length = n := by
      have := p1.length_eq
      rw [hl, List.length_cons] at this
      omega
    have len2 : (β.erase m).length = n := by
      have := p2.length_eq
      rw [hβ, List.length_cons] at this
      omega
    have s1 := p1.sum_eq
    have s2 := p2.sum_eq
    rw [List.sum_cons] at s1 s2
    have hs : (l.erase m).sum = (β.erase m).sum := by omega
    exact p1.trans (((ih _ _ len1 len2 (bl.erase m) (bβ.erase m) hs).cons m).trans p2.symm)

theorem balanced_perm {l β : List ℕ} (hl : Balanced l) (hβ : Balanced β)
    (hlen : l.length = β.length) (hsum : l.sum = β.sum) : l.Perm β :=
  balanced_perm_aux β.length l β hlen rfl hl hβ hsum

/-- A balanced configuration gives a mixture at least as concentrated as every configuration
with the same length and the same sum. -/
theorem ChainFam.balanced_narrower (hF : ChainFam P D b) (l β : List ℕ) (hβ : Balanced β)
    (hlen : β.length = l.length) (hsum : β.sum = l.sum) :
    Narrower (mixL P b (castL β)) (mixL P b (castL l)) D := by
  obtain ⟨β', hβ', hlen', hsum', hnar⟩ := hF.exists_balanced (sqsum l) l rfl
  have hperm : β.Perm β' := balanced_perm hβ hβ' (hlen.trans hlen'.symm) (hsum.trans hsum'.symm)
  rw [mixL_perm P b (castL_perm hperm)]
  exact hnar

/-! ### The two families -/

theorem Eline_mass_pos (r k : ℕ) (hk : 2 * k ≤ r) : 0 < mass (Eline r k) r := by
  unfold Eline
  rw [mass_smul]
  have h := lineAug_mass_pos k (r - 2 * k)
  rw [show r - 2 * k + 2 * k = r by omega] at h
  exact mul_pos (by positivity) h

theorem Eline_chainFam (r b : ℕ) (hb : 2 * b ≤ r) : ChainFam (fun k => Eline r k) r b where
  chain := fun i j hij hj => Eline_chain r i j hij (by omega)
  mass_nonneg := fun k hk => (Eline_mass_pos r k (by omega)).le
  mass_pos := Eline_mass_pos r 0 (by omega)

theorem XDline_mass_nonneg (r k : ℕ) (hr : 1 ≤ r) (hk : 2 * k ≤ r) :
    0 ≤ mass (XDline r k) (r + 1) := by
  unfold XDline
  rw [mass_smul]
  have h := lineOrd_mass_nonneg k (r - 1 - k)
  rw [show r - 1 - k + k + 2 = r + 1 by omega] at h
  exact mul_nonneg (by positivity) h

theorem XDline_mass_pos_zero (r : ℕ) (hr : 1 ≤ r) : 0 < mass (XDline r 0) (r + 1) := by
  unfold XDline
  rw [mass_smul]
  have h := lineOrd_mass_pos 0 (r - 1 - 0) (Or.inl (by omega))
  rw [show r - 1 - 0 + 0 + 2 = r + 1 by omega] at h
  exact mul_pos (by positivity) h

theorem XDline_chainFam (r b : ℕ) (hr : 1 ≤ r) (hb : 2 * b ≤ r) :
    ChainFam (fun k => XDline r k) (r + 1) b where
  chain := fun i j hij hj => XDline_chain r i j hr hij (by omega)
  mass_nonneg := fun k hk => XDline_mass_nonneg r k hr (by omega)
  mass_pos := XDline_mass_pos_zero r hr

/-! ### Sums of lines, augmented Chow polynomial -/

/-- `∑_k e_k(a) E_{r,k}`, summed over all `k` up to the number of lines: the augmented Chow
polynomial of the direct sum of the lines with excesses `a` and a Boolean matroid, of total
rank `r` (the expansion itself is outside Lean). -/
noncomputable def sumLinesAug (r : ℕ) (l : List ℝ) : ℝ[X] :=
  mixL (fun k => Eline r k) l.length l

theorem sumLinesAug_eq (r : ℕ) (l : List ℝ) :
    sumLinesAug r l = ∑ k ∈ range (l.length + 1), (l : Multiset ℝ).esymm k • Eline r k := by
  unfold sumLinesAug mixL
  exact Finset.sum_congr rfl fun k _ => by rw [ew_eq_esymm]

theorem sumLinesAug_perm (r : ℕ) {l l' : List ℝ} (h : l.Perm l') :
    sumLinesAug r l = sumLinesAug r l' := by
  unfold sumLinesAug
  rw [h.length_eq, mixL_perm _ _ h]

/-- A line with no excess is a Boolean matroid of rank two: it does not change the sum. -/
theorem sumLinesAug_zero_cons (r : ℕ) (l : List ℝ) : sumLinesAug r (0 :: l) = sumLinesAug r l := by
  unfold sumLinesAug
  rw [mixL_zero_cons, mixL_eq_of_le _ l _ (by simp)]

/-- **Sums of lines, augmented.**  With nonnegative excesses and `2 b ≤ r`, the polynomial
`∑_k e_k(a) E_{r,k}` is at least as concentrated as the binomial Eulerian polynomial. -/
theorem sumLinesAug_tail (r : ℕ) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) (hr : 2 * l.length ≤ r) :
    Narrower (sumLinesAug r l) (binEul r) r := by
  have h := (Eline_chainFam r l.length hr).tail l hl
  rw [Eline_zero] at h
  exact h

/-- **One line's excess, augmented.**  Raising the excess of one line gives a polynomial at
least as concentrated. -/
theorem sumLinesAug_monotone (r : ℕ) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) {a a' : ℝ}
    (haa : a ≤ a') (hr : 2 * (l.length + 1) ≤ r) :
    Narrower (sumLinesAug r (a' :: l)) (sumLinesAug r (a :: l)) r :=
  (Eline_chainFam r (l.length + 1) hr).monotone l hl haa

/-- **Balancing transfer, augmented.**  Replacing the excesses `a, c` of two lines by `a', c'`
with the same sum and a larger product gives a polynomial at least as concentrated. -/
theorem sumLinesAug_balance (r : ℕ) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) {a c a' c' : ℝ}
    (hsum : a + c = a' + c') (hs : 0 ≤ a + c) (hprod : a * c ≤ a' * c')
    (hr : 2 * (l.length + 2) ≤ r) :
    Narrower (sumLinesAug r (a' :: c' :: l)) (sumLinesAug r (a :: c :: l)) r :=
  (Eline_chainFam r (l.length + 2) hr).balance l hl hsum hs hprod

/-- **All excess on one line is the widest, augmented.** -/
theorem sumLinesAug_one_line (r : ℕ) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) (hne : l ≠ [])
    (hr : 2 * l.length ≤ r) : Narrower (sumLinesAug r l) (sumLinesAug r [l.sum]) r := by
  have h := (Eline_chainFam r l.length hr).merge l hl
  have hlen : 0 < l.length := List.length_pos_iff.mpr hne
  unfold sumLinesAug
  rw [← mixL_eq_of_le (fun k => Eline r k) [l.sum] l.length (by
    show 1 ≤ l.length
    omega)]
  exact h

/-- **The balanced configuration is the most concentrated, augmented.**  Among lists of
natural numbers with the same length and the same sum, a balanced one gives a polynomial at
least as concentrated as every other. -/
theorem sumLinesAug_balanced (r : ℕ) (l β : List ℕ) (hβ : Balanced β)
    (hlen : β.length = l.length) (hsum : β.sum = l.sum) (hr : 2 * l.length ≤ r) :
    Narrower (sumLinesAug r (castL β)) (sumLinesAug r (castL l)) r := by
  have h := (Eline_chainFam r l.length hr).balanced_narrower l β hβ hlen hsum
  unfold sumLinesAug
  rw [castL_length, castL_length, hlen]
  exact h

/-! ### Sums of lines, ordinary Chow polynomial -/

/-- `X ∑_k e_k(a) D_{r,k}`, summed over all `k` up to the number of lines: `X` times the Chow
polynomial of the direct sum of the lines with excesses `a` and a Boolean matroid, of total
rank `r` (the expansion itself is outside Lean). -/
noncomputable def sumLinesOrd (r : ℕ) (l : List ℝ) : ℝ[X] :=
  mixL (fun k => XDline r k) l.length l

theorem sumLinesOrd_eq (r : ℕ) (l : List ℝ) :
    sumLinesOrd r l = ∑ k ∈ range (l.length + 1), (l : Multiset ℝ).esymm k • XDline r k := by
  unfold sumLinesOrd mixL
  exact Finset.sum_congr rfl fun k _ => by rw [ew_eq_esymm]

theorem sumLinesOrd_perm (r : ℕ) {l l' : List ℝ} (h : l.Perm l') :
    sumLinesOrd r l = sumLinesOrd r l' := by
  unfold sumLinesOrd
  rw [h.length_eq, mixL_perm _ _ h]

theorem sumLinesOrd_zero_cons (r : ℕ) (l : List ℝ) : sumLinesOrd r (0 :: l) = sumLinesOrd r l := by
  unfold sumLinesOrd
  rw [mixL_zero_cons, mixL_eq_of_le _ l _ (by simp)]

/-- **Sums of lines, ordinary.**  With nonnegative excesses, `1 ≤ r` and `2 b ≤ r`, the
polynomial `∑_k e_k(a) D_{r,k}` is at least as concentrated as the Eulerian polynomial (both
multiplied by `X`). -/
theorem sumLinesOrd_tail (r : ℕ) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) (hr1 : 1 ≤ r)
    (hr : 2 * l.length ≤ r) : Narrower (sumLinesOrd r l) (eulA r) (r + 1) := by
  have h := (XDline_chainFam r l.length hr1 hr).tail l hl
  rw [XDline_zero r hr1] at h
  exact h

/-- **One line's excess, ordinary.** -/
theorem sumLinesOrd_monotone (r : ℕ) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) {a a' : ℝ}
    (haa : a ≤ a') (hr1 : 1 ≤ r) (hr : 2 * (l.length + 1) ≤ r) :
    Narrower (sumLinesOrd r (a' :: l)) (sumLinesOrd r (a :: l)) (r + 1) :=
  (XDline_chainFam r (l.length + 1) hr1 hr).monotone l hl haa

/-- **Balancing transfer, ordinary.** -/
theorem sumLinesOrd_balance (r : ℕ) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) {a c a' c' : ℝ}
    (hsum : a + c = a' + c') (hs : 0 ≤ a + c) (hprod : a * c ≤ a' * c') (hr1 : 1 ≤ r)
    (hr : 2 * (l.length + 2) ≤ r) :
    Narrower (sumLinesOrd r (a' :: c' :: l)) (sumLinesOrd r (a :: c :: l)) (r + 1) :=
  (XDline_chainFam r (l.length + 2) hr1 hr).balance l hl hsum hs hprod

/-- **All excess on one line is the widest, ordinary.** -/
theorem sumLinesOrd_one_line (r : ℕ) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) (hne : l ≠ [])
    (hr1 : 1 ≤ r) (hr : 2 * l.length ≤ r) :
    Narrower (sumLinesOrd r l) (sumLinesOrd r [l.sum]) (r + 1) := by
  have h := (XDline_chainFam r l.length hr1 hr).merge l hl
  have hlen : 0 < l.length := List.length_pos_iff.mpr hne
  unfold sumLinesOrd
  rw [← mixL_eq_of_le (fun k => XDline r k) [l.sum] l.length (by
    show 1 ≤ l.length
    omega)]
  exact h

/-- **The balanced configuration is the most concentrated, ordinary.** -/
theorem sumLinesOrd_balanced (r : ℕ) (l β : List ℕ) (hβ : Balanced β)
    (hlen : β.length = l.length) (hsum : β.sum = l.sum) (hr1 : 1 ≤ r) (hr : 2 * l.length ≤ r) :
    Narrower (sumLinesOrd r (castL β)) (sumLinesOrd r (castL l)) (r + 1) := by
  have h := (XDline_chainFam r l.length hr1 hr).balanced_narrower l β hβ hlen hsum
  unfold sumLinesOrd
  rw [castL_length, castL_length, hlen]
  exact h

end ChowTail

#print axioms ChowTail.ew_tp2
#print axioms ChowTail.ew_eq_esymm
#print axioms ChowTail.ext1_lr
#print axioms ChowTail.ext2_lr
#print axioms ChowTail.balanced_perm
#print axioms ChowTail.sumLinesAug_tail
#print axioms ChowTail.sumLinesAug_monotone
#print axioms ChowTail.sumLinesAug_balance
#print axioms ChowTail.sumLinesAug_one_line
#print axioms ChowTail.sumLinesAug_balanced
#print axioms ChowTail.sumLinesOrd_tail
#print axioms ChowTail.sumLinesOrd_monotone
#print axioms ChowTail.sumLinesOrd_balance
#print axioms ChowTail.sumLinesOrd_one_line
#print axioms ChowTail.sumLinesOrd_balanced
