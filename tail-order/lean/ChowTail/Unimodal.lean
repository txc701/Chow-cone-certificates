import Mathlib
import ChowTail.PolyTail

/-!
# Layer 2a: symmetric unimodal polynomials and the convolution lemma

`SymUnimodal u E`: the coefficients of `u` vanish beyond `E`, are symmetric about `E/2`,
nondecreasing up to the middle, and nonnegative.

Main result, `Narrower.mul_right`: if `p` is at least as concentrated as `q` (ambient degree
`D`) and `u` is symmetric unimodal (ambient degree `E`), then `p * u` is at least as
concentrated as `q * u` (ambient degree `D + E`).  No symmetry of `p`, `q` is needed.

The proof has three parts.
* `tail_mul`: the tail of a product is `mass p * mass u - ∑ p_i * cen u E k (pos D i)`, where
  `cen u E k x` is the mass that `u`, translated by `x`, puts strictly within `k` of the centre.
* `cen_antitone`: `cen u E k (x + 2) ≤ cen u E k x` for `x ≥ 0`, by summation by parts and a
  pairing of the increments of `u`; `cen_neg`: symmetry in `x`.
* `fold_le`: tail domination orders the sums of a nonincreasing function of the distance.
-/

open Finset Polynomial

namespace ChowTail

/-! ### Products -/

/-- Weighted coefficient sum of a product as a double sum. -/
theorem wsum_mul (w : ℕ → ℝ) (p u : ℝ[X]) (D E : ℕ)
    (hp : ∀ i, D < i → p.coeff i = 0) (hu : ∀ j, E < j → u.coeff j = 0) :
    ∑ n ∈ range (D + E + 1), w n * (p * u).coeff n
      = ∑ i ∈ range (D + 1), ∑ j ∈ range (E + 1), w (i + j) * (p.coeff i * u.coeff j) := by
  classical
  have hmaps : ∀ x ∈ range (D + 1) ×ˢ range (E + 1),
      (fun x : ℕ × ℕ => x.1 + x.2) x ∈ range (D + E + 1) := by
    intro x hx
    have h1 := mem_range.mp (mem_product.mp hx).1
    have h2 := mem_range.mp (mem_product.mp hx).2
    exact mem_range.mpr (by show x.1 + x.2 < D + E + 1; omega)
  have hfib := sum_fiberwise_of_maps_to hmaps
    (fun x : ℕ × ℕ => w (x.1 + x.2) * (p.coeff x.1 * u.coeff x.2))
  rw [← sum_product' (range (D + 1)) (range (E + 1))
    (fun i j => w (i + j) * (p.coeff i * u.coeff j)), ← hfib]
  refine sum_congr rfl fun n _ => ?_
  rw [coeff_mul, mul_sum]
  have h1 : ∑ x ∈ (range (D + 1) ×ˢ range (E + 1)) with x.1 + x.2 = n,
        w (x.1 + x.2) * (p.coeff x.1 * u.coeff x.2)
      = ∑ x ∈ (range (D + 1) ×ˢ range (E + 1)) with x.1 + x.2 = n,
        w n * (p.coeff x.1 * u.coeff x.2) :=
    sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [h1]
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    exact mem_antidiagonal.mpr (mem_filter.mp hx).2
  · intro x hx hnot
    have hsum : x.1 + x.2 = n := mem_antidiagonal.mp hx
    have hout : ¬ (x.1 < D + 1 ∧ x.2 < E + 1) := by
      intro hin
      apply hnot
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hin.1, mem_range.mpr hin.2⟩, hsum⟩
    by_cases h1 : x.1 < D + 1
    · have h2 : E < x.2 := by
        by_contra h; exact hout ⟨h1, by omega⟩
      rw [hu x.2 h2]; ring
    · rw [hp x.1 (by omega)]; ring

theorem mass_mul (p u : ℝ[X]) (D E : ℕ)
    (hp : ∀ i, D < i → p.coeff i = 0) (hu : ∀ j, E < j → u.coeff j = 0) :
    mass (p * u) (D + E) = mass p D * mass u E := by
  have h := wsum_mul (fun _ => 1) p u D E hp hu
  simp only [one_mul] at h
  rw [mass, h, mass, mass, sum_mul_sum]

/-- Mass that `u`, translated by `x` (doubled coordinates), puts strictly within `k` of the
centre. -/
noncomputable def cen (u : ℝ[X]) (E k : ℕ) (x : ℤ) : ℝ :=
  ∑ j ∈ range (E + 1), if |x + pos E j| < (k : ℤ) then u.coeff j else 0

theorem tail_mul (p u : ℝ[X]) (D E k : ℕ)
    (hp : ∀ i, D < i → p.coeff i = 0) (hu : ∀ j, E < j → u.coeff j = 0) :
    tail (p * u) (D + E) k
      = mass p D * mass u E - ∑ i ∈ range (D + 1), p.coeff i * cen u E k (pos D i) := by
  have h := wsum_mul (fun n => if (k : ℤ) ≤ |pos (D + E) n| then 1 else 0) p u D E hp hu
  have e1 : tail (p * u) (D + E) k = ∑ n ∈ range (D + E + 1),
      (if (k : ℤ) ≤ |pos (D + E) n| then (1 : ℝ) else 0) * (p * u).coeff n := by
    unfold tail
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [e1, h, mass, mass, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [cen, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pos_add]
  by_cases hc : (k : ℤ) ≤ |pos D i + pos E j|
  · have hn : ¬ (|pos D i + pos E j| < (k : ℤ)) := not_lt.mpr hc
    simp [hc, hn]
  · have hl : |pos D i + pos E j| < (k : ℤ) := not_le.mp hc
    simp [hc, hl]

/-! ### Symmetric unimodal polynomials -/

/-- Symmetric unimodal with ambient degree `E`. -/
structure SymUnimodal (u : ℝ[X]) (E : ℕ) : Prop where
  vanish : ∀ j, E < j → u.coeff j = 0
  symm : ∀ j, j ≤ E → u.coeff (E - j) = u.coeff j
  mono : ∀ j, 2 * j + 2 ≤ E → u.coeff j ≤ u.coeff (j + 1)
  nonneg : 0 ≤ u.coeff 0

theorem SymUnimodal.coeff_nonneg {u : ℝ[X]} {E : ℕ} (h : SymUnimodal u E) :
    ∀ j, 0 ≤ u.coeff j := by
  have left : ∀ j, 2 * j ≤ E → 0 ≤ u.coeff j := by
    intro j
    induction j with
    | zero => intro _; exact h.nonneg
    | succ j ih => intro hj; exact le_trans (ih (by omega)) (h.mono j (by omega))
  intro j
  by_cases hj : E < j
  · rw [h.vanish j hj]
  · by_cases h2 : 2 * j ≤ E
    · exact left j h2
    · have hs := h.symm (E - j) (by omega)
      have e : E - (E - j) = j := by omega
      rw [e] at hs
      rw [hs]; exact left (E - j) (by omega)

theorem cen_neg {u : ℝ[X]} {E : ℕ} (h : SymUnimodal u E) (k : ℕ) (x : ℤ) :
    cen u E k (-x) = cen u E k x := by
  unfold cen
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ E := by have := mem_range.mp hj; omega
  have e1 : E + 1 - 1 - j = E - j := by omega
  have e2 : pos E (E - j) = - pos E j := by unfold pos; omega
  rw [e1, e2, h.symm j hj']
  have e3 : |-x + -pos E j| = |x + pos E j| := by rw [← neg_add, abs_neg]
  rw [e3]

/-- Summation by parts against a shifted weight. -/
theorem abel_shift (φ : ℤ → ℝ) (a : ℕ → ℝ) (E : ℕ) :
    ∑ j ∈ range (E + 1), (φ (j : ℤ) - φ ((j : ℤ) + 1)) * a j
      = φ 0 * a 0 - φ ((E : ℤ) + 1) * a E
        + ∑ j ∈ range E, φ ((j : ℤ) + 1) * (a (j + 1) - a j) := by
  induction E with
  | zero => simp [sub_mul]
  | succ E ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    push_cast
    ring

/-- A sum whose terms pair up, under `j ↦ E - 1 - j`, into nonnegative contributions. -/
theorem paired_nonneg (E : ℕ) (d ψ χ : ℕ → ℝ)
    (hanti : ∀ j, j < E → d (E - 1 - j) = - d j)
    (hrefl : ∀ j, j < E → ψ (E - 1 - j) = χ j)
    (hsign : ∀ j, j < E → 0 ≤ d j * (ψ j - χ j)) :
    0 ≤ ∑ j ∈ range E, ψ j * d j := by
  have h1 : ∑ j ∈ range E, ψ j * d j = ∑ j ∈ range E, χ j * (- d j) := by
    rw [← sum_range_reflect (fun j => ψ j * d j) E]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    show ψ (E - 1 - j) * d (E - 1 - j) = χ j * (- d j)
    rw [hrefl j hj', hanti j hj']
  have h2 : 0 ≤ ∑ j ∈ range E, d j * (ψ j - χ j) :=
    sum_nonneg fun j hj => hsign j (mem_range.mp hj)
  have h3 : ∑ j ∈ range E, d j * (ψ j - χ j)
      = ∑ j ∈ range E, ψ j * d j + ∑ j ∈ range E, χ j * (- d j) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  linarith

theorem ite_le_ite_of_imp {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then (1 : ℝ) else 0) ≤ if Q then 1 else 0 := by
  by_cases hp : P
  · simp [hp, h hp]
  · simp only [hp, if_false]; split_ifs <;> norm_num

/-- **Monotonicity of the central mass.**  Moving a symmetric unimodal polynomial two steps
further from the centre does not increase the mass it puts within `k` of the centre. -/
theorem cen_antitone {u : ℝ[X]} {E : ℕ} (h : SymUnimodal u E) (k : ℕ) (x : ℤ) (hx : 0 ≤ x) :
    cen u E k (x + 2) ≤ cen u E k x := by
  let φ : ℤ → ℝ := fun l => if |x + 2 * l - (E : ℤ)| < (k : ℤ) then 1 else 0
  have e0 : cen u E k x = ∑ j ∈ range (E + 1), φ (j : ℤ) * u.coeff j := by
    unfold cen
    refine sum_congr rfl fun j _ => ?_
    have hpos : x + pos E j = x + 2 * (j : ℤ) - (E : ℤ) := by unfold pos; ring
    show (if |x + pos E j| < (k : ℤ) then u.coeff j else 0)
      = (if |x + 2 * (j : ℤ) - (E : ℤ)| < (k : ℤ) then (1 : ℝ) else 0) * u.coeff j
    rw [hpos]; split_ifs <;> simp
  have e2 : cen u E k (x + 2) = ∑ j ∈ range (E + 1), φ ((j : ℤ) + 1) * u.coeff j := by
    unfold cen
    refine sum_congr rfl fun j _ => ?_
    have hpos : x + 2 + pos E j = x + 2 * ((j : ℤ) + 1) - (E : ℤ) := by unfold pos; ring
    show (if |x + 2 + pos E j| < (k : ℤ) then u.coeff j else 0)
      = (if |x + 2 * ((j : ℤ) + 1) - (E : ℤ)| < (k : ℤ) then (1 : ℝ) else 0) * u.coeff j
    rw [hpos]; split_ifs <;> simp
  have hdiff : cen u E k x - cen u E k (x + 2)
      = φ 0 * u.coeff 0 - φ ((E : ℤ) + 1) * u.coeff E
        + ∑ j ∈ range E, φ ((j : ℤ) + 1) * (u.coeff (j + 1) - u.coeff j) := by
    rw [e0, e2, ← sum_sub_distrib, ← abel_shift]
    exact sum_congr rfl fun j _ => by ring
  -- boundary terms
  have hb : 0 ≤ φ 0 * u.coeff 0 - φ ((E : ℤ) + 1) * u.coeff E := by
    have hE : u.coeff E = u.coeff 0 := by
      have := h.symm 0 (Nat.zero_le E); simpa using this
    rw [hE]
    have hle : φ ((E : ℤ) + 1) ≤ φ 0 := by
      show (if |x + 2 * ((E : ℤ) + 1) - (E : ℤ)| < (k : ℤ) then (1 : ℝ) else 0)
        ≤ (if |x + 2 * 0 - (E : ℤ)| < (k : ℤ) then (1 : ℝ) else 0)
      refine ite_le_ite_of_imp fun hc => ?_
      rw [abs_lt] at hc ⊢
      constructor <;> omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) h.nonneg]
  -- interior terms
  have hi : 0 ≤ ∑ j ∈ range E, φ ((j : ℤ) + 1) * (u.coeff (j + 1) - u.coeff j) := by
    refine paired_nonneg E (fun j => u.coeff (j + 1) - u.coeff j)
      (fun j => φ ((j : ℤ) + 1)) (fun j => φ ((E : ℤ) - j)) ?_ ?_ ?_
    · intro j hj
      show u.coeff (E - 1 - j + 1) - u.coeff (E - 1 - j) = -(u.coeff (j + 1) - u.coeff j)
      have a1 : E - 1 - j + 1 = E - j := by omega
      have a2 : E - 1 - j = E - (j + 1) := by omega
      rw [a1, a2, h.symm j (by omega), h.symm (j + 1) (by omega)]; ring
    · intro j hj
      show φ (((E - 1 - j : ℕ) : ℤ) + 1) = φ ((E : ℤ) - j)
      have : ((E - 1 - j : ℕ) : ℤ) + 1 = (E : ℤ) - j := by omega
      rw [this]
    · intro j hj
      show 0 ≤ (u.coeff (j + 1) - u.coeff j) * (φ ((j : ℤ) + 1) - φ ((E : ℤ) - j))
      rcases lt_trichotomy (2 * j + 1) E with h1 | h1 | h1
      · have hd : 0 ≤ u.coeff (j + 1) - u.coeff j := sub_nonneg.mpr (h.mono j (by omega))
        have hψ : φ ((E : ℤ) - j) ≤ φ ((j : ℤ) + 1) := by
          show (if |x + 2 * ((E : ℤ) - j) - (E : ℤ)| < (k : ℤ) then (1 : ℝ) else 0)
            ≤ (if |x + 2 * ((j : ℤ) + 1) - (E : ℤ)| < (k : ℤ) then (1 : ℝ) else 0)
          refine ite_le_ite_of_imp fun hc => ?_
          rw [abs_lt] at hc ⊢
          constructor <;> omega
        exact mul_nonneg hd (sub_nonneg.mpr hψ)
      · have hz : u.coeff (j + 1) = u.coeff j := by
          have hs := h.symm j (by omega)
          have e : E - j = j + 1 := by omega
          rw [e] at hs; exact hs
        rw [hz]; simp
      · have hd : u.coeff (j + 1) - u.coeff j ≤ 0 := by
          have hm := h.mono (E - 1 - j) (by omega)
          have a1 : E - 1 - j + 1 = E - j := by omega
          have a2 : E - 1 - j = E - (j + 1) := by omega
          rw [a1, a2, h.symm j (by omega), h.symm (j + 1) (by omega)] at hm
          linarith
        have hψ : φ ((j : ℤ) + 1) ≤ φ ((E : ℤ) - j) := by
          show (if |x + 2 * ((j : ℤ) + 1) - (E : ℤ)| < (k : ℤ) then (1 : ℝ) else 0)
            ≤ (if |x + 2 * ((E : ℤ) - j) - (E : ℤ)| < (k : ℤ) then (1 : ℝ) else 0)
          refine ite_le_ite_of_imp fun hc => ?_
          rw [abs_lt] at hc ⊢
          constructor <;> omega
        exact mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.mpr hψ)
  linarith

/-! ### Tail domination and nonincreasing functions of the distance -/

theorem telescope_ite (γ : ℕ → ℝ) (M m : ℕ) (h : m ≤ M) :
    ∑ k ∈ range M, (if m ≤ k then γ k - γ (k + 1) else 0) = γ m - γ M := by
  induction M with
  | zero =>
    have : m = 0 := by omega
    subst this; simp
  | succ M ih =>
    rw [sum_range_succ]
    by_cases hm : m ≤ M
    · rw [ih hm]; simp [hm]
    · have hmM : m = M + 1 := by omega
      subst hmM
      have hz : ∑ k ∈ range M, (if M + 1 ≤ k then γ k - γ (k + 1) else 0) = 0 :=
        sum_eq_zero fun k hk => by
          have := mem_range.mp hk
          have hn : ¬ (M + 1 ≤ k) := by omega
          simp [hn]
      rw [hz]; simp

/-- If `a` has smaller tails than `b` with respect to the levels `lv`, and the same total, then
a nonincreasing function of the level has a larger `a`-sum. -/
theorem fold_le (N M : ℕ) (lv : ℕ → ℕ) (hlv : ∀ i < N, lv i ≤ M) (a b γ : ℕ → ℝ)
    (hγ : ∀ m, γ (m + 1) ≤ γ m)
    (htail : ∀ k, ∑ i ∈ range N, (if k ≤ lv i then a i else 0)
      ≤ ∑ i ∈ range N, (if k ≤ lv i then b i else 0))
    (htot : ∑ i ∈ range N, a i = ∑ i ∈ range N, b i) :
    ∑ i ∈ range N, b i * γ (lv i) ≤ ∑ i ∈ range N, a i * γ (lv i) := by
  have key : ∀ c : ℕ → ℝ, ∑ i ∈ range N, c i * γ (lv i)
      = γ M * ∑ i ∈ range N, c i
        + ∑ k ∈ range M, (γ k - γ (k + 1))
            * (∑ i ∈ range N, c i - ∑ i ∈ range N, (if k + 1 ≤ lv i then c i else 0)) := by
    intro c
    have hterm : ∀ i ∈ range N, c i * γ (lv i)
        = γ M * c i + ∑ k ∈ range M, (γ k - γ (k + 1)) * (if lv i ≤ k then c i else 0) := by
      intro i hi
      have ht := telescope_ite γ M (lv i) (hlv i (mem_range.mp hi))
      have hs : ∑ k ∈ range M, (γ k - γ (k + 1)) * (if lv i ≤ k then c i else 0)
          = c i * ∑ k ∈ range M, (if lv i ≤ k then γ k - γ (k + 1) else 0) := by
        rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      rw [hs, ht]; ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum]
    congr 1
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hc : lv i ≤ k
    · have hn : ¬ (k + 1 ≤ lv i) := by omega
      simp [hc, hn]
    · have hy : k + 1 ≤ lv i := by omega
      simp [hc, hy]
  rw [key a, key b, htot]
  have hsum : ∑ k ∈ range M, (γ k - γ (k + 1))
        * (∑ i ∈ range N, b i - ∑ i ∈ range N, (if k + 1 ≤ lv i then b i else 0))
      ≤ ∑ k ∈ range M, (γ k - γ (k + 1))
        * (∑ i ∈ range N, b i - ∑ i ∈ range N, (if k + 1 ≤ lv i then a i else 0)) := by
    refine sum_le_sum fun k _ => ?_
    have h1 : 0 ≤ γ k - γ (k + 1) := sub_nonneg.mpr (hγ k)
    have h2 := htail (k + 1)
    exact mul_le_mul_of_nonneg_left (by linarith) h1
  linarith

/-! ### The convolution lemma -/

/-- **Convolution lemma.**  Multiplying by a symmetric unimodal polynomial preserves the order
of concentration. -/
theorem Narrower.mul_right {p q u : ℝ[X]} {D E : ℕ}
    (hp : ∀ i, D < i → p.coeff i = 0) (hq : ∀ i, D < i → q.coeff i = 0)
    (hu : SymUnimodal u E) (h : Narrower p q D) : Narrower (p * u) (q * u) (D + E) := by
  intro k
  rw [tail_mul p u D E k hp hu.vanish, tail_mul q u D E k hq hu.vanish,
    mass_mul p u D E hp hu.vanish, mass_mul q u D E hq hu.vanish]
  set P := mass p D with hP
  set Q := mass q D with hQ
  set U := mass u E with hU
  have hU0 : 0 ≤ U := mass_nonneg hu.coeff_nonneg E
  -- the nonincreasing function of the distance
  let γ : ℕ → ℝ := fun m => cen u E k ((m : ℤ) + (((m + D) % 2 : ℕ) : ℤ))
  have hγ : ∀ m, γ (m + 1) ≤ γ m := by
    intro m
    show cen u E k (((m + 1 : ℕ) : ℤ) + (((m + 1 + D) % 2 : ℕ) : ℤ))
      ≤ cen u E k ((m : ℤ) + (((m + D) % 2 : ℕ) : ℤ))
    rcases Nat.mod_two_eq_zero_or_one (m + D) with h0 | h1
    · have e1 : (m + 1 + D) % 2 = 1 := by omega
      rw [h0, e1]
      have e2 : ((m + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = ((m : ℤ) + ((0 : ℕ) : ℤ)) + 2 := by
        push_cast; ring
      rw [e2]
      exact cen_antitone hu k _ (by positivity)
    · have e1 : (m + 1 + D) % 2 = 0 := by omega
      rw [h1, e1]
      have e2 : ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = (m : ℤ) + ((1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [e2]
  have hγpos : ∀ i, i ≤ D → γ ((pos D i).natAbs) = cen u E k (pos D i) := by
    intro i hi
    have hpar : ((pos D i).natAbs + D) % 2 = 0 := by unfold pos; omega
    show cen u E k ((((pos D i).natAbs : ℕ) : ℤ) + ((((pos D i).natAbs + D) % 2 : ℕ) : ℤ))
      = cen u E k (pos D i)
    rw [hpar]
    rcases le_total 0 (pos D i) with h0 | h0
    · have : (((pos D i).natAbs : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = pos D i := by
        rw [Int.natAbs_of_nonneg h0]; simp
      rw [this]
    · have : (((pos D i).natAbs : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = - pos D i := by
        rw [Int.ofNat_natAbs_of_nonpos h0]; simp
      rw [this, cen_neg hu]
  have hfold := fold_le (D + 1) D (fun i => (pos D i).natAbs)
    (fun i hi => by
      have := abs_pos_le D i (by omega)
      have h2 : (((pos D i).natAbs : ℕ) : ℤ) = |pos D i| := Int.natCast_natAbs _
      omega)
    (fun i => Q * p.coeff i) (fun i => P * q.coeff i) γ hγ
    (fun k' => by
      have hk := h k'
      have conv : ∀ r : ℝ[X], ∀ c : ℝ,
          ∑ i ∈ range (D + 1), (if k' ≤ (pos D i).natAbs then c * r.coeff i else 0)
            = c * tail r D k' := by
        intro r c
        unfold tail
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        have hiff : (k' ≤ (pos D i).natAbs) ↔ ((k' : ℤ) ≤ |pos D i|) := by
          rw [← Int.natCast_natAbs]; exact Nat.cast_le.symm
        by_cases hc : k' ≤ (pos D i).natAbs
        · simp [hc, hiff.mp hc]
        · have hn : ¬ ((k' : ℤ) ≤ |pos D i|) := fun hh => hc (hiff.mpr hh)
          simp [hc, hn]
      rw [conv p Q, conv q P]
      nlinarith [hk])
    (by
      rw [← mul_sum, ← mul_sum]
      show Q * mass p D = P * mass q D
      rw [← hP, ← hQ]; ring)
  -- rewrite the folded sums
  have ea : ∑ i ∈ range (D + 1), Q * p.coeff i * γ ((pos D i).natAbs)
      = Q * ∑ i ∈ range (D + 1), p.coeff i * cen u E k (pos D i) := by
    rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
    rw [hγpos i (by have := mem_range.mp hi; omega)]; ring
  have eb : ∑ i ∈ range (D + 1), P * q.coeff i * γ ((pos D i).natAbs)
      = P * ∑ i ∈ range (D + 1), q.coeff i * cen u E k (pos D i) := by
    rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
    rw [hγpos i (by have := mem_range.mp hi; omega)]; ring
  rw [ea, eb] at hfold
  nlinarith [mul_le_mul_of_nonneg_left hfold hU0]

theorem Narrower.mul_left {p q u : ℝ[X]} {D E : ℕ}
    (hp : ∀ i, D < i → p.coeff i = 0) (hq : ∀ i, D < i → q.coeff i = 0)
    (hu : SymUnimodal u E) (h : Narrower p q D) : Narrower (u * p) (u * q) (E + D) := by
  rw [mul_comm u p, mul_comm u q, add_comm E D]
  exact Narrower.mul_right hp hq hu h

end ChowTail

#print axioms ChowTail.cen_antitone
#print axioms ChowTail.fold_le
#print axioms ChowTail.Narrower.mul_right
