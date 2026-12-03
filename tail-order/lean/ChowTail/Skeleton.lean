import Mathlib

/-!
General lemmas for the tail-order argument (self-contained).

A "term" is represented by two real numbers: its total mass `m` and its tail mass `t`
for a fixed threshold.  "Term `j` is at least as concentrated as term `i`" is written by
cross-multiplication: `t j * m i ≤ t i * m j`.
-/

open Finset

namespace ChowTail

/-- Division-free tilt.  Masses `m`, tail masses `t`, two families of weights `α`, `β` with
`β / α` nondecreasing and `t / m` nonincreasing (both cross-multiplied).  Then the
`β`-weighted mixture has tail fraction at most that of the `α`-weighted mixture. -/
theorem tilt_cross {ι : Type*} [LinearOrder ι] (s : Finset ι) (m t α β : ι → ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → β i * α j ≤ β j * α i)
    (hτ : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → t j * m i ≤ t i * m j) :
    (∑ i ∈ s, β i * t i) * (∑ i ∈ s, α i * m i)
      ≤ (∑ i ∈ s, α i * t i) * (∑ i ∈ s, β i * m i) := by
  have key : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (β i * α j - β j * α i) * (t j * m i - t i * m j) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    rcases le_total i j with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hw i hi j hj h))
        (sub_nonpos.mpr (hτ i hi j hj h))
    · have h1 := hw j hj i hi h
      have h2 := hτ j hj i hi h
      exact mul_nonneg (by linarith) (by linarith)
  have expand : ∑ i ∈ s, ∑ j ∈ s, (β i * α j - β j * α i) * (t j * m i - t i * m j)
      = 2 * ((∑ i ∈ s, α i * t i) * (∑ i ∈ s, β i * m i)
          - (∑ i ∈ s, β i * t i) * (∑ i ∈ s, α i * m i)) := by
    have e1 : ∀ i j, (β i * α j - β j * α i) * (t j * m i - t i * m j)
        = (β i * m i) * (α j * t j) - (β i * t i) * (α j * m j)
          - (α i * m i) * (β j * t j) + (α i * t i) * (β j * m j) := by
      intro i j; ring
    simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    ring
  linarith

/-- `C(n+1, i) C(n, j) ≤ C(n+1, j) C(n, i)` for `i ≤ j`. -/
theorem choose_ratio' (n i j : ℕ) (hij : i ≤ j) :
    (n + 1).choose i * n.choose j ≤ (n + 1).choose j * n.choose i := by
  have hi := Nat.choose_mul_succ_eq n i
  have hj := Nat.choose_mul_succ_eq n j
  have h : (n + 1).choose i * n.choose j * (n + 1) ≤ (n + 1).choose j * n.choose i * (n + 1) := by
    calc (n + 1).choose i * n.choose j * (n + 1)
        = (n + 1).choose i * (n.choose j * (n + 1)) := by ring
      _ = (n + 1).choose i * ((n + 1).choose j * (n + 1 - j)) := by rw [hj]
      _ ≤ (n + 1).choose i * ((n + 1).choose j * (n + 1 - i)) := by
          gcongr
      _ = (n + 1).choose j * ((n + 1).choose i * (n + 1 - i)) := by ring
      _ = (n + 1).choose j * (n.choose i * (n + 1)) := by rw [hi]
      _ = (n + 1).choose j * n.choose i * (n + 1) := by ring
  exact Nat.le_of_mul_le_mul_right h (Nat.succ_pos n)

/-- `C(n, i) C(r, j) ≤ C(n, j) C(r, i)` for `i ≤ j` and `r ≤ n`:
the ratio `C(n, s) / C(r, s)` is nondecreasing in `s`. -/
theorem choose_ratio_ge (r n i j : ℕ) (hrn : r ≤ n) (hij : i ≤ j) :
    n.choose i * r.choose j ≤ n.choose j * r.choose i := by
  induction n, hrn using Nat.le_induction with
  | base => exact le_of_eq (by ring)
  | succ n hrn ih =>
    by_cases hj : j ≤ n
    · have hpos : 0 < n.choose i * n.choose j :=
        Nat.mul_pos (Nat.choose_pos (le_trans hij hj)) (Nat.choose_pos hj)
      have h1 := choose_ratio' n i j hij
      have h : (n + 1).choose i * r.choose j * (n.choose i * n.choose j)
          ≤ (n + 1).choose j * r.choose i * (n.choose i * n.choose j) := by
        calc (n + 1).choose i * r.choose j * (n.choose i * n.choose j)
            = ((n + 1).choose i * n.choose j) * (n.choose i * r.choose j) := by ring
          _ ≤ ((n + 1).choose j * n.choose i) * (n.choose j * r.choose i) :=
              Nat.mul_le_mul h1 ih
          _ = (n + 1).choose j * r.choose i * (n.choose i * n.choose j) := by ring
      exact Nat.le_of_mul_le_mul_right h hpos
    · have : r.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]

/-- **From `L(r) = 0` to `L(n) ≥ 0`.**  Terms `s < R` with masses `m s ≥ 0` and tail masses
`0 ≤ t s ≤ m s`, tail fractions nonincreasing in `s`.  `MB ≥ 0` and `TB` are the mass and tail
mass of the reference (Boolean) polynomial, and `Δ(m, t) = TB * m - MB * t`.  If the
`C(r, ·)`-weighted sum of the `Δ`'s vanishes, the `C(n, ·)`-weighted sum is nonnegative. -/
theorem L_nonneg (R r n : ℕ) (hrn : r ≤ n) (hR : R ≤ r + 1) (m t : ℕ → ℝ) (MB TB : ℝ)
    (hMB : 0 ≤ MB) (hm : ∀ s < R, 0 ≤ m s) (ht0 : ∀ s < R, 0 ≤ t s) (htm : ∀ s < R, t s ≤ m s)
    (hτ : ∀ i < R, ∀ j < R, i ≤ j → t j * m i ≤ t i * m j)
    (hLr : TB * (∑ s ∈ range R, (r.choose s : ℝ) * m s)
        = MB * (∑ s ∈ range R, (r.choose s : ℝ) * t s)) :
    0 ≤ TB * (∑ s ∈ range R, (n.choose s : ℝ) * m s)
        - MB * (∑ s ∈ range R, (n.choose s : ℝ) * t s) := by
  set a := ∑ s ∈ range R, (r.choose s : ℝ) * m s with ha
  set b := ∑ s ∈ range R, (r.choose s : ℝ) * t s with hb
  set A := ∑ s ∈ range R, (n.choose s : ℝ) * m s with hA
  set Bt := ∑ s ∈ range R, (n.choose s : ℝ) * t s with hBt
  have htilt : Bt * a ≤ b * A := by
    refine tilt_cross (range R) m t (fun s => (r.choose s : ℝ)) (fun s => (n.choose s : ℝ)) ?_ ?_
    · intro i _ j _ hij
      have := choose_ratio_ge r n i j hrn hij
      exact_mod_cast this
    · intro i hi j hj hij
      exact hτ i (mem_range.mp hi) j (mem_range.mp hj) hij
  have ha0 : 0 ≤ a := sum_nonneg fun s hs =>
    mul_nonneg (Nat.cast_nonneg _) (hm s (mem_range.mp hs))
  rcases ha0.lt_or_eq with hpos | hzero
  · -- a > 0
    have h1 : MB * (Bt * a) ≤ MB * (b * A) := mul_le_mul_of_nonneg_left htilt hMB
    have h2 : a * (TB * A - MB * Bt) = TB * a * A - MB * (Bt * a) := by ring
    have h3 : MB * (b * A) = TB * a * A := by rw [← mul_assoc, ← hLr]
    have h4 : 0 ≤ a * (TB * A - MB * Bt) := by rw [h2]; linarith
    exact nonneg_of_mul_nonneg_right h4 hpos
  · -- a = 0: every term with s ≤ r has zero mass
    have hmz : ∀ s ∈ range R, (r.choose s : ℝ) * m s = 0 := by
      have := (sum_eq_zero_iff_of_nonneg (fun s hs =>
        mul_nonneg (Nat.cast_nonneg (r.choose s)) (hm s (mem_range.mp hs)))).mp hzero.symm
      exact this
    have hm0 : ∀ s < R, m s = 0 := by
      intro s hs
      have h := hmz s (mem_range.mpr hs)
      have hc : (0 : ℝ) < (r.choose s : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : s ≤ r)
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' (ne_of_gt hc)
      · exact h'
    have ht0' : ∀ s < R, t s = 0 := fun s hs =>
      le_antisymm (by have := htm s hs; rw [hm0 s hs] at this; exact this) (ht0 s hs)
    have hA0 : A = 0 := sum_eq_zero fun s hs => by rw [hm0 s (mem_range.mp hs)]; ring
    have hB0 : Bt = 0 := sum_eq_zero fun s hs => by rw [ht0' s (mem_range.mp hs)]; ring
    rw [hA0, hB0]; simp

/-- Summation by parts at the pivot (restated). -/
theorem pivot_summation' (w u : ℕ → ℝ) (p : ℕ)
    (hW : ∀ j < p, ∑ s ∈ range (j + 1), w s ≤ 0)
    (hu : ∀ j < p, u j ≤ u (j + 1)) :
    (∑ s ∈ range (p + 1), w s) * u p ≤ ∑ s ∈ range (p + 1), w s * u s := by
  induction p with
  | zero => simp
  | succ p ih =>
    have ih' := ih (fun j hj => hW j (Nat.lt_succ_of_lt hj)) (fun j hj => hu j (Nat.lt_succ_of_lt hj))
    have hWp := hW p (Nat.lt_succ_self p)
    have hup := hu p (Nat.lt_succ_self p)
    rw [sum_range_succ (fun s => w s) (p + 1), sum_range_succ (fun s => w s * u s) (p + 1)]
    nlinarith [mul_nonneg (neg_nonneg.mpr hWp) (sub_nonneg.mpr hup)]

/-- Coefficient of the term with index `s` in the regrouped lower bound:
`0` before the pivot, `θ (p+1)` at `p+1`, `s` afterwards. -/
noncomputable def kap (p : ℕ) (θ : ℝ) (s : ℕ) : ℝ :=
  if s ≤ p then 0 else if s = p + 1 then θ * ((p : ℝ) + 1) else (s : ℝ)

/-- Reindexing of the `g`-part of the regrouped sum, for arbitrary weights `c`. -/
theorem kap_sum (ρ p : ℕ) (hp : p ≤ ρ) (θ : ℝ) (c X : ℕ → ℝ) :
    ∑ s ∈ range (ρ + 2), c s * (kap p θ s * X (s - 1))
      = θ * ((p : ℝ) + 1) * c (p + 1) * X p
        + ∑ j ∈ Ico (p + 1) (ρ + 1), ((j : ℝ) + 1) * c (j + 1) * X j := by
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (p + 1)) (by omega : p + 1 ≤ ρ + 2)]
  have h0 : ∑ s ∈ Ico 0 (p + 1), c s * (kap p θ s * X (s - 1)) = 0 := by
    refine sum_eq_zero fun s hs => ?_
    have : s ≤ p := by have := (mem_Ico.mp hs).2; omega
    simp [kap, this]
  rw [h0, zero_add, sum_eq_sum_Ico_succ_bot (by omega : p + 1 < ρ + 2)]
  have h1 : c (p + 1) * (kap p θ (p + 1) * X (p + 1 - 1)) = θ * ((p : ℝ) + 1) * c (p + 1) * X p := by
    simp [kap]; ring
  have h2 : ∑ s ∈ Ico (p + 1 + 1) (ρ + 2), c s * (kap p θ s * X (s - 1))
      = ∑ j ∈ Ico (p + 1) (ρ + 1), ((j : ℝ) + 1) * c (j + 1) * X j := by
    rw [← sum_Ico_add' (fun s => c s * (kap p θ s * X (s - 1))) (p + 1) (ρ + 1) 1]
    refine sum_congr rfl fun j hj => ?_
    have hj' : p + 1 ≤ j := (mem_Ico.mp hj).1
    have a1 : ¬ (j + 1 ≤ p) := by omega
    have a2 : ¬ (j + 1 = p + 1) := by omega
    simp only [kap, a1, a2, if_false, Nat.add_sub_cancel]
    push_cast; ring
  rw [h1, h2]

/-- **Tail inequality for paving matroids, from the orderings of the Boolean terms.**

Rank `r = ρ + 3`, `n ≥ r` points, a fixed threshold.  `Mq s`, `Tq s` are the mass and the tail
mass of `q_s` (`s ≤ r-1`), `Mg s`, `Tg s` those of `g_s` (`s ≤ r-3`), `J s = ∑_H C(|H|, s)`.
`MB`, `TB` are the mass and the tail mass of the Boolean polynomial `∑ C(r,s) q_s`.
Hypotheses: `q_{r-1} = ∑ C(r-1,s) g_s`; the terms `q_s` become more concentrated; every `g_j`
is at least as concentrated as every `q_i` with `i ≤ j+1`; the mixed terms
`P_s = q_s + s g_{s-1}` become more concentrated; a pivot `p`; and the two facts about `J`.
Conclusion: `Δ(H_M) ≥ 0`, where `H_M = ∑_{s ≤ r-2} C(n,s) q_s + ∑_{s ≤ r-3} J_s g_s`. -/
theorem paving_tail_inequality (ρ n p : ℕ) (hn : ρ + 3 ≤ n) (hp : p ≤ ρ)
    (Mq Tq Mg Tg J : ℕ → ℝ) (MB TB : ℝ)
    (hMB : MB = ∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) * Mq s)
    (hTB : TB = ∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) * Tq s)
    (hKM : Mq (ρ + 2) = ∑ s ∈ range (ρ + 1), ((ρ + 2).choose s : ℝ) * Mg s)
    (hKT : Tq (ρ + 2) = ∑ s ∈ range (ρ + 1), ((ρ + 2).choose s : ℝ) * Tg s)
    (hq0 : ∀ s, 0 ≤ Tq s) (hq1 : ∀ s, Tq s ≤ Mq s)
    (hg0 : ∀ s, 0 ≤ Tg s) (hg1 : ∀ s, Tg s ≤ Mg s)
    (hq : ∀ i j, i ≤ j → j < ρ + 3 → Tq j * Mq i ≤ Tq i * Mq j)
    (hgq : ∀ i j, i ≤ j + 1 → j < ρ + 1 → Tg j * Mq i ≤ Tq i * Mg j)
    (hP : ∀ i j, 1 ≤ i → i ≤ j → j < ρ + 2 →
      (Tq j + (j : ℝ) * Tg (j - 1)) * (Mq i + (i : ℝ) * Mg (i - 1))
        ≤ (Tq i + (i : ℝ) * Tg (i - 1)) * (Mq j + (j : ℝ) * Mg (j - 1)))
    (hW : ∀ j < p, ∑ s ∈ range (j + 1), ((ρ + 2).choose s : ℝ) * (TB * Mg s - MB * Tg s) ≤ 0)
    (hWp : 0 ≤ ∑ s ∈ range (p + 1), ((ρ + 2).choose s : ℝ) * (TB * Mg s - MB * Tg s))
    (hw : ∀ s, p < s → s < ρ + 1 → 0 ≤ TB * Mg s - MB * Tg s)
    (hJ : ∀ s < ρ + 1, ((s : ℝ) + 1) * (n.choose (s + 1) : ℝ) ≤ J s)
    (hu : ∀ s, s + 1 < ρ + 1 →
      J s * ((ρ + 2).choose (s + 1) : ℝ) ≤ J (s + 1) * ((ρ + 2).choose s : ℝ)) :
    0 ≤ TB * (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) * Mq s + ∑ s ∈ range (ρ + 1), J s * Mg s)
        - MB * (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) * Tq s + ∑ s ∈ range (ρ + 1), J s * Tg s) := by
  -- abbreviations
  set dq : ℕ → ℝ := fun s => TB * Mq s - MB * Tq s with hdq
  set dg : ℕ → ℝ := fun s => TB * Mg s - MB * Tg s with hdg
  set cc : ℕ → ℝ := fun s => ((ρ + 2).choose s : ℝ) with hcc
  set w : ℕ → ℝ := fun s => cc s * dg s with hw_def
  set Wp : ℝ := ∑ s ∈ range (p + 1), w s with hWp_def
  have hMq0 : ∀ s, 0 ≤ Mq s := fun s => le_trans (hq0 s) (hq1 s)
  have hMg0 : ∀ s, 0 ≤ Mg s := fun s => le_trans (hg0 s) (hg1 s)
  have hMB0 : 0 ≤ MB := by
    rw [hMB]; exact sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hMq0 s)
  have hccpos : ∀ s, s ≤ ρ + 2 → 0 < cc s := fun s hs => by
    simp only [hcc]; exact_mod_cast Nat.choose_pos hs
  -- Step A: Δ(H_M) as a sum
  have eA : ∀ c : ℕ → ℝ, ∀ R : ℕ, ∑ s ∈ range R, c s * dq s
      = TB * ∑ s ∈ range R, c s * Mq s - MB * ∑ s ∈ range R, c s * Tq s := by
    intro c R; rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by simp only [hdq]; ring
  have eG : ∀ c : ℕ → ℝ, ∀ R : ℕ, ∑ s ∈ range R, c s * dg s
      = TB * ∑ s ∈ range R, c s * Mg s - MB * ∑ s ∈ range R, c s * Tg s := by
    intro c R; rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by simp only [hdg]; ring
  have hgoal : TB * (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) * Mq s + ∑ s ∈ range (ρ + 1), J s * Mg s)
        - MB * (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) * Tq s + ∑ s ∈ range (ρ + 1), J s * Tg s)
      = ∑ s ∈ range (ρ + 2), (n.choose s : ℝ) * dq s + ∑ s ∈ range (ρ + 1), J s * dg s := by
    rw [eA (fun s => (n.choose s : ℝ)) (ρ + 2), eG J (ρ + 1)]; ring
  rw [hgoal]
  -- pivot facts
  have hWle : Wp ≤ w p := by
    simp only [hWp_def]
    rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0; simp
    · have := hW (p - 1) (by omega)
      have e : p - 1 + 1 = p := by omega
      rw [e] at this
      linarith
  have hwp0 : 0 ≤ w p := le_trans hWp hWle
  obtain ⟨θ, hθ0, hθ1, hθw⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * w p = Wp := by
    rcases hwp0.lt_or_eq with hpos | hzero
    · refine ⟨Wp / w p, div_nonneg hWp hpos.le, (div_le_one hpos).mpr hWle, ?_⟩
      field_simp
    · refine ⟨0, le_refl 0, zero_le_one, ?_⟩
      have : Wp = 0 := le_antisymm (by rw [← hzero] at hWle; exact hWle) hWp
      rw [this]; ring
  -- Step B: lower bound for the J-part
  have hcp : 0 < cc p := hccpos p (by omega)
  have hJlow : θ * ((p : ℝ) + 1) * (n.choose (p + 1) : ℝ) * dg p
        + ∑ j ∈ Ico (p + 1) (ρ + 1), ((j : ℝ) + 1) * (n.choose (j + 1) : ℝ) * dg j
      ≤ ∑ s ∈ range (ρ + 1), J s * dg s := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (p + 1)) (by omega : p + 1 ≤ ρ + 1),
      ← range_eq_Ico]
    have part2 : ∑ j ∈ Ico (p + 1) (ρ + 1), ((j : ℝ) + 1) * (n.choose (j + 1) : ℝ) * dg j
        ≤ ∑ s ∈ Ico (p + 1) (ρ + 1), J s * dg s := by
      refine sum_le_sum fun j hj => ?_
      have hj1 := (mem_Ico.mp hj).1
      have hj2 := (mem_Ico.mp hj).2
      exact mul_le_mul_of_nonneg_right (hJ j hj2) (hw j (by omega) hj2)
    have part1 : θ * ((p : ℝ) + 1) * (n.choose (p + 1) : ℝ) * dg p
        ≤ ∑ s ∈ range (p + 1), J s * dg s := by
      set u : ℕ → ℝ := fun s => J s / cc s with hu_def
      have hmono : ∀ j < p, u j ≤ u (j + 1) := by
        intro j hj
        simp only [hu_def]
        rw [div_le_div_iff₀ (hccpos j (by omega)) (hccpos (j + 1) (by omega))]
        exact hu j (by omega)
      have hsum : ∑ s ∈ range (p + 1), J s * dg s = ∑ s ∈ range (p + 1), w s * u s := by
        refine sum_congr rfl fun s hs => ?_
        have : s ≤ ρ + 2 := by have := mem_range.mp hs; omega
        simp only [hw_def, hu_def]
        field_simp [(hccpos s this).ne']
      have hpiv := pivot_summation' w u p (fun j hj => hW j hj) hmono
      have hup : ((p : ℝ) + 1) * (n.choose (p + 1) : ℝ) / cc p ≤ u p := by
        simp only [hu_def]
        exact div_le_div_of_nonneg_right (hJ p (by omega)) hcp.le
      have h1 : Wp * (((p : ℝ) + 1) * (n.choose (p + 1) : ℝ) / cc p) ≤ Wp * u p :=
        mul_le_mul_of_nonneg_left hup hWp
      have h2 : θ * ((p : ℝ) + 1) * (n.choose (p + 1) : ℝ) * dg p
          = Wp * (((p : ℝ) + 1) * (n.choose (p + 1) : ℝ) / cc p) := by
        rw [← hθw]; simp only [hw_def]; field_simp
      rw [hsum, h2]
      exact le_trans h1 hpiv
    linarith
  -- Step D: the regrouped terms
  set m : ℕ → ℝ := fun s => Mq s + kap p θ s * Mg (s - 1) with hm_def
  set t : ℕ → ℝ := fun s => Tq s + kap p θ s * Tg (s - 1) with ht_def
  have hkap0 : ∀ s, 0 ≤ kap p θ s := by
    intro s; unfold kap
    split_ifs
    · exact le_refl 0
    · exact mul_nonneg hθ0 (by positivity)
    · exact Nat.cast_nonneg s
  have regroup : ∀ c : ℕ → ℝ, ∑ s ∈ range (ρ + 2), c s * (TB * m s - MB * t s)
      = ∑ s ∈ range (ρ + 2), c s * dq s + (θ * ((p : ℝ) + 1) * c (p + 1) * dg p
        + ∑ j ∈ Ico (p + 1) (ρ + 1), ((j : ℝ) + 1) * c (j + 1) * dg j) := by
    intro c
    rw [← kap_sum ρ p hp θ c dg, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by simp only [hm_def, ht_def, hdq, hdg]; ring
  -- Step E: L(r) = 0
  have hLr0 : ∑ s ∈ range (ρ + 2), ((ρ + 3).choose s : ℝ) * (TB * m s - MB * t s) = 0 := by
    rw [regroup]
    have hch : ∀ j : ℕ, ((j : ℝ) + 1) * ((ρ + 3).choose (j + 1) : ℝ) = ((ρ : ℝ) + 3) * cc j := by
      intro j
      have := Nat.add_one_mul_choose_eq (ρ + 2) j
      have h' : ((ρ + 2 + 1 : ℕ) : ℝ) * ((ρ + 2).choose j : ℝ)
          = ((ρ + 2 + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast this
      simp only [hcc]; push_cast at h'; linarith
    have s1 : θ * ((p : ℝ) + 1) * ((ρ + 3).choose (p + 1) : ℝ) * dg p = ((ρ : ℝ) + 3) * Wp := by
      rw [← hθw]; simp only [hw_def]
      have := hch p; nlinarith [this]
    have s2 : ∑ j ∈ Ico (p + 1) (ρ + 1), ((j : ℝ) + 1) * ((ρ + 3).choose (j + 1) : ℝ) * dg j
        = ((ρ : ℝ) + 3) * ∑ j ∈ Ico (p + 1) (ρ + 1), w j := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      simp only [hw_def]; rw [hch j]; ring
    have s3 : Wp + ∑ j ∈ Ico (p + 1) (ρ + 1), w j = ∑ j ∈ range (ρ + 1), w j := by
      simp only [hWp_def]
      rw [range_eq_Ico, range_eq_Ico]
      exact sum_Ico_consecutive _ (Nat.zero_le _) (by omega)
    have s4 : ∑ j ∈ range (ρ + 1), w j = dq (ρ + 2) := by
      simp only [hw_def]
      rw [eG cc (ρ + 1)]
      simp only [hdq, hcc]; rw [hKM, hKT]
    have s5 : ∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) * dq s = 0 := by
      rw [eA (fun s => ((ρ + 3).choose s : ℝ)) (ρ + 3), ← hMB, ← hTB]; ring
    rw [sum_range_succ] at s5
    have hlast : ((ρ + 3).choose (ρ + 2) : ℝ) = (ρ : ℝ) + 3 := by
      have : (ρ + 3).choose (ρ + 2) = ρ + 3 := by
        exact Nat.choose_succ_self_right (ρ + 2)
      rw [this]; push_cast; ring
    rw [hlast] at s5
    rw [s1, s2, ← mul_add, s3, s4]
    linarith
  -- apply L_nonneg
  have hLn := L_nonneg (ρ + 2) (ρ + 3) n hn (by omega) m t MB TB hMB0
    (fun s _ => add_nonneg (hMq0 s) (mul_nonneg (hkap0 s) (hMg0 _)))
    (fun s _ => add_nonneg (hq0 s) (mul_nonneg (hkap0 s) (hg0 _)))
    (fun s _ => add_le_add (hq1 s) (mul_le_mul_of_nonneg_left (hg1 _) (hkap0 s)))
    ?_ ?_
  · -- conclude
    have e : TB * ∑ s ∈ range (ρ + 2), (n.choose s : ℝ) * m s
        - MB * ∑ s ∈ range (ρ + 2), (n.choose s : ℝ) * t s
        = ∑ s ∈ range (ρ + 2), (n.choose s : ℝ) * (TB * m s - MB * t s) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
    rw [e, regroup] at hLn
    linarith
  · -- monotonicity of tail fractions along the regrouped list
    intro i hi j hj hij
    simp only [hm_def, ht_def]
    by_cases hip : i ≤ p
    · -- term i is q_i
      have ki : kap p θ i = 0 := by simp [kap, hip]
      rw [ki]; simp only [zero_mul, add_zero]
      have h1 := hq i j hij (by omega)
      by_cases hjp : j ≤ p
      · have kj : kap p θ j = 0 := by simp [kap, hjp]
        rw [kj]; simp only [zero_mul, add_zero]; exact h1
      · have h2 := hgq i (j - 1) (by omega) (by omega)
        have := mul_le_mul_of_nonneg_left h2 (hkap0 j)
        nlinarith [this, h1]
    · have hip' : p + 1 ≤ i := by omega
      by_cases hi1 : i = p + 1
      · by_cases hj1 : j = p + 1
        · subst hi1; subst hj1; exact le_refl _
        · -- term i = N = (1-θ) q_{p+1} + θ P_{p+1},  term j = P_j
          have hjp2 : p + 2 ≤ j := by omega
          have ki : kap p θ i = θ * ((p : ℝ) + 1) := by subst hi1; simp [kap]
          have kj : kap p θ j = (j : ℝ) := by
            have a1 : ¬ (j ≤ p) := by omega
            simp [kap, a1, hj1]
          rw [ki, kj]
          have hi' : i - 1 = p := by omega
          rw [hi']
          have hcast : ((p : ℝ) + 1) = (i : ℝ) := by subst hi1; push_cast; ring
          -- P_j vs q_{p+1}
          have a := hq i j hij (by omega)
          have b := hgq i (j - 1) (by omega) (by omega)
          have hPq : (Tq j + (j : ℝ) * Tg (j - 1)) * Mq i ≤ Tq i * (Mq j + (j : ℝ) * Mg (j - 1)) := by
            have := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
            nlinarith [this, a]
          -- P_j vs P_{p+1}
          have hPP := hP i j (by omega) hij hj
          rw [hi'] at hPP
          have e1 : (Tq j + (j : ℝ) * Tg (j - 1)) * (Mq i + θ * ((p : ℝ) + 1) * Mg p)
              = (1 - θ) * ((Tq j + (j : ℝ) * Tg (j - 1)) * Mq i)
                + θ * ((Tq j + (j : ℝ) * Tg (j - 1)) * (Mq i + (i : ℝ) * Mg p)) := by
            rw [← hcast]; ring
          have e2 : (Tq i + θ * ((p : ℝ) + 1) * Tg p) * (Mq j + (j : ℝ) * Mg (j - 1))
              = (1 - θ) * (Tq i * (Mq j + (j : ℝ) * Mg (j - 1)))
                + θ * ((Tq i + (i : ℝ) * Tg p) * (Mq j + (j : ℝ) * Mg (j - 1))) := by
            rw [← hcast]; ring
          rw [e1, e2]
          have := mul_le_mul_of_nonneg_left hPq (by linarith : (0 : ℝ) ≤ 1 - θ)
          have := mul_le_mul_of_nonneg_left hPP hθ0
          linarith
      · -- both are P's
        have ki : kap p θ i = (i : ℝ) := by
          have a1 : ¬ (i ≤ p) := by omega
          simp [kap, a1, hi1]
        have kj : kap p θ j = (j : ℝ) := by
          have a1 : ¬ (j ≤ p) := by omega
          have a2 : ¬ (j = p + 1) := by omega
          simp [kap, a1, a2]
        rw [ki, kj]
        exact hP i j (by omega) hij hj
  · -- L(r) = 0 in the form required
    have e : TB * ∑ s ∈ range (ρ + 2), ((ρ + 3).choose s : ℝ) * m s
        - MB * ∑ s ∈ range (ρ + 2), ((ρ + 3).choose s : ℝ) * t s
        = ∑ s ∈ range (ρ + 2), ((ρ + 3).choose s : ℝ) * (TB * m s - MB * t s) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
    linarith [hLr0, e]

/-- Existence of the pivot.  If the `w s` change sign at most once, from negative to positive,
and their total is nonnegative, there is a least `p` with `W_p ≥ 0` and `w s ≥ 0` for `s > p`,
and then all earlier partial sums are nonpositive. -/
theorem exists_pivot (ρ : ℕ) (w : ℕ → ℝ)
    (hsign : ∀ i j, i ≤ j → j < ρ + 1 → 0 < w i → 0 ≤ w j)
    (htot : 0 ≤ ∑ s ∈ range (ρ + 1), w s) :
    ∃ p, p ≤ ρ ∧ (∀ j < p, ∑ s ∈ range (j + 1), w s ≤ 0) ∧ 0 ≤ ∑ s ∈ range (p + 1), w s
      ∧ ∀ s, p < s → s < ρ + 1 → 0 ≤ w s := by
  classical
  let P : ℕ → Prop := fun k => 0 ≤ ∑ s ∈ range (k + 1), w s ∧ ∀ s, k < s → s < ρ + 1 → 0 ≤ w s
  have hPρ : P ρ := ⟨htot, fun s h1 h2 => by omega⟩
  have hex : ∃ k, P k := ⟨ρ, hPρ⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hPρ, ?_, (Nat.find_spec hex).1, (Nat.find_spec hex).2⟩
  intro j hj
  have hnot : ¬ P j := Nat.find_min hex hj
  have hjρ : j < ρ := lt_of_lt_of_le hj (Nat.find_min' hex hPρ)
  by_contra hpos
  push Not at hpos
  apply hnot
  refine ⟨hpos.le, ?_⟩
  intro s hjs hs
  by_contra hneg
  push Not at hneg
  have hall : ∀ i ∈ range (j + 1), w i ≤ 0 := by
    intro i hi
    by_contra hi'
    push Not at hi'
    have := hsign i s (by have := mem_range.mp hi; omega) hs hi'
    linarith
  have := sum_nonpos hall
  linarith

/-- **Tail inequality for paving matroids**, with the pivot produced from the ordering of the
`g_s`.  Hypotheses are exactly: the identity `q_{r-1} = ∑ C(r-1,s) g_s`; the four orderings
(`q`-chain, `g`-chain, every `g_j` against every `q_i` with `i ≤ j+1`, chain of the mixed terms
`P_s = q_s + s g_{s-1}`); and the two facts about `J_s = ∑_H C(|H|, s)`. -/
theorem paving_tail_inequality' (ρ n : ℕ) (hn : ρ + 3 ≤ n)
    (Mq Tq Mg Tg J : ℕ → ℝ) (MB TB : ℝ)
    (hMB : MB = ∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) * Mq s)
    (hTB : TB = ∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) * Tq s)
    (hKM : Mq (ρ + 2) = ∑ s ∈ range (ρ + 1), ((ρ + 2).choose s : ℝ) * Mg s)
    (hKT : Tq (ρ + 2) = ∑ s ∈ range (ρ + 1), ((ρ + 2).choose s : ℝ) * Tg s)
    (hq0 : ∀ s, 0 ≤ Tq s) (hq1 : ∀ s, Tq s ≤ Mq s)
    (hg0 : ∀ s, 0 ≤ Tg s) (hg1 : ∀ s, Tg s ≤ Mg s)
    (hq : ∀ i j, i ≤ j → j < ρ + 3 → Tq j * Mq i ≤ Tq i * Mq j)
    (hgg : ∀ i j, i ≤ j → j < ρ + 1 → Tg j * Mg i ≤ Tg i * Mg j)
    (hgq : ∀ i j, i ≤ j + 1 → j < ρ + 1 → Tg j * Mq i ≤ Tq i * Mg j)
    (hP : ∀ i j, 1 ≤ i → i ≤ j → j < ρ + 2 →
      (Tq j + (j : ℝ) * Tg (j - 1)) * (Mq i + (i : ℝ) * Mg (i - 1))
        ≤ (Tq i + (i : ℝ) * Tg (i - 1)) * (Mq j + (j : ℝ) * Mg (j - 1)))
    (hJ : ∀ s < ρ + 1, ((s : ℝ) + 1) * (n.choose (s + 1) : ℝ) ≤ J s)
    (hu : ∀ s, s + 1 < ρ + 1 →
      J s * ((ρ + 2).choose (s + 1) : ℝ) ≤ J (s + 1) * ((ρ + 2).choose s : ℝ)) :
    0 ≤ TB * (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) * Mq s + ∑ s ∈ range (ρ + 1), J s * Mg s)
        - MB * (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) * Tq s + ∑ s ∈ range (ρ + 1), J s * Tg s) := by
  have hMq0 : ∀ s, 0 ≤ Mq s := fun s => le_trans (hq0 s) (hq1 s)
  have hMg0 : ∀ s, 0 ≤ Mg s := fun s => le_trans (hg0 s) (hg1 s)
  have hMB0 : 0 ≤ MB := by
    rw [hMB]; exact sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hMq0 s)
  have hTB0 : 0 ≤ TB := by
    rw [hTB]; exact sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hq0 s)
  set w : ℕ → ℝ := fun s => ((ρ + 2).choose s : ℝ) * (TB * Mg s - MB * Tg s) with hw_def
  -- sign pattern of w
  have hsign : ∀ i j, i ≤ j → j < ρ + 1 → 0 < w i → 0 ≤ w j := by
    intro i j hij hj hwi
    have hci : (0 : ℝ) ≤ ((ρ + 2).choose i : ℝ) := Nat.cast_nonneg _
    have hdi : 0 < TB * Mg i - MB * Tg i := by
      by_contra h; push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos hci h
      simp only [hw_def] at hwi; linarith
    have hMi : 0 < Mg i := by
      rcases (hMg0 i).lt_or_eq with h | h
      · exact h
      · have h0 : Tg i = 0 := le_antisymm (by rw [h]; exact hg1 i) (hg0 i)
        rw [← h, h0] at hdi; simp at hdi
    have hc := hgg i j hij hj
    have h1 : MB * (Tg j * Mg i) ≤ MB * (Tg i * Mg j) := mul_le_mul_of_nonneg_left hc hMB0
    have h2 : 0 ≤ Mg i * (TB * Mg j - MB * Tg j) := by
      nlinarith [mul_nonneg hdi.le (hMg0 j)]
    have h3 : 0 ≤ TB * Mg j - MB * Tg j := nonneg_of_mul_nonneg_right h2 hMi
    exact mul_nonneg (Nat.cast_nonneg _) h3
  -- total of w is Δ(q_{r-1}) ≥ 0
  have htot : 0 ≤ ∑ s ∈ range (ρ + 1), w s := by
    have e : ∑ s ∈ range (ρ + 1), w s = TB * Mq (ρ + 2) - MB * Tq (ρ + 2) := by
      rw [hKM, hKT, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by simp only [hw_def]; ring
    rw [e, hTB, hMB, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_nonneg fun s hs => ?_
    have := hq s (ρ + 2) (by have := mem_range.mp hs; omega) (by omega)
    have hc : (0 : ℝ) ≤ ((ρ + 3).choose s : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hc (sub_nonneg.mpr this)]
  obtain ⟨p, hp, hW, hWp, hw⟩ := exists_pivot ρ w hsign htot
  refine paving_tail_inequality ρ n p hn hp Mq Tq Mg Tg J MB TB hMB hTB hKM hKT hq0 hq1 hg0 hg1
    hq hgq hP hW hWp ?_ hJ hu
  intro s hps hs
  have h := hw s hps hs
  have hc : (0 : ℝ) < ((ρ + 2).choose s : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : s ≤ ρ + 2)
  simp only [hw_def] at h
  exact nonneg_of_mul_nonneg_right h hc

end ChowTail

#print axioms ChowTail.tilt_cross
#print axioms ChowTail.choose_ratio_ge
#print axioms ChowTail.L_nonneg

#print axioms ChowTail.paving_tail_inequality
#print axioms ChowTail.exists_pivot
#print axioms ChowTail.paving_tail_inequality'
