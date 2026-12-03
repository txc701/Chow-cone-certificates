import Mathlib
import ChowTail.Mixed

/-!
# Layer 2c, third part: from a family to the two statements

`Fam c ε s0`: the polynomials `c s`, `s ≥ s0`, are symmetric unimodal of ambient degree `s + ε`,
have positive mass, start with `c s0 = X`, and satisfy the forward and reverse comparisons.
(`s0 = 2`, `ε = 0` for derangement polynomials; `s0 = 1`, `ε = 1` for `X` times Eulerian
polynomials.)

`Terms c ε s0 ρ q g`: `q`, `g` are the Boolean terms at rank `r = ρ + 3` built from the family:
`q 0 = S (r + ε)`, `q s = c s * S (r - s)`, `g 0 = X * S (r - 2 + ε)`,
`g s = X * c s * S (r - 2 - s)`, and both vanish for `0 < s < s0`.

Results: the four orderings assumed in `paving_tail_poly` (`Terms.hq`, `hgg`, `hgq`, `hP`), and
* `uniform_tail_family`, `uniform_vs_boolean`: the statement for uniform matroids;
* `paving_tail_family`: the statement for paving matroids, given the identity for `q (r-1)`,
  the two facts about the numbers `J`, and the regular steps of the mixed terms;
* `Fam.P_reg`: a regular step of the mixed terms from the weight inequality between masses.
-/

open Finset Polynomial

namespace ChowTail

theorem tail_zero_poly (D k : ℕ) : tail (0 : ℝ[X]) D k = 0 := by simp [tail]

theorem mass_zero_poly (D : ℕ) : mass (0 : ℝ[X]) D = 0 := by simp [mass]

theorem Narrower.zero_left (q : ℝ[X]) (D : ℕ) : Narrower 0 q D := fun k => by
  rw [tail_zero_poly, mass_zero_poly]; simp

theorem Narrower.zero_right (p : ℝ[X]) (D : ℕ) : Narrower p 0 D := fun k => by
  rw [tail_zero_poly, mass_zero_poly]; simp

/-- A chain of single steps through polynomials of positive mass gives all pairs. -/
theorem chain_of_steps (P : ℕ → ℝ[X]) (D a b : ℕ)
    (hpos : ∀ s, a ≤ s → s ≤ b → 0 < mass (P s) D)
    (hstep : ∀ s, a ≤ s → s + 1 ≤ b → Narrower (P (s + 1)) (P s) D) :
    ∀ i j, a ≤ i → i ≤ j → j ≤ b → Narrower (P j) (P i) D := by
  intro i j hi hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact Narrower.refl _ _
  | succ j hij ih =>
    intro hj
    exact Narrower.trans (hpos j (by omega) (by omega)) (hpos (j + 1) (by omega) hj).le
      (hpos i hi (by omega)).le (hstep j (by omega) hj) (ih (by omega))

/-- A family regular from `s0` on. -/
structure Fam (c : ℕ → ℝ[X]) (ε s0 : ℕ) : Prop where
  one_le : 1 ≤ s0
  eps : s0 + ε = 2
  start : c s0 = X
  su : ∀ s, s0 ≤ s → SymUnimodal (c s) (s + ε)
  pos : ∀ s, s0 ≤ s → 0 < mass (c s) (s + ε)
  fwd : ∀ s, s0 ≤ s → Narrower (c (s + 1)) ((1 + X) * c s) (s + 1 + ε)
  rev : ∀ s, s0 ≤ s → Narrower (X * c s) ((1 + X) * c (s + 1)) (s + 2 + ε)

variable {c : ℕ → ℝ[X]} {ε s0 : ℕ}

theorem Fam.q_adm (hF : Fam c ε s0) {s : ℕ} (hs : s0 ≤ s) (L : ℕ) :
    Adm (c s * S (L + 1)) (s + ε + L) :=
  (hF.su s hs).adm.mul (S_symUnimodal L).adm

theorem Fam.q_pos (hF : Fam c ε s0) {s : ℕ} (hs : s0 ≤ s) (L : ℕ) :
    0 < mass (c s * S (L + 1)) (s + ε + L) :=
  mass_mul_pos (hF.su s hs).adm (S_symUnimodal L).adm (hF.pos s hs) (mass_S_pos L)

theorem Fam.g_adm (hF : Fam c ε s0) {s : ℕ} (hs : s0 ≤ s) (L : ℕ) :
    Adm (X * c s * S (L + 1)) (2 + (s + ε) + L) :=
  (symUnimodal_X.adm.mul (hF.su s hs).adm).mul (S_symUnimodal L).adm

theorem Fam.g_pos (hF : Fam c ε s0) {s : ℕ} (hs : s0 ≤ s) (L : ℕ) :
    0 < mass (X * c s * S (L + 1)) (2 + (s + ε) + L) :=
  mass_mul_pos (symUnimodal_X.adm.mul (hF.su s hs).adm) (S_symUnimodal L).adm
    (mass_mul_pos symUnimodal_X.adm (hF.su s hs).adm (by rw [mass_X]; norm_num) (hF.pos s hs))
    (mass_S_pos L)

/-- The `q`-terms of a family become more concentrated: all pairs. -/
theorem Fam.q_chain (hF : Fam c ε s0) {s : ℕ} (hs : s0 ≤ s) :
    ∀ j L : ℕ, Narrower (c (s + j) * S (L + 1)) (c s * S (L + j + 1)) (s + ε + L + j) := by
  intro j
  induction j with
  | zero => intro L; exact Narrower.refl _ _
  | succ j ih =>
    intro L
    have h1 := q_step c ε (s + j) L (hF.su _ (by omega)) (hF.su _ (by omega))
      (hF.pos _ (by omega)) (hF.fwd _ (by omega))
    have h2 := ih (L + 1)
    have hm := hF.q_pos (s := s + j) (by omega) (L + 1)
    have hl := (hF.q_adm (s := s + j + 1) (by omega) L).mass_nonneg
    have hr := (hF.q_adm (s := s) hs (L + j + 1)).mass_nonneg
    have e : s + ε + L + (j + 1) = s + j + ε + L + 1 := by omega
    rw [e]
    refine Narrower.trans (q := c (s + j) * S (L + 2)) ?_ ?_ ?_ h1 ?_
    · rw [show s + j + ε + L + 1 = s + j + ε + (L + 1) by omega]; exact hm
    · rw [show s + j + ε + L + 1 = s + j + 1 + ε + L by omega]; exact hl
    · rw [show s + j + ε + L + 1 = s + ε + (L + j + 1) by omega]; exact hr
    · exact h2.of_eq rfl (by rw [show L + 1 + j + 1 = L + (j + 1) + 1 by omega]) (by omega)

/-- The `g`-terms of a family become more concentrated: all pairs. -/
theorem Fam.g_chain (hF : Fam c ε s0) {s : ℕ} (hs : s0 ≤ s) (j L : ℕ) :
    Narrower (X * c (s + j) * S (L + 1)) (X * c s * S (L + j + 1)) (s + ε + L + j + 2) := by
  have h := hF.q_chain hs j L
  have al := (hF.q_adm (s := s + j) (by omega) L).of_eq (by omega : s + j + ε + L = s + ε + L + j)
  have ar := (hF.q_adm hs (L + j)).of_eq (by omega : s + ε + (L + j) = s + ε + L + j)
  have h' := Narrower.mul_left al.vanish ar.vanish symUnimodal_X h
  exact h'.of_eq (by ring) (by ring) (by omega)

/-- `g_j` is at least as concentrated as `q_i` for regular `i ≤ j`. -/
theorem Fam.gq_chain (hF : Fam c ε s0) {s : ℕ} (hs : s0 ≤ s) (t L : ℕ) :
    Narrower (X * c (s + t) * S (L + 1)) (c s * S (L + t + 3)) (s + ε + L + t + 2) := by
  have h1 := gq_same c ε (s + t) L (hF.su _ (by omega))
  have h2 := hF.q_chain hs t (L + 2)
  have hm := hF.q_pos (s := s + t) (by omega) (L + 2)
  have hl := (hF.g_adm (s := s + t) (by omega) L).mass_nonneg
  have hr := (hF.q_adm hs (L + t + 2)).mass_nonneg
  refine Narrower.trans (q := c (s + t) * S (L + 3)) ?_ ?_ ?_ (h1.of_eq rfl rfl (by omega))
    (h2.of_eq rfl ?_ (by omega))
  · rw [show s + ε + L + t + 2 = s + t + ε + (L + 2) by omega]; exact hm
  · rw [show s + ε + L + t + 2 = 2 + (s + t + ε) + L by omega]; exact hl
  · rw [show s + ε + L + t + 2 = s + ε + (L + t + 2) by omega]; exact hr
  · rw [show L + 2 + t + 1 = L + t + 3 by omega]

/-- A regular step of the mixed terms, from the weight inequality between the masses
`μ_t, μ_{t+1}, μ_{t+2}` of the family (`s = t + 1`, `L = m + 3`):
`s μ_{s-1} μ_{s+1} (L-1) ≤ μ_s μ_{s+1} (L-2) + 2 (s+1) μ_s² (L-2)`. -/
theorem Fam.P_reg (hF : Fam c ε s0) (t m : ℕ) (ht : s0 ≤ t)
    (hW : ((t : ℝ) + 1) * mass (c t) (t + ε) * mass (c (t + 2)) (t + 2 + ε) * ((m : ℝ) + 2)
      ≤ mass (c (t + 1)) (t + 1 + ε) * mass (c (t + 2)) (t + 2 + ε) * ((m : ℝ) + 1)
        + 2 * ((t : ℝ) + 2) * mass (c (t + 1)) (t + 1 + ε) ^ 2 * ((m : ℝ) + 1)) :
    Narrower (c (t + 2) * S (m + 2) + ((t : ℝ) + 1 + 1) • (X * c (t + 1) * S (m + 1)))
      (c (t + 1) * S (m + 3) + ((t : ℝ) + 1) • (X * c t * S (m + 2))) (t + ε + m + 3) := by
  have h0 := hF.su t ht
  have h1 := hF.su (t + 1) (by omega)
  have h2 := hF.su (t + 2) (by omega)
  refine P_step c ε t m h0 h1 h2 (hF.pos t ht) (hF.pos (t + 1) (by omega)) (hF.fwd t ht)
    (hF.fwd (t + 1) (by omega)) ?_
  have e1 : mass (c (t + 2) * S (m + 2)) (t + ε + m + 3)
      = mass (c (t + 2)) (t + 2 + ε) * ((m : ℝ) + 2) := by
    rw [show t + ε + m + 3 = (t + 2 + ε) + (m + 1) by omega,
      mass_mul _ _ _ _ h2.vanish (S_symUnimodal (m + 1)).vanish, mass_S]
    push_cast; ring
  have e2 : mass (X * c t * S (m + 2)) (t + ε + m + 3)
      = mass (c t) (t + ε) * ((m : ℝ) + 2) := by
    rw [show t + ε + m + 3 = (2 + (t + ε)) + (m + 1) by omega,
      mass_mul _ _ _ _ (symUnimodal_X.adm.mul h0.adm).vanish (S_symUnimodal (m + 1)).vanish,
      mass_mul _ _ _ _ symUnimodal_X.vanish h0.vanish, mass_X, mass_S]
    push_cast; ring
  have e3 : mass (X * c (t + 1) * S (m + 1)) (t + ε + m + 3)
      = mass (c (t + 1)) (t + 1 + ε) * ((m : ℝ) + 1) := by
    rw [show t + ε + m + 3 = (2 + (t + 1 + ε)) + m by omega,
      mass_mul _ _ _ _ (symUnimodal_X.adm.mul h1.adm).vanish (S_symUnimodal m).vanish,
      mass_mul _ _ _ _ symUnimodal_X.vanish h1.vanish, mass_X, mass_S]
    ring
  have e4 : mass (c (t + 1) * S (m + 3)) (t + ε + m + 3)
      = mass (c (t + 1)) (t + 1 + ε) * ((m : ℝ) + 3) := by
    rw [show t + ε + m + 3 = (t + 1 + ε) + (m + 2) by omega,
      mass_mul _ _ _ _ h1.vanish (S_symUnimodal (m + 2)).vanish, mass_S]
    push_cast; ring
  rw [e1, e2, e3, e4]
  nlinarith [mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2)]

/-- The Boolean terms at rank `ρ + 3` built from a family. -/
structure Terms (c : ℕ → ℝ[X]) (ε s0 ρ : ℕ) (q g : ℕ → ℝ[X]) : Prop where
  q_zero : q 0 = S (ρ + 3 + ε)
  q_low : ∀ s, 0 < s → s < s0 → q s = 0
  q_reg : ∀ s L, s0 ≤ s → s + L = ρ + 2 → q s = c s * S (L + 1)
  g_zero : g 0 = X * S (ρ + 1 + ε)
  g_low : ∀ s, 0 < s → s < s0 → g s = 0
  g_reg : ∀ s L, s0 ≤ s → s + L = ρ → g s = X * c s * S (L + 1)

variable {ρ : ℕ} {q g : ℕ → ℝ[X]}

theorem Terms.q_first (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) :
    q s0 = X * S (ρ + 1 + ε) := by
  rw [hT.q_reg s0 (ρ + ε) le_rfl (by have := hF.eps; omega), hF.start,
    show ρ + ε + 1 = ρ + 1 + ε by omega]

theorem Terms.q_first_le (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) :
    Narrower (q s0) (q 0) (ρ + 2 + ε) := by
  rw [hT.q_first hF, hT.q_zero]
  exact (trim_two (ρ + 1 + ε)).of_eq rfl (by rw [show ρ + 1 + ε + 2 = ρ + 3 + ε by omega])
    (by omega)

theorem Terms.q_pos (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) {s : ℕ} (hs : s0 ≤ s)
    (hs' : s < ρ + 3) : 0 < mass (q s) (ρ + 2 + ε) := by
  obtain ⟨L, hL⟩ : ∃ L, s + L = ρ + 2 := ⟨ρ + 2 - s, by omega⟩
  rw [hT.q_reg s L hs hL, show ρ + 2 + ε = s + ε + L by omega]
  exact hF.q_pos hs L

theorem Terms.q_zero_pos (hT : Terms c ε s0 ρ q g) : 0 < mass (q 0) (ρ + 2 + ε) := by
  rw [hT.q_zero, show ρ + 3 + ε = ρ + 2 + ε + 1 by omega]
  exact mass_S_pos _

theorem Terms.q_mass_nonneg (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) (s : ℕ)
    (hs' : s < ρ + 3) : 0 ≤ mass (q s) (ρ + 2 + ε) := by
  by_cases hs : s0 ≤ s
  · exact (hT.q_pos hF hs hs').le
  · rcases Nat.eq_zero_or_pos s with h0 | hpos
    · rw [h0]; exact hT.q_zero_pos.le
    · rw [hT.q_low s hpos (by omega), mass_zero_poly]

theorem Terms.g_pos (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) {s : ℕ} (hs : s0 ≤ s)
    (hs' : s < ρ + 1) : 0 < mass (g s) (ρ + 2 + ε) := by
  obtain ⟨L, hL⟩ : ∃ L, s + L = ρ := ⟨ρ - s, by omega⟩
  rw [hT.g_reg s L hs hL, show ρ + 2 + ε = 2 + (s + ε) + L by omega]
  exact hF.g_pos hs L

theorem Terms.g_zero_pos (hT : Terms c ε s0 ρ q g) : 0 < mass (g 0) (ρ + 2 + ε) := by
  rw [hT.g_zero]
  have := mass_mul_pos symUnimodal_X.adm (S_symUnimodal (ρ + ε)).adm
    (by rw [mass_X]; norm_num) (mass_S_pos (ρ + ε))
  rwa [show 2 + (ρ + ε) = ρ + 2 + ε by omega, show ρ + ε + 1 = ρ + 1 + ε by omega] at this

theorem Terms.g_mass_nonneg (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) (s : ℕ)
    (hs' : s < ρ + 1) : 0 ≤ mass (g s) (ρ + 2 + ε) := by
  by_cases hs : s0 ≤ s
  · exact (hT.g_pos hF hs hs').le
  · rcases Nat.eq_zero_or_pos s with h0 | hpos
    · rw [h0]; exact hT.g_zero_pos.le
    · rw [hT.g_low s hpos (by omega), mass_zero_poly]

/-- Ordering of the `q`-terms, all pairs. -/
theorem Terms.hq (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) :
    ∀ i j, i ≤ j → j < ρ + 3 → Narrower (q j) (q i) (ρ + 2 + ε) := by
  have reg : ∀ i j, s0 ≤ i → i ≤ j → j < ρ + 3 → Narrower (q j) (q i) (ρ + 2 + ε) := by
    intro i j hi hij hj
    obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, by omega⟩
    obtain ⟨L, hL⟩ : ∃ L, i + t + L = ρ + 2 := ⟨ρ + 2 - (i + t), by omega⟩
    rw [hT.q_reg (i + t) L (by omega) hL, hT.q_reg i (L + t) hi (by omega)]
    exact (hF.q_chain hi t L).of_eq rfl rfl (by omega)
  intro i j hij hj
  by_cases hj0 : j < s0
  · rcases Nat.eq_zero_or_pos j with h0 | hpos
    · have hi : i = 0 := by omega
      rw [h0, hi]; exact Narrower.refl _ _
    · rw [hT.q_low j hpos hj0]; exact Narrower.zero_left _ _
  · push Not at hj0
    by_cases hi0 : s0 ≤ i
    · exact reg i j hi0 hij hj
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · rw [h0]
        exact Narrower.trans (hT.q_pos hF le_rfl (by omega)) (hT.q_pos hF hj0 hj).le
          hT.q_zero_pos.le (reg s0 j le_rfl hj0 hj) (hT.q_first_le hF)
      · rw [hT.q_low i hpos (by omega)]; exact Narrower.zero_right _ _

theorem Terms.g_first_le (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) (h : s0 < ρ + 1) :
    Narrower (g s0) (g 0) (ρ + 2 + ε) := by
  obtain ⟨L, hL⟩ : ∃ L, s0 + L = ρ := ⟨ρ - s0, by omega⟩
  have he := hF.eps
  rw [hT.g_reg s0 L le_rfl hL, hF.start, hT.g_zero, show ρ + 1 + ε = L + 3 by omega]
  have a1 : Adm (X * S (L + 1)) (L + 2) :=
    (symUnimodal_X.adm.mul (S_symUnimodal L).adm).of_eq (by omega)
  have h' := Narrower.mul_left a1.vanish (S_symUnimodal (L + 2)).vanish symUnimodal_X
    (trim_two (L + 1))
  exact h'.of_eq (by ring) rfl (by omega)

/-- Ordering of the `g`-terms, all pairs. -/
theorem Terms.hgg (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) :
    ∀ i j, i ≤ j → j < ρ + 1 → Narrower (g j) (g i) (ρ + 2 + ε) := by
  have reg : ∀ i j, s0 ≤ i → i ≤ j → j < ρ + 1 → Narrower (g j) (g i) (ρ + 2 + ε) := by
    intro i j hi hij hj
    obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, by omega⟩
    obtain ⟨L, hL⟩ : ∃ L, i + t + L = ρ := ⟨ρ - (i + t), by omega⟩
    rw [hT.g_reg (i + t) L (by omega) hL, hT.g_reg i (L + t) hi (by omega)]
    exact (hF.g_chain hi t L).of_eq rfl rfl (by omega)
  intro i j hij hj
  by_cases hj0 : j < s0
  · rcases Nat.eq_zero_or_pos j with h0 | hpos
    · have hi : i = 0 := by omega
      rw [h0, hi]; exact Narrower.refl _ _
    · rw [hT.g_low j hpos hj0]; exact Narrower.zero_left _ _
  · push Not at hj0
    by_cases hi0 : s0 ≤ i
    · exact reg i j hi0 hij hj
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · rw [h0]
        exact Narrower.trans (hT.g_pos hF le_rfl (by omega)) (hT.g_pos hF hj0 hj).le
          hT.g_zero_pos.le (reg s0 j le_rfl hj0 hj) (hT.g_first_le hF (by omega))
      · rw [hT.g_low i hpos (by omega)]; exact Narrower.zero_right _ _

/-- `g_j` is at least as concentrated as `q_i` for `i ≤ j + 1`. -/
theorem Terms.hgq (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) :
    ∀ i j, i ≤ j + 1 → j < ρ + 1 → Narrower (g j) (q i) (ρ + 2 + ε) := by
  intro i j hij hj
  by_cases hj0 : j < s0
  · rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]
      rcases Nat.eq_zero_or_pos i with hi | hi
      · rw [hi, hT.g_zero, hT.q_zero]
        exact (trim_two (ρ + 1 + ε)).of_eq rfl
          (by rw [show ρ + 1 + ε + 2 = ρ + 3 + ε by omega]) (by omega)
      · have hi1 : i = 1 := by omega
        rw [hi1]
        by_cases h1 : 1 < s0
        · rw [hT.q_low 1 (by omega) h1]; exact Narrower.zero_right _ _
        · have hs1 : s0 = 1 := by have := hF.one_le; omega
          have hq1 := hT.q_first hF
          rw [hs1] at hq1
          rw [hq1, hT.g_zero]; exact Narrower.refl _ _
    · rw [hT.g_low j hpos hj0]; exact Narrower.zero_left _ _
  · push Not at hj0
    obtain ⟨L, hL⟩ : ∃ L, j + L = ρ := ⟨ρ - j, by omega⟩
    rcases Nat.lt_or_ge j i with hlt | hge
    · have hi1 : i = j + 1 := by omega
      rw [hi1, hT.g_reg j L hj0 hL, hT.q_reg (j + 1) (L + 1) (by omega) (by omega)]
      exact (gq_next c ε j L (hF.su j hj0) (hF.su (j + 1) (by omega))
        (hF.pos (j + 1) (by omega)) (hF.rev j hj0)).of_eq rfl rfl (by omega)
    · have h1 : Narrower (g j) (q j) (ρ + 2 + ε) := by
        rw [hT.g_reg j L hj0 hL, hT.q_reg j (L + 2) hj0 (by omega)]
        exact (gq_same c ε j L (hF.su j hj0)).of_eq rfl rfl (by omega)
      exact Narrower.trans (hT.q_pos hF hj0 (by omega)) (hT.g_pos hF hj0 hj).le
        (hT.q_mass_nonneg hF i (by omega)) h1 (hT.hq hF i j hge (by omega))

/-- Ordering of the mixed terms `P_s = q_s + s g_{s-1}`, all pairs, given the regular steps. -/
theorem Terms.hP (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g)
    (hPreg : ∀ s, s0 < s → s + 2 < ρ + 3 →
      Narrower (q (s + 1) + ((s : ℝ) + 1) • g s) (q s + (s : ℝ) • g (s - 1)) (ρ + 2 + ε)) :
    ∀ i j, 1 ≤ i → i ≤ j → j < ρ + 2 →
      Narrower (q j + (j : ℝ) • g (j - 1)) (q i + (i : ℝ) • g (i - 1)) (ρ + 2 + ε) := by
  have hqg : q s0 = g 0 := by rw [hT.q_first hF, hT.g_zero]
  have h1le := hF.one_le
  have heps := hF.eps
  have key := chain_of_steps (fun s => q s + (s : ℝ) • g (s - 1)) (ρ + 2 + ε) 1 (ρ + 1) ?_ ?_
  · intro i j hi hij hj
    exact key i j hi hij (by omega)
  · -- positive masses
    intro s hs1 hs2
    show 0 < mass (q s + (s : ℝ) • g (s - 1)) (ρ + 2 + ε)
    rw [mass_add, mass_smul]
    have hg := hT.g_mass_nonneg hF (s - 1) (by omega)
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
    by_cases hs : s0 ≤ s
    · have := hT.q_pos hF hs (by omega)
      nlinarith [mul_nonneg hs0 hg]
    · have h1 : s = 1 := by omega
      subst h1
      have : mass (g (1 - 1)) (ρ + 2 + ε) = mass (g 0) (ρ + 2 + ε) := rfl
      rw [hT.q_low 1 (by omega) (by omega), mass_zero_poly, this]
      have := hT.g_zero_pos (c := c) (ε := ε) (s0 := s0) (ρ := ρ) (q := q) (g := g)
      simp only [Nat.cast_one, one_mul, zero_add]; exact this
  · -- single steps
    intro s hs1 hs2
    show Narrower (q (s + 1) + ((s + 1 : ℕ) : ℝ) • g (s + 1 - 1)) (q s + (s : ℝ) • g (s - 1))
      (ρ + 2 + ε)
    rw [Nat.add_sub_cancel]
    push_cast
    rcases Nat.lt_trichotomy s s0 with hlt | heq | hgt
    · -- s = 1, s0 = 2: both sides are g 0
      have h1 : s = 1 := by omega
      subst h1
      have h2 : s0 = 1 + 1 := by have := hF.eps; omega
      have hg0 : g (1 - 1) = g 0 := rfl
      rw [hg0, hT.q_low 1 (by omega) (by omega), hT.g_low 1 (by omega) (by omega), ← h2, hqg]
      refine Narrower.add (Narrower.add_right (Narrower.zero_right _ _)
        (Narrower.smul_right _ (by positivity) (Narrower.refl _ _)))
        (Narrower.smul_left _ (by positivity) (Narrower.zero_left _ _))
    · -- s = s0: the first regular step
      subst heq
      have hA : Narrower (q (s + 1) + ((s : ℝ) + 1) • g s) (g 0) (ρ + 2 + ε) := by
        refine Narrower.add ?_ (Narrower.smul_left _ (by positivity) ?_)
        · rw [← hqg]; exact hT.hq hF s (s + 1) (by omega) (by omega)
        · exact hT.hgg hF 0 s (by omega) (by omega)
      refine Narrower.add_right ?_ (Narrower.smul_right _ (by positivity) ?_)
      · rw [hqg]; exact hA
      · rcases Nat.lt_or_ge 1 s with h1 | h1
        · rw [hT.g_low (s - 1) (by omega) (by omega)]; exact Narrower.zero_right _ _
        · have : s - 1 = 0 := by omega
          rw [this]; exact hA
    · exact hPreg s hgt (by omega)

/-- **Uniform matroids**: one more element makes the polynomial more concentrated. -/
theorem uniform_tail_family (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) (n : ℕ) :
    Narrower (∑ s ∈ range (ρ + 3), ((n + 1).choose s : ℝ) • q s)
      (∑ s ∈ range (ρ + 3), (n.choose s : ℝ) • q s) (ρ + 2 + ε) :=
  uniform_tail_poly (ρ + 3) n (ρ + 2 + ε) q (hT.hq hF)

theorem uniform_mass_pos (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) (n : ℕ) :
    0 < mass (∑ s ∈ range (ρ + 3), (n.choose s : ℝ) • q s) (ρ + 2 + ε) := by
  rw [mass_sum]
  refine sum_pos' (fun s hs => ?_) ⟨0, mem_range.mpr (by omega), ?_⟩
  · rw [mass_smul]
    exact mul_nonneg (by positivity) (hT.q_mass_nonneg hF s (mem_range.mp hs))
  · rw [mass_smul, Nat.choose_zero_right]
    simpa using hT.q_zero_pos

/-- **Uniform matroids**: the polynomial of `U_{r,n}` is at least as concentrated as that of the
Boolean matroid `U_{r,r}`, for every `n ≥ r = ρ + 3`. -/
theorem uniform_vs_boolean (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) (n : ℕ)
    (hn : ρ + 3 ≤ n) :
    Narrower (∑ s ∈ range (ρ + 3), (n.choose s : ℝ) • q s)
      (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • q s) (ρ + 2 + ε) := by
  induction n, hn using Nat.le_induction with
  | base => exact Narrower.refl _ _
  | succ n hn ih =>
    exact Narrower.trans (uniform_mass_pos hF hT n) (uniform_mass_pos hF hT (n + 1)).le
      (uniform_mass_pos hF hT (ρ + 3)).le (uniform_tail_family hF hT n) ih

/-- **Paving matroids**: for a family, the polynomial `∑ C(n,s) q_s + ∑ J_s g_s` is at least as
concentrated as the Boolean polynomial `∑ C(r,s) q_s`. -/
theorem paving_tail_family (hF : Fam c ε s0) (hT : Terms c ε s0 ρ q g) (n : ℕ) (hn : ρ + 3 ≤ n)
    (J : ℕ → ℝ)
    (hq0 : ∀ s i, 0 ≤ (q s).coeff i) (hg0 : ∀ s i, 0 ≤ (g s).coeff i)
    (hK : q (ρ + 2) = ∑ s ∈ range (ρ + 1), ((ρ + 2).choose s : ℝ) • g s)
    (hPreg : ∀ s, s0 < s → s + 2 < ρ + 3 →
      Narrower (q (s + 1) + ((s : ℝ) + 1) • g s) (q s + (s : ℝ) • g (s - 1)) (ρ + 2 + ε))
    (hJ : ∀ s < ρ + 1, ((s : ℝ) + 1) * (n.choose (s + 1) : ℝ) ≤ J s)
    (hu : ∀ s, s + 1 < ρ + 1 →
      J s * ((ρ + 2).choose (s + 1) : ℝ) ≤ J (s + 1) * ((ρ + 2).choose s : ℝ)) :
    Narrower (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • q s + ∑ s ∈ range (ρ + 1), J s • g s)
      (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • q s) (ρ + 2 + ε) :=
  paving_tail_poly ρ n hn (ρ + 2 + ε) q g J hK hq0 hg0 (hT.hq hF) (hT.hgg hF) (hT.hgq hF)
    (hT.hP hF hPreg) hJ hu

end ChowTail

#print axioms ChowTail.Fam.P_reg
#print axioms ChowTail.uniform_vs_boolean
#print axioms ChowTail.paving_tail_family
