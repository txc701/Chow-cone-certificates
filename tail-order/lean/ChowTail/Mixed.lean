import Mathlib
import ChowTail.Chain

/-!
# Layer 2c, second part: the step of the mixed terms

`mixed_cross` is the mixed-term lemma in cross-multiplied form, with no division: four terms
`q_s, g_s, g_{s-1}, q_{s+1}` with masses `A, G, G', A'` and tail masses `tq, tg, tg', tq'`.
`mixed_step` is the same for polynomials, and `P_step` instantiates it for a family `c`
satisfying the forward comparison, with `P_s = q_s + s g_{s-1}`.

The weight hypothesis `hW` is `1 - w ≥ a (1 - w')` of the paper, cleared of denominators:
`A' * (s * G') ≤ G * A' + (A + G) * ((s + 1) * G)`.
-/

open Finset Polynomial

namespace ChowTail

/-- Mixed-term lemma, cross-multiplied.  Hypotheses: `g_s` at least as concentrated as `q_s`
(`hb`) and as `g_{s-1}` (`ha`); `q_{s+1}` at least as concentrated as `q_s + g_s` (`hc`); the
weight inequality (`hW`).  Conclusion: `q_{s+1} + (s+1) g_s` is at least as concentrated as
`q_s + s g_{s-1}`. -/
theorem mixed_cross (tq tg tg' tq' A G G' A' s : ℝ)
    (hA : 0 < A) (hG : 0 < G) (hG' : 0 ≤ G') (hA' : 0 ≤ A') (hs : 0 ≤ s)
    (hb : tg * A ≤ tq * G) (ha : tg * G' ≤ tg' * G) (hc : tq' * (A + G) ≤ (tq + tg) * A')
    (hW : A' * (s * G') ≤ G * A' + (A + G) * ((s + 1) * G)) :
    (tq' + (s + 1) * tg) * (A + s * G') ≤ (tq + s * tg') * (A' + (s + 1) * G) := by
  have hAG : 0 < A + G := by linarith
  have hAsG : 0 ≤ A + s * G' := by nlinarith [mul_nonneg hs hG']
  have hZ : 0 ≤ A' + (s + 1) * G := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + 1) hG.le]
  -- Δ = Z (A + G) - A' (A + s G') ≥ 0
  have hΔ : 0 ≤ (A' + (s + 1) * G) * (A + G) - A' * (A + s * G') := by nlinarith [hW]
  have h1 : tq' * (A + G) * (A + s * G') ≤ (tq + tg) * A' * (A + s * G') :=
    mul_le_mul_of_nonneg_right hc hAsG
  have h1' := mul_le_mul_of_nonneg_left h1 hG.le
  have h2 : tg * A * ((A' + (s + 1) * G) * (A + G) - A' * (A + s * G'))
      ≤ tq * G * ((A' + (s + 1) * G) * (A + G) - A' * (A + s * G')) :=
    mul_le_mul_of_nonneg_right hb hΔ
  have h3 : tg * G' * (s * ((A' + (s + 1) * G) * (A + G)))
      ≤ tg' * G * (s * ((A' + (s + 1) * G) * (A + G))) :=
    mul_le_mul_of_nonneg_right ha (mul_nonneg hs (mul_nonneg hZ hAG.le))
  have key : G * (A + G) * ((tq' + (s + 1) * tg) * (A + s * G'))
      ≤ G * (A + G) * ((tq + s * tg') * (A' + (s + 1) * G)) := by
    linarith [h1', h2, h3]
  exact le_of_mul_le_mul_left key (mul_pos hG hAG)

/-- Mixed-term lemma for polynomials. -/
theorem mixed_step {qs gs gp qn : ℝ[X]} {D : ℕ} (s : ℝ) (hs : 0 ≤ s)
    (hq : 0 < mass qs D) (hg : 0 < mass gs D) (hgp : 0 ≤ mass gp D) (hqn : 0 ≤ mass qn D)
    (ha : Narrower gs gp D) (hb : Narrower gs qs D) (hc : Narrower qn (qs + gs) D)
    (hW : mass qn D * (s * mass gp D)
      ≤ mass gs D * mass qn D + (mass qs D + mass gs D) * ((s + 1) * mass gs D)) :
    Narrower (qn + (s + 1) • gs) (qs + s • gp) D := by
  intro k
  rw [tail_add, tail_smul, mass_add, mass_smul, tail_add, tail_smul, mass_add, mass_smul]
  have hck := hc k
  rw [tail_add, mass_add] at hck
  exact mixed_cross (tail qs D k) (tail gs D k) (tail gp D k) (tail qn D k)
    (mass qs D) (mass gs D) (mass gp D) (mass qn D) s hq hg hgp hqn hs (hb k) (ha k) hck hW

/-- `q_{s+1}` is at least as concentrated as `q_s + g_s`: the forward comparison multiplied by
`S (m+2)`, with `(1 + X) S (m+2) = S (m+3) + X S (m+1)`. -/
theorem q_next_le_sum (c : ℕ → ℝ[X]) (ε s m : ℕ)
    (h0 : SymUnimodal (c s) (s + ε)) (h1 : SymUnimodal (c (s + 1)) (s + 1 + ε))
    (hF1 : Narrower (c (s + 1)) ((1 + X) * c s) (s + 1 + ε)) :
    Narrower (c (s + 1) * S (m + 2)) (c s * S (m + 3) + X * c s * S (m + 1)) (s + ε + m + 2) := by
  have a1 : Adm ((1 + X) * c s) (s + 1 + ε) :=
    (symUnimodal_one_add_X.adm.mul h0.adm).of_eq (by omega)
  have hA := Narrower.mul_right h1.vanish a1.vanish (S_symUnimodal (m + 1)) hF1
  refine hA.of_eq rfl ?_ (by omega)
  have e := one_add_X_mul_S (m + 1)
  calc (1 + X) * c s * S (m + 1 + 1) = c s * ((1 + X) * S (m + 1 + 1)) := by ring
    _ = c s * (S (m + 1 + 2) + X * S (m + 1)) := by rw [e]
    _ = c s * S (m + 3) + X * c s * S (m + 1) := by ring

/-- **Step of the chain of mixed terms** `P_s = q_s + s g_{s-1}`, for a family satisfying the
forward comparison at `t` and `t + 1`.  Here `s = t + 1`, `L = m + 3`, and
`q_s = c (t+1) S (m+3)`, `g_s = X c (t+1) S (m+1)`, `g_{s-1} = X c t S (m+2)`,
`q_{s+1} = c (t+2) S (m+2)`. -/
theorem P_step (c : ℕ → ℝ[X]) (ε t m : ℕ)
    (h0 : SymUnimodal (c t) (t + ε)) (h1 : SymUnimodal (c (t + 1)) (t + 1 + ε))
    (h2 : SymUnimodal (c (t + 2)) (t + 2 + ε))
    (hp0 : 0 < mass (c t) (t + ε)) (hp1 : 0 < mass (c (t + 1)) (t + 1 + ε))
    (hF1 : Narrower (c (t + 1)) ((1 + X) * c t) (t + 1 + ε))
    (hF1' : Narrower (c (t + 2)) ((1 + X) * c (t + 1)) (t + 2 + ε))
    (hW : mass (c (t + 2) * S (m + 2)) (t + ε + m + 3)
        * (((t : ℝ) + 1) * mass (X * c t * S (m + 2)) (t + ε + m + 3))
      ≤ mass (X * c (t + 1) * S (m + 1)) (t + ε + m + 3) * mass (c (t + 2) * S (m + 2)) (t + ε + m + 3)
        + (mass (c (t + 1) * S (m + 3)) (t + ε + m + 3)
            + mass (X * c (t + 1) * S (m + 1)) (t + ε + m + 3))
          * (((t : ℝ) + 1 + 1) * mass (X * c (t + 1) * S (m + 1)) (t + ε + m + 3))) :
    Narrower (c (t + 2) * S (m + 2) + ((t : ℝ) + 1 + 1) • (X * c (t + 1) * S (m + 1)))
      (c (t + 1) * S (m + 3) + ((t : ℝ) + 1) • (X * c t * S (m + 2))) (t + ε + m + 3) := by
  -- admissibility and masses
  have aq : Adm (c (t + 1) * S (m + 3)) (t + ε + m + 3) :=
    (h1.adm.mul (S_symUnimodal (m + 2)).adm).of_eq (by omega)
  have ag : Adm (X * c (t + 1) * S (m + 1)) (t + ε + m + 3) :=
    ((symUnimodal_X.adm.mul h1.adm).mul (S_symUnimodal m).adm).of_eq (by omega)
  have agp : Adm (X * c t * S (m + 2)) (t + ε + m + 3) :=
    ((symUnimodal_X.adm.mul h0.adm).mul (S_symUnimodal (m + 1)).adm).of_eq (by omega)
  have aqn : Adm (c (t + 2) * S (m + 2)) (t + ε + m + 3) :=
    (h2.adm.mul (S_symUnimodal (m + 1)).adm).of_eq (by omega)
  have hq : 0 < mass (c (t + 1) * S (m + 3)) (t + ε + m + 3) := by
    have := mass_mul_pos h1.adm (S_symUnimodal (m + 2)).adm hp1 (mass_S_pos (m + 2))
    rwa [show t + 1 + ε + (m + 2) = t + ε + m + 3 by omega] at this
  have hg : 0 < mass (X * c (t + 1) * S (m + 1)) (t + ε + m + 3) := by
    have hx := mass_mul_pos symUnimodal_X.adm h1.adm (by rw [mass_X]; norm_num) hp1
    have := mass_mul_pos (symUnimodal_X.adm.mul h1.adm) (S_symUnimodal m).adm hx (mass_S_pos m)
    rwa [show 2 + (t + 1 + ε) + m = t + ε + m + 3 by omega] at this
  -- the three comparisons
  have ha : Narrower (X * c (t + 1) * S (m + 1)) (X * c t * S (m + 2)) (t + ε + m + 3) :=
    (g_step c ε t m h0 h1 hp0 hF1).of_eq (by ring) (by ring) rfl
  have hb : Narrower (X * c (t + 1) * S (m + 1)) (c (t + 1) * S (m + 3)) (t + ε + m + 3) :=
    (gq_same c ε (t + 1) m h1).of_eq rfl rfl (by omega)
  have hc : Narrower (c (t + 2) * S (m + 2))
      (c (t + 1) * S (m + 3) + X * c (t + 1) * S (m + 1)) (t + ε + m + 3) :=
    (q_next_le_sum c ε (t + 1) m h1 h2 hF1').of_eq rfl rfl (by omega)
  exact mixed_step ((t : ℝ) + 1) (by positivity) hq hg agp.mass_nonneg aqn.mass_nonneg ha hb hc hW

end ChowTail

#print axioms ChowTail.mixed_cross
#print axioms ChowTail.mixed_step
#print axioms ChowTail.P_step
