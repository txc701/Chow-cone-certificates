import Mathlib
import ChowTail.Corollaries

/-!
# The two facts about `J_s` from a family of blocks

For a finite family `H` of subsets (the hyperplanes of a paving matroid) put
`Jsum H s = ∑_{h ∈ H} C(|h|, s)`.

* `Jsum_ratio`: if every block has at least `m` elements then
  `J_s C(m, s+1) ≤ J_{s+1} C(m, s)`.
* `Jsum_lower`: if every `s`-subset of the ground set lies in at least `n - s` blocks then
  `(s + 1) C(n, s+1) ≤ J_s` (double counting of pairs `A ⊆ h`).

`paving_tail_ordinary_sets`, `paving_tail_augmented_sets`: the statement for paving matroids
with the hypotheses expressed on the family of blocks: every block has at least `r - 1`
elements, and every set `A` of at most `r - 3` elements lies in at least `n - |A|` blocks.
-/

open Finset Polynomial

namespace ChowTail

variable {α : Type*} [DecidableEq α]

/-- `J_s = ∑_H C(|H|, s)`. -/
def Jsum (H : Finset (Finset α)) (s : ℕ) : ℕ := ∑ h ∈ H, h.card.choose s

theorem choose_cross (m h s : ℕ) (hmh : m ≤ h) :
    h.choose s * m.choose (s + 1) ≤ h.choose (s + 1) * m.choose s := by
  have e1 := Nat.choose_succ_right_eq h s
  have e2 := Nat.choose_succ_right_eq m s
  have hle : m - s ≤ h - s := Nat.sub_le_sub_right hmh s
  have key : h.choose s * m.choose (s + 1) * (s + 1)
      ≤ h.choose (s + 1) * m.choose s * (s + 1) := by
    calc h.choose s * m.choose (s + 1) * (s + 1)
        = h.choose s * (m.choose (s + 1) * (s + 1)) := by ring
      _ = h.choose s * (m.choose s * (m - s)) := by rw [e2]
      _ ≤ h.choose s * (m.choose s * (h - s)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
      _ = (h.choose s * (h - s)) * m.choose s := by ring
      _ = (h.choose (s + 1) * (s + 1)) * m.choose s := by rw [e1]
      _ = h.choose (s + 1) * m.choose s * (s + 1) := by ring
  exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos s)

omit [DecidableEq α] in
theorem Jsum_ratio (H : Finset (Finset α)) (m s : ℕ) (hsize : ∀ h ∈ H, m ≤ h.card) :
    Jsum H s * m.choose (s + 1) ≤ Jsum H (s + 1) * m.choose s := by
  unfold Jsum
  rw [sum_mul, sum_mul]
  exact sum_le_sum fun h hh => choose_cross m h.card s (hsize h hh)

/-- Double counting of the pairs `(A, h)` with `A ⊆ h`, `|A| = s`. -/
theorem Jsum_eq_count [Fintype α] (H : Finset (Finset α)) (s : ℕ) :
    Jsum H s = ∑ A ∈ powersetCard s (univ : Finset α), (H.filter (fun h => A ⊆ h)).card := by
  unfold Jsum
  have e1 : ∀ h ∈ H, h.card.choose s
      = ∑ A ∈ powersetCard s (univ : Finset α), (if A ⊆ h then 1 else 0) := by
    intro h _
    rw [← card_filter, ← card_powersetCard s h]
    congr 1
    ext A
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    tauto
  rw [sum_congr rfl e1, sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [card_filter]

theorem Jsum_lower [Fintype α] (H : Finset (Finset α)) (s : ℕ)
    (hDW : ∀ A : Finset α, A.card = s →
      Fintype.card α - s ≤ (H.filter (fun h => A ⊆ h)).card) :
    (s + 1) * (Fintype.card α).choose (s + 1) ≤ Jsum H s := by
  rw [Jsum_eq_count]
  calc (s + 1) * (Fintype.card α).choose (s + 1)
      = (Fintype.card α).choose s * (Fintype.card α - s) := by
        rw [mul_comm, Nat.choose_succ_right_eq]
    _ = ∑ _A ∈ powersetCard s (univ : Finset α), (Fintype.card α - s) := by
        rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]
    _ ≤ _ := sum_le_sum fun A hA => hDW A (mem_powersetCard.mp hA).2

/-- **Paving matroids, ordinary case, hypotheses on the family of hyperplanes.**
`α` is the ground set (`n` points), `H` the family of hyperplanes of a paving matroid of rank
`r = ρ + 3`. -/
theorem paving_tail_ordinary_sets [Fintype α] (ρ : ℕ) (hn : ρ + 3 ≤ Fintype.card α)
    (H : Finset (Finset α)) (hsize : ∀ h ∈ H, ρ + 2 ≤ h.card)
    (hDW : ∀ A : Finset α, A.card ≤ ρ →
      Fintype.card α - A.card ≤ (H.filter (fun h => A ⊆ h)).card) :
    Narrower
      (∑ s ∈ range (ρ + 2), ((Fintype.card α).choose s : ℝ) • qOrd (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), (Jsum H s : ℝ) • gOrd (ρ + 3) s)
      (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qOrd (ρ + 3) s) (ρ + 2) := by
  refine paving_tail_ordinary ρ (Fintype.card α) hn (fun s => (Jsum H s : ℝ)) ?_ ?_
  · intro s hs
    have h := Jsum_lower H s (fun A hA => by rw [← hA]; exact hDW A (by omega))
    exact_mod_cast h
  · intro s _
    have h := Jsum_ratio H (ρ + 2) s hsize
    exact_mod_cast h

/-- **Paving matroids, augmented case, hypotheses on the family of hyperplanes.** -/
theorem paving_tail_augmented_sets [Fintype α] (ρ : ℕ) (hn : ρ + 3 ≤ Fintype.card α)
    (H : Finset (Finset α)) (hsize : ∀ h ∈ H, ρ + 2 ≤ h.card)
    (hDW : ∀ A : Finset α, A.card ≤ ρ →
      Fintype.card α - A.card ≤ (H.filter (fun h => A ⊆ h)).card) :
    Narrower
      (∑ s ∈ range (ρ + 2), ((Fintype.card α).choose s : ℝ) • qAug (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), (Jsum H s : ℝ) • gAug (ρ + 3) s)
      (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qAug (ρ + 3) s) (ρ + 3) := by
  refine paving_tail_augmented ρ (Fintype.card α) hn (fun s => (Jsum H s : ℝ)) ?_ ?_
  · intro s hs
    have h := Jsum_lower H s (fun A hA => by rw [← hA]; exact hDW A (by omega))
    exact_mod_cast h
  · intro s _
    have h := Jsum_ratio H (ρ + 2) s hsize
    exact_mod_cast h

end ChowTail

#print axioms ChowTail.Jsum_ratio
#print axioms ChowTail.Jsum_lower
#print axioms ChowTail.paving_tail_ordinary_sets
#print axioms ChowTail.paving_tail_augmented_sets
