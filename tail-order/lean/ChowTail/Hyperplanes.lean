import Mathlib
import ChowTail.SetSystem

/-!
# Hyperplanes through a small set, from the axioms of a paving matroid

`PavingBlocks H t`: the family `H` of subsets of a finite type `α` is a `t`-partition, that is,
the family of hyperplanes of a paving matroid of rank `t + 1` on `α`:
every block has at least `t` elements, no block is the whole ground set, and every `t`-subset
lies in exactly one block.

`PavingBlocks.count`: if `|A| + 2 ≤ t`, at least `n - |A|` blocks contain `A`.
For `|A| = t - 2` the blocks through `A` are the lines of a linear space on the points outside
`A`, and the statement is the theorem of de Bruijn and Erdős (`Configuration.HasLines.card_le`
in Mathlib).  For smaller `A` one adds a point `x` outside a block through `A` and counts that
block separately.

`paving_tail_ordinary_blocks`, `paving_tail_augmented_blocks`: the statement for paving
matroids with no hypothesis other than `PavingBlocks H (r - 1)`.
-/

open Finset Polynomial

namespace ChowTail

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A `t`-partition: the hyperplanes of a paving matroid of rank `t + 1`. -/
structure PavingBlocks (H : Finset (Finset α)) (t : ℕ) : Prop where
  size : ∀ h ∈ H, t ≤ h.card
  proper : ∀ h ∈ H, h ≠ univ
  cover : ∀ T : Finset α, T.card = t → ∃ h ∈ H, T ⊆ h
  unique : ∀ T : Finset α, T.card = t → ∀ h₁ ∈ H, ∀ h₂ ∈ H, T ⊆ h₁ → T ⊆ h₂ → h₁ = h₂

/-- Points outside `A`. -/
def CPt (A : Finset α) : Type _ := {x : α // x ∈ Aᶜ}

/-- Blocks through `A`. -/
def CLn (H : Finset (Finset α)) (A : Finset α) : Type _ :=
  {h : Finset α // h ∈ H.filter (fun h => A ⊆ h)}

noncomputable instance (A : Finset α) : Fintype (CPt A) :=
  inferInstanceAs (Fintype {x : α // x ∈ Aᶜ})

noncomputable instance (H : Finset (Finset α)) (A : Finset α) : Fintype (CLn H A) :=
  inferInstanceAs (Fintype {h : Finset α // h ∈ H.filter (fun h => A ⊆ h)})

instance (H : Finset (Finset α)) (A : Finset α) : Membership (CPt A) (CLn H A) :=
  ⟨fun l p => p.1 ∈ l.1⟩

theorem card_CPt (A : Finset α) : Fintype.card (CPt A) = Fintype.card α - A.card := by
  show Fintype.card {x : α // x ∈ Aᶜ} = _
  rw [Fintype.card_coe, card_compl]

omit [Fintype α] in
theorem card_CLn (H : Finset (Finset α)) (A : Finset α) :
    Fintype.card (CLn H A) = (H.filter (fun h => A ⊆ h)).card := by
  show Fintype.card {h : Finset α // h ∈ H.filter (fun h => A ⊆ h)} = _
  rw [Fintype.card_coe]

/-- The case `|A| = t - 2`: the theorem of de Bruijn and Erdős for the blocks through `A`. -/
theorem PavingBlocks.count_base {H : Finset (Finset α)} {t : ℕ} (hP : PavingBlocks H t)
    (hn : t ≤ Fintype.card α) (A : Finset α) (hA : A.card + 2 = t) :
    Fintype.card α - A.card ≤ (H.filter (fun h => A ⊆ h)).card := by
  classical
  have notA : ∀ p : CPt A, p.1 ∉ A := fun p => mem_compl.mp p.2
  have blk : ∀ l : CLn H A, l.1 ∈ H ∧ A ⊆ l.1 := fun l => mem_filter.mp l.2
  -- two distinct points outside `A` span a `t`-set together with `A`
  have pair : ∀ p₁ p₂ : CPt A, p₁ ≠ p₂ → (insert p₁.1 (insert p₂.1 A)).card = t := by
    intro p₁ p₂ hne
    have h2 : p₂.1 ∉ A := notA p₂
    have h1 : p₁.1 ∉ insert p₂.1 A := by
      rw [mem_insert]
      rintro (h | h)
      · exact hne (Subtype.ext h)
      · exact notA p₁ h
    rw [card_insert_of_notMem h1, card_insert_of_notMem h2]; omega
  have uniq : ∀ (p₁ p₂ : CPt A) (l₁ l₂ : CLn H A), p₁ ≠ p₂ →
      p₁.1 ∈ l₁.1 → p₂.1 ∈ l₁.1 → p₁.1 ∈ l₂.1 → p₂.1 ∈ l₂.1 → l₁ = l₂ := by
    intro p₁ p₂ l₁ l₂ hne h11 h21 h12 h22
    apply Subtype.ext
    refine hP.unique _ (pair p₁ p₂ hne) _ (blk l₁).1 _ (blk l₂).1 ?_ ?_
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact h11
      · rcases mem_insert.mp hy with rfl | hy
        · exact h21
        · exact (blk l₁).2 hy
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact h12
      · rcases mem_insert.mp hy with rfl | hy
        · exact h22
        · exact (blk l₂).2 hy
  have line : ∀ p₁ p₂ : CPt A, p₁ ≠ p₂ → ∃ l : CLn H A, p₁.1 ∈ l.1 ∧ p₂.1 ∈ l.1 := by
    intro p₁ p₂ hne
    obtain ⟨h, hh, hT⟩ := hP.cover _ (pair p₁ p₂ hne)
    refine ⟨⟨h, mem_filter.mpr ⟨hh, fun y hy =>
      hT (mem_insert_of_mem (mem_insert_of_mem hy))⟩⟩, ?_, ?_⟩
    · exact hT (mem_insert_self _ _)
    · exact hT (mem_insert_of_mem (mem_insert_self _ _))
  have point_off : ∀ l : CLn H A, ∃ p : CPt A, p.1 ∉ l.1 := by
    intro l
    obtain ⟨x, hx⟩ : ∃ x, x ∉ l.1 := by
      by_contra hcon
      push Not at hcon
      exact hP.proper _ (blk l).1 (eq_univ_of_forall hcon)
    exact ⟨⟨x, mem_compl.mpr fun hxA => hx ((blk l).2 hxA)⟩, hx⟩
  have two_pts : ∀ p : CPt A, ∃ q : CPt A, q ≠ p := by
    intro p
    have hc : 1 < (Aᶜ).card := by rw [card_compl]; omega
    obtain ⟨y, hy, hne⟩ := exists_mem_ne hc p.1
    exact ⟨⟨y, hy⟩, fun h => hne (congrArg Subtype.val h)⟩
  have line_off : ∀ p : CPt A, ∃ l : CLn H A, p.1 ∉ l.1 := by
    intro p
    obtain ⟨q, hq⟩ := two_pts p
    obtain ⟨l₁, hq1, hp1⟩ := line q p hq
    obtain ⟨z, hz⟩ := point_off l₁
    have hzq : z ≠ q := fun h => hz (h ▸ hq1)
    obtain ⟨l₂, hz2, hq2⟩ := line z q hzq
    refine ⟨l₂, fun hp2 => ?_⟩
    have hl := uniq q p l₁ l₂ hq hq1 hp1 hq2 hp2
    exact hz (hl ▸ hz2)
  letI : Configuration.HasLines (CPt A) (CLn H A) :=
    { exists_point := point_off
      exists_line := line_off
      eq_or_eq := by
        intro p₁ p₂ l₁ l₂ h11 h21 h12 h22
        by_cases hne : p₁ = p₂
        · exact Or.inl hne
        · exact Or.inr (uniq p₁ p₂ l₁ l₂ hne h11 h21 h12 h22)
      mkLine := fun {p₁ p₂} hne => (line p₁ p₂ hne).choose
      mkLine_ax := fun {p₁ p₂} hne => (line p₁ p₂ hne).choose_spec }
  have key := Configuration.HasLines.card_le (CPt A) (CLn H A)
  rw [card_CPt, card_CLn] at key
  exact key

/-- **Hyperplanes through a set.**  In a `t`-partition on `n ≥ t` points, a set `A` with
`|A| + 2 ≤ t` lies in at least `n - |A|` blocks. -/
theorem PavingBlocks.count {H : Finset (Finset α)} {t : ℕ} (hP : PavingBlocks H t)
    (hn : t ≤ Fintype.card α) :
    ∀ (j : ℕ) (A : Finset α), A.card + 2 + j = t →
      Fintype.card α - A.card ≤ (H.filter (fun h => A ⊆ h)).card := by
  intro j
  induction j with
  | zero =>
    intro A hA
    exact hP.count_base hn A (by omega)
  | succ j ih =>
    intro A hA
    -- a block through `A`
    obtain ⟨T, hAT, -, hT⟩ := exists_subsuperset_card_eq (subset_univ A)
      (by omega : A.card ≤ t) (by rw [card_univ]; exact hn)
    obtain ⟨h, hh, hTh⟩ := hP.cover T hT
    have hAh : A ⊆ h := hAT.trans hTh
    -- a point outside it
    obtain ⟨x, hx⟩ : ∃ x, x ∉ h := by
      by_contra hcon
      push Not at hcon
      exact hP.proper h hh (eq_univ_of_forall hcon)
    have hxA : x ∉ A := fun hxa => hx (hAh hxa)
    have ihx := ih (insert x A) (by rw [card_insert_of_notMem hxA]; omega)
    rw [card_insert_of_notMem hxA] at ihx
    have hnot : h ∉ H.filter (fun h' => insert x A ⊆ h') := fun hm =>
      hx ((mem_filter.mp hm).2 (mem_insert_self x A))
    have hsub : insert h (H.filter (fun h' => insert x A ⊆ h')) ⊆ H.filter (fun h' => A ⊆ h') := by
      intro h' hh'
      rcases mem_insert.mp hh' with rfl | hh'
      · exact mem_filter.mpr ⟨hh, hAh⟩
      · have m := mem_filter.mp hh'
        exact mem_filter.mpr ⟨m.1, fun y hy => m.2 (mem_insert_of_mem hy)⟩
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hnot] at hc
    omega

omit [DecidableEq α] in
/-- Non-vacuity: all `t`-subsets of a set with more than `t` elements form a `t`-partition
(the hyperplanes of the uniform matroid of rank `t + 1`). -/
theorem pavingBlocks_powersetCard (t : ℕ) (ht : t < Fintype.card α) :
    PavingBlocks (powersetCard t (univ : Finset α)) t where
  size := fun h hh => le_of_eq (mem_powersetCard.mp hh).2.symm
  proper := fun h hh he => by
    have hc := (mem_powersetCard.mp hh).2
    rw [he, card_univ] at hc
    omega
  cover := fun T hT => ⟨T, mem_powersetCard.mpr ⟨subset_univ T, hT⟩, Subset.refl T⟩
  unique := fun T hT h₁ hh₁ h₂ hh₂ h1 h2 => by
    have c1 := (mem_powersetCard.mp hh₁).2
    have c2 := (mem_powersetCard.mp hh₂).2
    have e1 : T = h₁ := eq_of_subset_of_card_le h1 (by omega)
    have e2 : T = h₂ := eq_of_subset_of_card_le h2 (by omega)
    rw [← e1, ← e2]

/-- **Paving matroids, ordinary Chow polynomial.**  `H` is the family of hyperplanes of a paving
matroid of rank `r = ρ + 3` on the `n` points of `α`, and `J_s = ∑_{h ∈ H} C(|h|, s)`. -/
theorem paving_tail_ordinary_blocks (ρ : ℕ) (hn : ρ + 3 ≤ Fintype.card α)
    (H : Finset (Finset α)) (hP : PavingBlocks H (ρ + 2)) :
    Narrower
      (∑ s ∈ range (ρ + 2), ((Fintype.card α).choose s : ℝ) • qOrd (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), (Jsum H s : ℝ) • gOrd (ρ + 3) s)
      (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qOrd (ρ + 3) s) (ρ + 2) :=
  paving_tail_ordinary_sets ρ hn H hP.size
    (fun A hA => hP.count (by omega) (ρ - A.card) A (by omega))

/-- **Paving matroids, augmented Chow polynomial.** -/
theorem paving_tail_augmented_blocks (ρ : ℕ) (hn : ρ + 3 ≤ Fintype.card α)
    (H : Finset (Finset α)) (hP : PavingBlocks H (ρ + 2)) :
    Narrower
      (∑ s ∈ range (ρ + 2), ((Fintype.card α).choose s : ℝ) • qAug (ρ + 3) s
        + ∑ s ∈ range (ρ + 1), (Jsum H s : ℝ) • gAug (ρ + 3) s)
      (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • qAug (ρ + 3) s) (ρ + 3) :=
  paving_tail_augmented_sets ρ hn H hP.size
    (fun A hA => hP.count (by omega) (ρ - A.card) A (by omega))

end ChowTail

#print axioms ChowTail.pavingBlocks_powersetCard
#print axioms ChowTail.PavingBlocks.count_base
#print axioms ChowTail.PavingBlocks.count
#print axioms ChowTail.paving_tail_ordinary_blocks
#print axioms ChowTail.paving_tail_augmented_blocks
