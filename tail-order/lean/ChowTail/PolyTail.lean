import Mathlib
import ChowTail.Skeleton
import ChowTail.RankThree

/-!
# Layer 1: central tails of polynomials

For a real polynomial `p` and an ambient degree `D` the coefficient of index `i ≤ D` sits at the
doubled centred position `pos D i = 2 i - D`.  `mass p D` is the sum of the coefficients of index
at most `D`, and `tail p D k` the sum of those with `|pos D i| ≥ k`.  `Narrower p q D` says that
every normalized central tail of `p` is at most that of `q`, by cross-multiplication.

The three deductions of `Skeleton.lean` and `RankThree.lean` are restated for polynomials.
-/

open Finset Polynomial

namespace ChowTail

/-- Doubled centred position of the index `i` for ambient degree `D`. -/
def pos (D i : ℕ) : ℤ := 2 * (i : ℤ) - (D : ℤ)

theorem pos_add (D E i j : ℕ) : pos (D + E) (i + j) = pos D i + pos E j := by
  unfold pos; push_cast; ring

theorem abs_pos_le (D i : ℕ) (hi : i ≤ D) : |pos D i| ≤ (D : ℤ) := by
  unfold pos; rw [abs_le]; constructor <;> omega

/-- Total mass of the coefficients of index at most `D`. -/
noncomputable def mass (p : ℝ[X]) (D : ℕ) : ℝ := ∑ i ∈ range (D + 1), p.coeff i

/-- Mass of the coefficients of index `i ≤ D` with `|2 i - D| ≥ k`. -/
noncomputable def tail (p : ℝ[X]) (D k : ℕ) : ℝ :=
  ∑ i ∈ range (D + 1), if (k : ℤ) ≤ |pos D i| then p.coeff i else 0

/-- `p` is at least as concentrated as `q` at ambient degree `D`. -/
def Narrower (p q : ℝ[X]) (D : ℕ) : Prop :=
  ∀ k : ℕ, tail p D k * mass q D ≤ tail q D k * mass p D

theorem tail_zero_cutoff (p : ℝ[X]) (D : ℕ) : tail p D 0 = mass p D := by
  unfold tail mass
  refine sum_congr rfl fun i _ => ?_
  simp

theorem mass_add (p q : ℝ[X]) (D : ℕ) : mass (p + q) D = mass p D + mass q D := by
  simp only [mass, coeff_add, sum_add_distrib]

theorem mass_smul (c : ℝ) (p : ℝ[X]) (D : ℕ) : mass (c • p) D = c * mass p D := by
  simp only [mass, coeff_smul, smul_eq_mul, mul_sum]

theorem mass_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (D : ℕ) :
    mass (∑ a ∈ s, f a) D = ∑ a ∈ s, mass (f a) D := by
  simp only [mass, finsetSum_coeff]
  exact sum_comm

theorem tail_add (p q : ℝ[X]) (D k : ℕ) : tail (p + q) D k = tail p D k + tail q D k := by
  simp only [tail, coeff_add, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem tail_smul (c : ℝ) (p : ℝ[X]) (D k : ℕ) : tail (c • p) D k = c * tail p D k := by
  simp only [tail, coeff_smul, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem tail_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (D k : ℕ) :
    tail (∑ a ∈ s, f a) D k = ∑ a ∈ s, tail (f a) D k := by
  simp only [tail, finsetSum_coeff]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem mass_nonneg {p : ℝ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (D : ℕ) : 0 ≤ mass p D :=
  sum_nonneg fun i _ => hp i

theorem tail_nonneg {p : ℝ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (D k : ℕ) : 0 ≤ tail p D k :=
  sum_nonneg fun i _ => by split_ifs <;> [exact hp i; exact le_refl 0]

theorem tail_le_mass {p : ℝ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (D k : ℕ) : tail p D k ≤ mass p D :=
  sum_le_sum fun i _ => by split_ifs <;> [exact le_refl _; exact hp i]

/-- No index is farther than `D` from the centre. -/
theorem tail_eq_zero_of_lt (p : ℝ[X]) (D k : ℕ) (hk : D < k) : tail p D k = 0 := by
  unfold tail
  refine sum_eq_zero fun i hi => ?_
  have h1 := abs_pos_le D i (by have := mem_range.mp hi; omega)
  have : ¬ ((k : ℤ) ≤ |pos D i|) := by omega
  simp [this]

/-- If all the mass sits at distance at least `k`, the tail is the mass. -/
theorem tail_eq_mass_of_support (p : ℝ[X]) (D k : ℕ)
    (h : ∀ i, i ≤ D → p.coeff i ≠ 0 → (k : ℤ) ≤ |pos D i|) : tail p D k = mass p D := by
  unfold tail mass
  refine sum_congr rfl fun i hi => ?_
  by_cases hc : (k : ℤ) ≤ |pos D i|
  · simp [hc]
  · have : p.coeff i = 0 := by
      by_contra hne
      exact hc (h i (by have := mem_range.mp hi; omega) hne)
    simp [hc, this]

/-- Multiplying by `X` and raising the ambient degree by two keeps the centred law. -/
theorem tail_X_mul (p : ℝ[X]) (D k : ℕ) (hdeg : p.coeff (D + 1) = 0) :
    tail (X * p) (D + 2) k = tail p D k := by
  unfold tail
  rw [sum_range_succ', coeff_X_mul_zero]
  have e : ∀ i : ℕ, pos (D + 2) (i + 1) = pos D i := by intro i; unfold pos; push_cast; ring
  simp only [e, coeff_X_mul, ite_self, add_zero]
  rw [sum_range_succ, hdeg]
  simp

theorem mass_X_mul (p : ℝ[X]) (D : ℕ) (hdeg : p.coeff (D + 1) = 0) :
    mass (X * p) (D + 2) = mass p D := by
  rw [← tail_zero_cutoff, ← tail_zero_cutoff, tail_X_mul p D 0 hdeg]

namespace Narrower

theorem refl (p : ℝ[X]) (D : ℕ) : Narrower p p D := fun _ => le_refl _

/-- Transitivity through a polynomial of positive mass. -/
theorem trans {p q r : ℝ[X]} {D : ℕ} (hq : 0 < mass q D) (hp : 0 ≤ mass p D) (hr : 0 ≤ mass r D)
    (h1 : Narrower p q D) (h2 : Narrower q r D) : Narrower p r D := fun k =>
  conc_trans (mass p D) (tail p D k) (mass q D) (tail q D k) (mass r D) (tail r D k)
    hq hp hr (h1 k) (h2 k)

/-- A mixture of two polynomials that are at least as concentrated as `c` is so too. -/
theorem add {a b c : ℝ[X]} {D : ℕ} (ha : Narrower a c D) (hb : Narrower b c D) :
    Narrower (a + b) c D := fun k => by
  rw [tail_add, mass_add]; nlinarith [ha k, hb k]

/-- `c` is at least as concentrated as a mixture of polynomials that it is at least as
concentrated as. -/
theorem add_right {a b c : ℝ[X]} {D : ℕ} (ha : Narrower c a D) (hb : Narrower c b D) :
    Narrower c (a + b) D := fun k => by
  rw [tail_add, mass_add]; nlinarith [ha k, hb k]

theorem smul_left {a c : ℝ[X]} {D : ℕ} (t : ℝ) (ht : 0 ≤ t) (ha : Narrower a c D) :
    Narrower (t • a) c D := fun k => by
  rw [tail_smul, mass_smul]; nlinarith [mul_le_mul_of_nonneg_left (ha k) ht]

theorem smul_right {a c : ℝ[X]} {D : ℕ} (t : ℝ) (ht : 0 ≤ t) (ha : Narrower c a D) :
    Narrower c (t • a) D := fun k => by
  rw [tail_smul, mass_smul]; nlinarith [mul_le_mul_of_nonneg_left (ha k) ht]

/-- If `a` is at least as concentrated as `b`, it is at least as concentrated as `a + b`. -/
theorem self_add {a b : ℝ[X]} {D : ℕ} (h : Narrower a b D) : Narrower a (a + b) D :=
  add_right (refl a D) h

/-- If `b` is at least as concentrated as `c`, so is `c + b`. -/
theorem add_self {b c : ℝ[X]} {D : ℕ} (h : Narrower b c D) : Narrower (c + b) c D :=
  add (refl c D) h

end Narrower

/-- **Uniform matroids, polynomial form.**  If the terms `q s` become more concentrated with
`s`, the mixture with weights `C(n+1, s)` is at least as concentrated as that with weights
`C(n, s)`. -/
theorem uniform_tail_poly (r n D : ℕ) (q : ℕ → ℝ[X])
    (hq : ∀ i j, i ≤ j → j < r → Narrower (q j) (q i) D) :
    Narrower (∑ s ∈ range r, ((n + 1).choose s : ℝ) • q s)
      (∑ s ∈ range r, (n.choose s : ℝ) • q s) D := by
  intro k
  simp only [tail_sum, tail_smul, mass_sum, mass_smul]
  refine tilt_cross (range r) (fun s => mass (q s) D) (fun s => tail (q s) D k)
    (fun s => (n.choose s : ℝ)) (fun s => ((n + 1).choose s : ℝ)) ?_ ?_
  · intro i _ j _ hij
    have := choose_ratio' n i j hij
    exact_mod_cast this
  · intro i _ j hj hij
    exact hq i j hij (mem_range.mp hj) k

/-- **Paving matroids, polynomial form.**  `q s` (`s ≤ r - 1`) and `g s` (`s ≤ r - 3`) are the
Boolean terms at rank `r = ρ + 3`, with nonnegative coefficients and ambient degree `D`.
Hypotheses: `q_{r-1} = ∑ C(r-1, s) g_s`; the four orderings; the two facts about `J`.
Conclusion: `∑ C(n, s) q_s + ∑ J_s g_s` is at least as concentrated as the Boolean polynomial
`∑ C(r, s) q_s`, for every `n ≥ r`. -/
theorem paving_tail_poly (ρ n : ℕ) (hn : ρ + 3 ≤ n) (D : ℕ) (q g : ℕ → ℝ[X]) (J : ℕ → ℝ)
    (hK : q (ρ + 2) = ∑ s ∈ range (ρ + 1), ((ρ + 2).choose s : ℝ) • g s)
    (hq0 : ∀ s i, 0 ≤ (q s).coeff i) (hg0 : ∀ s i, 0 ≤ (g s).coeff i)
    (hq : ∀ i j, i ≤ j → j < ρ + 3 → Narrower (q j) (q i) D)
    (hgg : ∀ i j, i ≤ j → j < ρ + 1 → Narrower (g j) (g i) D)
    (hgq : ∀ i j, i ≤ j + 1 → j < ρ + 1 → Narrower (g j) (q i) D)
    (hP : ∀ i j, 1 ≤ i → i ≤ j → j < ρ + 2 →
      Narrower (q j + (j : ℝ) • g (j - 1)) (q i + (i : ℝ) • g (i - 1)) D)
    (hJ : ∀ s < ρ + 1, ((s : ℝ) + 1) * (n.choose (s + 1) : ℝ) ≤ J s)
    (hu : ∀ s, s + 1 < ρ + 1 →
      J s * ((ρ + 2).choose (s + 1) : ℝ) ≤ J (s + 1) * ((ρ + 2).choose s : ℝ)) :
    Narrower (∑ s ∈ range (ρ + 2), (n.choose s : ℝ) • q s + ∑ s ∈ range (ρ + 1), J s • g s)
      (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • q s) D := by
  intro k
  have key := paving_tail_inequality' ρ n hn
    (fun s => mass (q s) D) (fun s => tail (q s) D k)
    (fun s => mass (g s) D) (fun s => tail (g s) D k) J
    (mass (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • q s) D)
    (tail (∑ s ∈ range (ρ + 3), ((ρ + 3).choose s : ℝ) • q s) D k)
    (by simp only [mass_sum, mass_smul])
    (by simp only [tail_sum, tail_smul])
    (by simp only [hK, mass_sum, mass_smul])
    (by simp only [hK, tail_sum, tail_smul])
    (fun s => tail_nonneg (hq0 s) D k) (fun s => tail_le_mass (hq0 s) D k)
    (fun s => tail_nonneg (hg0 s) D k) (fun s => tail_le_mass (hg0 s) D k)
    (fun i j hij hj => hq i j hij hj k)
    (fun i j hij hj => hgg i j hij hj k)
    (fun i j hij hj => hgq i j hij hj k)
    (fun i j hi hij hj => by
      have := hP i j hi hij hj k
      simpa only [tail_add, tail_smul, mass_add, mass_smul] using this)
    hJ hu
  simp only [tail_add, tail_sum, tail_smul, mass_add, mass_sum, mass_smul] at key ⊢
  linarith

/-- **Rank-three core, polynomial form.**  Adding to the Boolean polynomial `B` increments that
are at least as concentrated as a reference polynomial `T` of positive mass, itself at least as
concentrated as `B`, gives a polynomial at least as concentrated as `B`. -/
theorem core_tail_poly {ι : Type*} (s : Finset ι) (D : ℕ) (B T : ℝ[X]) (inc : ι → ℝ[X])
    (hB : 0 ≤ mass B D) (hT0 : 0 < mass T D) (hinc0 : ∀ a ∈ s, 0 ≤ mass (inc a) D)
    (hinc : ∀ a ∈ s, Narrower (inc a) T D) (hT : Narrower T B D) :
    Narrower (B + ∑ a ∈ s, inc a) B D := by
  intro k
  rw [tail_add, tail_sum, mass_add, mass_sum]
  exact core_assembly s (fun a => mass (inc a) D) (fun a => tail (inc a) D k)
    (mass B D) (tail B D k) (mass T D) (tail T D k) hT0 hB hinc0
    (fun a ha => hinc a ha k) (hT k)

end ChowTail

#print axioms ChowTail.uniform_tail_poly
#print axioms ChowTail.paving_tail_poly
#print axioms ChowTail.core_tail_poly
#print axioms ChowTail.tail_X_mul
