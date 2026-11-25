module

public import Phylogenetics.Hierarchy.Counts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The heuristic search (S1 Text, §4)

* `couponThreshold`, `couponThreshold_eight` (`snaq:search`): the limit `N Σᵢ₌₁ᴺ 1/i + √(π/6) N` on
  the failed attempts of a move type with `N` distinct proposals; for `N = 8` it is `27.53…`, which
  S1 Text rounds up to the limit `28`.
* `card_internal_sides` (finding on `snaq:search`): S1 Text states "There are `2n - 3` internal tree
  edges on `n` taxa, so there are `N₄ = 2n - 3` ways to propose an NNI". An unrooted binary tree on
  `n ≥ 3` taxa has `n - 3` internal edges (the library: `2n - 3` edges in all,
  `Phylogenetics.counts_card_unroot`); its unrooted tree has `2(n - 3)` sides of nontrivial
  splits. -/

@[expose] public noncomputable section

namespace Snaq

open Finset Real Phylogenetics

/-! ### The limit on failed proposals -/

/-- The limit on the failed attempts of a move type with `N` distinct proposals,
`N Σᵢ₌₁ᴺ 1/i + √(π/6) N`. -/
def couponThreshold (N : ℕ) : ℝ :=
  N * ∑ i ∈ Finset.Icc 1 N, (1 : ℝ) / i + √(π / 6) * N

/-- **The limit for `N = 8`** (`snaq:search`; S1 Text, §4): `27.53 < f(8) < 27.54`, so the smallest
integer limit not below it is `28`, the limit that S1 Text uses for moves of type 1 on a network
with one hybridization. -/
theorem couponThreshold_eight : 27.53 < couponThreshold 8 ∧ couponThreshold 8 < 27.54 ∧
    ⌈couponThreshold 8⌉ = 28 := by
  have hI : Finset.Icc (1 : ℕ) 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  have hH : ∑ i ∈ Finset.Icc (1 : ℕ) 8, (1 : ℝ) / (i : ℝ) = 761 / 280 := by
    rw [hI]
    norm_num [Finset.sum_insert]
  have hlo : (0.7236 : ℝ) < √(π / 6) := by
    rw [Real.lt_sqrt (by norm_num)]
    have := Real.pi_gt_d6
    linarith
  have hhi : √(π / 6) < 0.72361 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have := Real.pi_lt_d6
    linarith
  have hval : couponThreshold 8 = 8 * (761 / 280) + √(π / 6) * 8 := by
    rw [couponThreshold, hH]
    norm_num
  refine ⟨by rw [hval]; linarith, by rw [hval]; linarith, ?_⟩
  rw [Int.ceil_eq_iff]
  constructor <;> (rw [hval]; push_cast; linarith)

/-! ### Internal edges of an unrooted binary tree -/

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- **An unrooted binary tree on `n ≥ 3` taxa has `n - 3` internal edges** (finding on
`snaq:search`): the unrooted tree of a binary hierarchy on `n ≥ 3` leaves has `2(n - 3)` sides of
nontrivial splits (sides `A` with `|A| ≥ 2` and `|Aᶜ| ≥ 2`), two per internal edge. S1 Text has
`2n - 3`, the number of all its edges (`Phylogenetics.counts_card_unroot`). -/
theorem card_internal_sides {G : Finset (Finset L)} (hG : IsBinaryHierarchy G)
    (hn : 3 ≤ Fintype.card L) :
    #((unroot G).filter fun A => 2 ≤ #A ∧ 2 ≤ #Aᶜ) = 2 * (Fintype.card L - 3) := by
  set n := Fintype.card L with hn'
  have hall := counts_card_unroot hG (by omega)
  have hsingG : ∀ x : L, ({x} : Finset L) ∈ G ∧ ({x} : Finset L) ≠ univ := by
    intro x
    refine ⟨hG.1.2.1 x, fun h => ?_⟩
    have : #({x} : Finset L) = n := by rw [h, card_univ]
    simp at this
    omega
  -- every side is nonempty and proper
  have hside : ∀ A ∈ unroot G, 1 ≤ #A ∧ 1 ≤ #Aᶜ := by
    intro A hA
    obtain ⟨hne, hnu⟩ := counts_nonempty_of_mem_unroot hG.1 hA
    have hc : (Aᶜ).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h
      exact hnu ((compl_eq_empty_iff A).1 h)
    exact ⟨hne.card_pos, hc.card_pos⟩
  -- the sides of trivial splits
  have h1 : (unroot G).filter (fun A => #A = 1) = univ.image fun x : L => ({x} : Finset L) := by
    ext A
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨-, hA⟩
      obtain ⟨x, rfl⟩ := card_eq_one.1 hA
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨mem_unroot.2 (Or.inl (hsingG x)), card_singleton x⟩
  have h2 : (unroot G).filter (fun A => #Aᶜ = 1) = univ.image fun x : L => ({x} : Finset L)ᶜ := by
    ext A
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨-, hA⟩
      obtain ⟨x, hx⟩ := card_eq_one.1 hA
      exact ⟨x, by rw [← hx, compl_compl]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨mem_unroot.2 (Or.inr (by rw [compl_compl]; exact hsingG x)), by
        rw [compl_compl, card_singleton]⟩
  have hc1 : #(univ.image fun x : L => ({x} : Finset L)) = n :=
    (card_image_of_injective _ singleton_injective).trans card_univ
  have hc2 : #(univ.image fun x : L => ({x} : Finset L)ᶜ) = n :=
    (card_image_of_injective _ (compl_injective.comp singleton_injective)).trans card_univ
  -- the three kinds of sides partition the unrooted tree
  have hsplit := card_filter_add_card_filter_not (s := unroot G)
    (p := fun A => 2 ≤ #A ∧ 2 ≤ #Aᶜ)
  have hneg : (unroot G).filter (fun A => ¬(2 ≤ #A ∧ 2 ≤ #Aᶜ)) =
      (unroot G).filter (fun A => #A = 1) ∪ (unroot G).filter (fun A => #Aᶜ = 1) := by
    ext A
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hA, h⟩
      obtain ⟨h₁, h₂⟩ := hside A hA
      by_cases hA1 : #A = 1
      · exact Or.inl ⟨hA, hA1⟩
      · refine Or.inr ⟨hA, ?_⟩
        by_contra hc
        exact h ⟨by omega, by omega⟩
    · rintro (⟨hA, h⟩ | ⟨hA, h⟩) <;> exact ⟨hA, by omega⟩
  have hdisj : Disjoint ((unroot G).filter (fun A => #A = 1))
      ((unroot G).filter (fun A => #Aᶜ = 1)) := by
    rw [disjoint_filter]
    intro A _ h h'
    have := card_add_card_compl A
    omega
  rw [hneg, card_union_of_disjoint hdisj, h1, h2, hc1, hc2, hall] at hsplit
  omega

end Snaq
