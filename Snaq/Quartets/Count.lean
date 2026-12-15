module

public import Snaq.Identifiability.Defs
public import Snaq.Components.Cover
import Phylogenetics.NMSC.Level1.Cycle

/-! # The semi-directed 4-taxon networks with one hybridization (main text, "Quartet CF for a
4-taxon network under ILS")

The main text: "For `h = 1` there are 5 different semi-directed 4-taxon networks (up to tip
re-labelling)". A semi-directed network with one hybridization determines the number `k` of nodes
of its cycle and the number of taxa below its hybrid node; neither depends on the labels of the taxa
or on the placement of the root (`Phylogenetics.Net.Cycle.size` counts the nodes of the cycle of the
semi-directed network, `Phylogenetics.Net.Cycle.component 0` is the hybrid component). On four
taxa these pairs take six values (`Snaq.fourTaxon_cycleTypes`): `k = 4` (Network 3 of S1 Text),
`k = 3` with one or two taxa below the hybrid node (Networks 2 and 1), and `k = 2` with one, two or
three taxa below the hybrid node (Networks 5 and 4, and the 2-cycle on a pendant edge pointing
towards the other three taxa, which S1 Text does not list). There are at least six semi-directed
4-taxon networks with one hybridization (E2). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

local notation "PNet" => Phylogenetics.Net

/-- **The sizes of the components of a cycle add up to the number of taxa**: the components are
pairwise disjoint and cover the taxa. -/
theorem sum_card_component {X : Type*} [DecidableEq X] {N : PNet X} (hN : N.leaves.Nodup)
    (Ω : N.Cycle) : ∑ i ∈ range Ω.size, #(Ω.component i) = #N.taxa := by
  have hcover : (range Ω.size).biUnion Ω.component = N.taxa := by
    ext y
    simp only [mem_biUnion, mem_range]
    refine ⟨fun ⟨i, _, hy⟩ => Net.Cycle.component_subset Ω i hy, fun hy => ?_⟩
    obtain ⟨i, hi, hy⟩ := exists_mem_component Ω hy
    exact ⟨i, hi, hy⟩
  rw [← hcover, card_biUnion fun i _ j _ hij => Net.Cycle.component_disjoint Ω hN hij]

/-- Under A1, every component of a cycle holds a taxon. -/
theorem A1.component_nonempty {X : Type*} [DecidableEq X] {N : PNet X} (hA : A1 N) (Ω : N.Cycle)
    {i : ℕ} (hi : i < Ω.size) : (Ω.component i).Nonempty := by
  by_cases hr : Ω.top = N ∨ i ≠ Ω.side₁.nodes.length + 1
  · obtain ⟨b, M, hM⟩ := exists_cyclePendants Ω hi hr
    rw [component_eq_of_cyclePendants Ω hi hM]
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (Phylogenetics.Net.leaves_ne_nil M)
    exact ⟨y, by simpa [Phylogenetics.Net.taxa] using hy⟩
  · push Not at hr
    rw [hr.2, Net.Cycle.component_root Ω hr.1]
    exact root_component_nonempty Ω hA.1 hA.2.1 hr.1

/-- A witness of a type: a 4-taxon network under A1 whose only cycle `Ω` has its top node below the
root, with `d` components and `c` taxa below its hybrid node. -/
private theorem type_mem {N : PNet (Fin 4)} (Ω : N.Cycle) (hA : A1 N)
    (hone : OneHybridization N Ω) (htaxa : N.taxa = univ) (hne : Ω.top ≠ N) {d c : ℕ}
    (hd : Ω.side₁.nodes.length + Ω.side₂.nodes.length + 2 = d) (hc : #Ω.below.taxa = c)
    (h2 : 2 ≤ d) :
    (d, c) ∈ {p : ℕ × ℕ | ∃ (N : PNet (Fin 4)) (Ω : N.Cycle), A1 N ∧ OneHybridization N Ω ∧
      N.taxa = univ ∧ 2 ≤ Ω.size ∧ (Ω.size, #(Ω.component 0)) = p} := by
  have hs : Ω.size = d := (Net.Cycle.size_of_top_ne Ω hne).trans hd
  exact ⟨N, Ω, hA, hone, htaxa, hs ▸ h2, by rw [hs, Net.Cycle.component_zero, hc]⟩

/-- **E2: the types of the 4-taxon networks with one hybridization** (`snaq:five4`). The pairs
(number of nodes of the cycle, number of taxa below the hybrid node) of the 4-taxon networks under
A1 with one hybridization and a cycle of at least two nodes are the six pairs
`(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)`.

Each pair is realized by a network whose top node of the cycle is below the root (Networks 5, 4,
the 2-cycle above three taxa, Networks 2, 1 and 3). Conversely the components of the cycle are
nonempty (`Snaq.A1.component_nonempty`; for the component of the root, `Snaq.NoRootTwoCycle` in A1),
pairwise disjoint and cover the four taxa (`Snaq.sum_card_component`), so that a cycle with `d`
components has at most `4 - (d - 1)` taxa below its hybrid node. -/
theorem fourTaxon_cycleTypes :
    {p : ℕ × ℕ | ∃ (N : PNet (Fin 4)) (Ω : N.Cycle), A1 N ∧ OneHybridization N Ω ∧
      N.taxa = univ ∧ 2 ≤ Ω.size ∧ (Ω.size, #(Ω.component 0)) = p} =
      {(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)} := by
  ext ⟨d, c⟩
  constructor
  · rintro ⟨N, Ω, hA, -, htaxa, h2, hp⟩
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hsum := sum_card_component hA.1 Ω
    rw [htaxa, card_univ, Fintype.card_fin] at hsum
    have h1 : ∀ i ∈ range Ω.size, 1 ≤ #(Ω.component i) := fun i hi =>
      card_pos.2 (hA.component_nonempty Ω (mem_range.1 hi))
    have hsplit := sum_range_succ' (fun i => #(Ω.component i)) (Ω.size - 1)
    rw [Nat.sub_add_cancel (by omega)] at hsplit
    have hrest : Ω.size - 1 ≤ ∑ i ∈ range (Ω.size - 1), #(Ω.component (i + 1)) := by
      calc Ω.size - 1 = ∑ _i ∈ range (Ω.size - 1), 1 := by simp
        _ ≤ _ := sum_le_sum fun i hi => h1 (i + 1) (mem_range.2 (by
          have := mem_range.1 hi
          omega))
    have h0 := h1 0 (mem_range.2 (by omega))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    have hA1 : ∀ {N : PNet (Fin 4)}, N.leaves.Nodup → NoRootTwoCycle N → Net.EdgesA1 N →
        (∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → γ = 1 / 2) → A1 N :=
      fun h1 h2 h3 h4 => ⟨h1, h2, h3, fun γ S₁ S₂ ℓ B h => by
        rw [h4 γ S₁ S₂ ℓ B h]
        norm_num⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    -- `(2, 1)`: a 2-cycle on the pendant edge of `C` (Network 5)
    · refine type_mem (N := .tree 1 (.tree 1 (.leaf 0) 1 (.leaf 1)) 1
        (.tree 1 (.leaf 3) 1 (.cycle (1 / 2) (.hyb 0) (.hyb 0) 1 (.leaf 2))))
        ⟨1 / 2, .hyb 0, .hyb 0, 1, .leaf 2, by simp [Phylogenetics.Net.subnets]⟩
        (hA1 (by simp [Phylogenetics.Net.leaves, Phylogenetics.Side.leaves])
          (fun γ a b ℓ B h => by simp at h) (by norm_num [Net.EdgesA1, Side.EdgesA1]) ?_) ?_
        (by decide) (by simp [Net.Cycle.top]) rfl (by decide) le_rfl
      · intro γ S₁ S₂ ℓ B h
        simp [Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
        rw [h.1]
        norm_num
      · intro γ S₁ S₂ ℓ B h
        simp [Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        simp [Net.Cycle.top]
    -- `(2, 2)`: a 2-cycle on the internal edge (Network 4)
    · refine type_mem (N := .tree 1 (.tree 1 (.leaf 0) 1 (.leaf 1)) 1
        (.cycle (1 / 2) (.hyb 0) (.hyb 0) 1 (.tree 1 (.leaf 2) 1 (.leaf 3))))
        ⟨1 / 2, .hyb 0, .hyb 0, 1, .tree 1 (.leaf 2) 1 (.leaf 3), by
          simp [Phylogenetics.Net.subnets]⟩
        (hA1 (by simp [Phylogenetics.Net.leaves, Phylogenetics.Side.leaves])
          (fun γ a b ℓ B h => by simp at h) (by norm_num [Net.EdgesA1, Side.EdgesA1]) ?_) ?_
        (by decide) (by simp [Net.Cycle.top]) rfl (by decide) le_rfl
      · intro γ S₁ S₂ ℓ B h
        simp [Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
        rw [h.1]
        norm_num
      · intro γ S₁ S₂ ℓ B h
        simp [Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        simp [Net.Cycle.top]
    -- `(2, 3)`: a 2-cycle on the pendant edge of `A`, pointing towards the other three taxa
    · refine type_mem (N := .tree 1 (.leaf 0) 1 (.cycle (1 / 2) (.hyb 0) (.hyb 0) 1
          (.tree 1 (.leaf 1) 1 (.tree 1 (.leaf 2) 1 (.leaf 3)))))
        ⟨1 / 2, .hyb 0, .hyb 0, 1, .tree 1 (.leaf 1) 1 (.tree 1 (.leaf 2) 1 (.leaf 3)), by
          simp [Phylogenetics.Net.subnets]⟩
        (hA1 (by simp [Phylogenetics.Net.leaves, Phylogenetics.Side.leaves])
          (fun γ a b ℓ B h => by simp at h) (by norm_num [Net.EdgesA1, Side.EdgesA1]) ?_) ?_
        (by decide) (by simp [Net.Cycle.top]) rfl (by decide) le_rfl
      · intro γ S₁ S₂ ℓ B h
        simp [Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
        rw [h.1]
        norm_num
      · intro γ S₁ S₂ ℓ B h
        simp [Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        simp [Net.Cycle.top]
    -- `(3, 1)`: a 3-cycle above `D` (Network 2)
    · refine type_mem (N := .tree 1 (.tree 1 (.leaf 0) 1 (.leaf 1)) 1
          (.cycle (1 / 2) (.node 1 1 (.leaf 2) (.hyb 0)) (.hyb 0) 1 (.leaf 3)))
        ⟨1 / 2, .node 1 1 (.leaf 2) (.hyb 0), .hyb 0, 1, .leaf 3, by
          simp [Phylogenetics.Net.subnets]⟩
        (hA1 (by simp [Phylogenetics.Net.leaves, Phylogenetics.Side.leaves])
          (fun γ a b ℓ B h => by simp at h) (by norm_num [Net.EdgesA1, Side.EdgesA1]) ?_) ?_
        (by decide) (by simp [Net.Cycle.top]) rfl (by decide) (by norm_num)
      · intro γ S₁ S₂ ℓ B h
        simp [Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
        rw [h.1]
        norm_num
      · intro γ S₁ S₂ ℓ B h
        simp [Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        simp [Net.Cycle.top]
    -- `(3, 2)`: a 3-cycle above the cherry `AB` (Network 1)
    · refine type_mem (N := .tree 1 (.leaf 3) 1
          (.cycle (1 / 2) (.node 1 1 (.leaf 2) (.hyb 0)) (.hyb 0) 1 (.tree 1 (.leaf 0) 1 (.leaf 1))))
        ⟨1 / 2, .node 1 1 (.leaf 2) (.hyb 0), .hyb 0, 1, .tree 1 (.leaf 0) 1 (.leaf 1), by
          simp [Phylogenetics.Net.subnets]⟩
        (hA1 (by simp [Phylogenetics.Net.leaves, Phylogenetics.Side.leaves])
          (fun γ a b ℓ B h => by simp at h) (by norm_num [Net.EdgesA1, Side.EdgesA1]) ?_) ?_
        (by decide) (by simp [Net.Cycle.top]) rfl (by decide) (by norm_num)
      · intro γ S₁ S₂ ℓ B h
        simp [Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
        rw [h.1]
        norm_num
      · intro γ S₁ S₂ ℓ B h
        simp [Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        simp [Net.Cycle.top]
    -- `(4, 1)`: a 4-cycle above `C` (Network 3)
    · refine type_mem (N := .tree 1 (.leaf 0) 1
          (.cycle (1 / 2) (.node 1 1 (.leaf 1) (.hyb 0)) (.node 1 1 (.leaf 3) (.hyb 0)) 1
            (.leaf 2)))
        ⟨1 / 2, .node 1 1 (.leaf 1) (.hyb 0), .node 1 1 (.leaf 3) (.hyb 0), 1, .leaf 2, by
          simp [Phylogenetics.Net.subnets]⟩
        (hA1 (by simp [Phylogenetics.Net.leaves, Phylogenetics.Side.leaves])
          (fun γ a b ℓ B h => by simp at h) (by norm_num [Net.EdgesA1, Side.EdgesA1]) ?_) ?_
        (by decide) (by simp [Net.Cycle.top]) rfl (by decide) (by norm_num)
      · intro γ S₁ S₂ ℓ B h
        simp [Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
        rw [h.1]
        norm_num
      · intro γ S₁ S₂ ℓ B h
        simp [Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        simp [Net.Cycle.top]

end Snaq
