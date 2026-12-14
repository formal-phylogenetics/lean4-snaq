module

public import Snaq.Components.Pendants
import all Phylogenetics.NMSC.Level1.Cycle

/-! # The subnetworks of a network and the components of a cycle

* `Snaq.Net.subnets_sublist_of_mem`: the subnetworks of a subnetwork of `N` are subnetworks of
  `N`, so that a subnetwork has fewer subnetworks than the networks above it.
* `Snaq.exists_mem_component`: the components of a cycle cover the taxa of the network.
* `Snaq.cyclePendants_mem_subnets`, `Snaq.exists_cyclePendants`: every position of a cycle other
  than that of the component of the root holds a subnetwork attached to the cycle, a subnetwork of
  its top node with fewer subnetworks; its taxa are the component there.
* `Snaq.root_component_nonempty`: the component of the root is nonempty unless the root is the top
  node of a cycle whose two sides are single hybrid edges. -/

@[expose] public section

namespace Snaq

open Phylogenetics Finset

universe u

local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side

variable {X : Type u}

/-! ### Subnetworks -/

/-- A network is one of its subnetworks. -/
theorem Net.self_mem_subnets : (N : PNet X) → N ∈ N.subnets
  | .leaf _ => by simp [Phylogenetics.Net.subnets]
  | .tree _ _ _ _ => by simp [Phylogenetics.Net.subnets]
  | .cycle _ _ _ _ _ => by simp [Phylogenetics.Net.subnets]

mutual
/-- The subnetworks of a subnetwork of `N` are subnetworks of `N`. -/
theorem Net.subnets_sublist_of_mem :
    ∀ {N M : PNet X}, M ∈ N.subnets → M.subnets.Sublist N.subnets
  | .leaf x, M, h => by
    simp only [Phylogenetics.Net.subnets, List.mem_singleton] at h
    subst h
    exact List.Sublist.refl _
  | .tree ℓ₁ N₁ ℓ₂ N₂, M, h => by
    simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact List.Sublist.refl _
    · exact (Net.subnets_sublist_of_mem h).trans
        (List.Sublist.cons _ (List.sublist_append_left _ _))
    · exact (Net.subnets_sublist_of_mem h).trans
        (List.Sublist.cons _ (List.sublist_append_right _ _))
  | .cycle γ S₁ S₂ ℓ N, M, h => by
    simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
    rcases h with rfl | (h | h) | h
    · exact List.Sublist.refl _
    · exact (Side.subnets_sublist_of_mem h).trans (List.Sublist.cons _
        ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))
    · exact (Side.subnets_sublist_of_mem h).trans (List.Sublist.cons _
        ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)))
    · exact (Net.subnets_sublist_of_mem h).trans
        (List.Sublist.cons _ (List.sublist_append_right _ _))

/-- The subnetworks of a subnetwork hanging from a side are subnetworks of the side. -/
theorem Side.subnets_sublist_of_mem :
    ∀ {S : PSide X} {M : PNet X}, M ∈ S.subnets → M.subnets.Sublist S.subnets
  | .hyb ℓ, M, h => by simp [Phylogenetics.Side.subnets] at h
  | .node ℓ b N S, M, h => by
    simp only [Phylogenetics.Side.subnets, List.mem_append] at h
    rcases h with h | h
    · exact (Net.subnets_sublist_of_mem h).trans (List.sublist_append_left _ _)
    · exact (Side.subnets_sublist_of_mem h).trans (List.sublist_append_right _ _)
end

/-- A subnetwork of a subnetwork of `N` is a subnetwork of `N`. -/
theorem Net.mem_subnets_trans {N M M' : PNet X} (h : M ∈ N.subnets) (h' : M' ∈ M.subnets) :
    M' ∈ N.subnets :=
  (Net.subnets_sublist_of_mem h).subset h'

/-- The networks hanging from the nodes of a side are subnetworks of the side. -/
theorem Side.mem_subnets_of_mem_nodes :
    ∀ {S : PSide X} {n : ℝ × ℝ × PNet X}, n ∈ S.nodes → n.2.2 ∈ S.subnets
  | .hyb _, n, h => by simp [Phylogenetics.Side.nodes] at h
  | .node ℓ b N S, n, h => by
    simp only [Phylogenetics.Side.nodes, List.mem_cons] at h
    rcases h with rfl | h
    · simp [Phylogenetics.Side.subnets, Net.self_mem_subnets]
    · simp [Phylogenetics.Side.subnets, Side.mem_subnets_of_mem_nodes h]

/-- The number of subnetworks of the top node of a cycle. -/
theorem length_subnets_cycle (γ : ℝ) (S₁ S₂ : PSide X) (ℓ : ℝ) (B : PNet X) :
    (Phylogenetics.Net.cycle γ S₁ S₂ ℓ B).subnets.length =
      S₁.subnets.length + S₂.subnets.length + B.subnets.length + 1 := by
  simp only [Phylogenetics.Net.subnets, List.length_cons, List.length_append]

/-! ### The components of a cycle -/

section Components

variable [DecidableEq X] {N : PNet X} (Ω : N.Cycle)

/-- The networks below the cycle are taxa-wise components of the cycle. -/
private theorem taxa_mem_components {M : PNet X} (hM : M ∈ ncT Ω) : M.taxa ∈ Ω.components := by
  unfold ncT at hM
  unfold Net.Cycle.components
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hM ⊢
  rcases hM with (rfl | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩
  · exact Or.inl (Or.inl (Or.inl rfl))
  · exact Or.inl (Or.inl (Or.inr ⟨n, hn, rfl⟩))
  · exact Or.inr ⟨n, hn, rfl⟩

/-- **The components of a cycle cover the taxa of the network.** -/
theorem exists_mem_component {y : X} (hy : y ∈ N.taxa) : ∃ i < Ω.size, y ∈ Ω.component i := by
  by_cases ht : y ∈ Ω.top.taxa
  · have hy' : y ∈ ((ncT Ω).map Phylogenetics.Net.leaves).flatten :=
      (ncT_perm Ω).symm.subset (by simpa [Phylogenetics.Net.taxa] using ht)
    obtain ⟨_, hl, hyl⟩ := List.mem_flatten.1 hy'
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hl
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 (taxa_mem_components Ω hM)
    refine ⟨i, hi, ?_⟩
    rw [Net.Cycle.component, List.getD_eq_getElem _ _ hi, he]
    simpa [Phylogenetics.Net.taxa] using hyl
  · have hne : Ω.top ≠ N := fun h => ht (by rw [h]; exact hy)
    refine ⟨Ω.side₁.nodes.length + 1, ?_, ?_⟩
    · rw [Net.Cycle.size_of_top_ne Ω hne]
      omega
    · rw [Net.Cycle.component_root Ω hne]
      exact mem_sdiff.2 ⟨hy, ht⟩

omit [DecidableEq X] in
/-- The subnetworks attached to a cycle are subnetworks of its top node, with fewer subnetworks. -/
theorem cyclePendants_mem_subnets {i : ℕ} {b : ℝ} {M : PNet X}
    (h : (cyclePendants Ω).getD i none = some (b, M)) :
    M ∈ Ω.top.subnets ∧ M.subnets.length < Ω.top.subnets.length := by
  have hmem : some (b, M) ∈ cyclePendants Ω := by
    rcases lt_or_ge i (cyclePendants Ω).length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi] at h
      exact h ▸ List.getElem_mem hi
    · rw [List.getD_eq_default _ _ hi] at h
      exact absurd h (by simp)
  have hlen := length_subnets_cycle Ω.γ Ω.side₁ Ω.side₂ Ω.ℓ Ω.below
  have htop : Ω.top = Phylogenetics.Net.cycle Ω.γ Ω.side₁ Ω.side₂ Ω.ℓ Ω.below := rfl
  unfold cyclePendants at hmem
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse,
    Option.some.injEq, Prod.mk.injEq] at hmem
  rcases hmem with ((⟨-, rfl⟩ | ⟨n, hn, -, rfl⟩) | hr) | ⟨n, hn, -, rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [htop]
      simp [Phylogenetics.Net.subnets, Net.self_mem_subnets]
    · rw [htop, hlen]
      omega
  · have h1 := Side.mem_subnets_of_mem_nodes hn
    have h2 := (Side.subnets_sublist_of_mem h1).length_le
    refine ⟨?_, ?_⟩
    · rw [htop]
      simp [Phylogenetics.Net.subnets, h1]
    · rw [htop, hlen]
      omega
  · split_ifs at hr <;> simp at hr
  · have h1 := Side.mem_subnets_of_mem_nodes hn
    have h2 := (Side.subnets_sublist_of_mem h1).length_le
    refine ⟨?_, ?_⟩
    · rw [htop]
      simp [Phylogenetics.Net.subnets, h1]
    · rw [htop, hlen]
      omega

/-- Every position of a cycle other than that of the component of the root holds an attached
subnetwork. -/
theorem exists_cyclePendants {i : ℕ} (hi : i < Ω.size)
    (hr : Ω.top = N ∨ i ≠ Ω.side₁.nodes.length + 1) :
    ∃ b M, (cyclePendants Ω).getD i none = some (b, M) := by
  classical
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact ⟨_, _, cyclePendants_zero Ω⟩
  by_cases hip : i ≤ Ω.side₁.nodes.length
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact ⟨_, _, cyclePendants_side₁ Ω (by omega)⟩
  have hq : Ω.size - 1 - i < Ω.side₂.nodes.length := by
    by_cases h : Ω.top = N
    · rw [Net.Cycle.size_of_top_eq Ω h] at hi ⊢
      omega
    · have := hr.resolve_left h
      rw [Net.Cycle.size_of_top_ne Ω h] at hi ⊢
      omega
  have := cyclePendants_side₂ Ω hq
  rw [show Ω.size - (Ω.size - 1 - i + 1) = i by omega] at this
  exact ⟨_, _, this⟩

/-- The component at a position other than that of the root is the set of taxa of the subnetwork
attached there. -/
theorem component_eq_of_cyclePendants {i : ℕ} (hi : i < Ω.size) {b : ℝ} {M : PNet X}
    (h : (cyclePendants Ω).getD i none = some (b, M)) : Ω.component i = M.taxa := by
  rw [component_eq_cyclePendants Ω hi, h]
  rfl

omit [DecidableEq X] in
/-- A proper subnetwork `T` of `N` misses a leaf of `N`, unless the root of `N` is the top node of a
cycle whose two sides are single hybrid edges. -/
theorem exists_leaf_not_mem : ∀ (N T : PNet X), N.leaves.Nodup →
    (∀ γ a b ℓ B, N ≠ Phylogenetics.Net.cycle γ (.hyb a) (.hyb b) ℓ B) → T ∈ N.subnets → T ≠ N →
      ∃ y ∈ N.leaves, y ∉ T.leaves
  | .leaf x, T, _, _, h, hne => by
      simp only [Phylogenetics.Net.subnets, List.mem_singleton] at h
      exact absurd h hne
  | .tree ℓ₁ N₁ ℓ₂ N₂, T, hN, _, h, hne => by
      simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
      simp only [Phylogenetics.Net.leaves, List.nodup_append] at hN
      rcases h with h | h | h
      · exact absurd h hne
      · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (Phylogenetics.Net.leaves_ne_nil N₂)
        refine ⟨y, by simp [Phylogenetics.Net.leaves, hy], fun hyT => ?_⟩
        exact hN.2.2 _ ((Net.leaves_sublist_of_mem_subnets h).subset hyT) _ hy rfl
      · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (Phylogenetics.Net.leaves_ne_nil N₁)
        refine ⟨y, by simp [Phylogenetics.Net.leaves, hy], fun hyT => ?_⟩
        exact hN.2.2 _ hy _ ((Net.leaves_sublist_of_mem_subnets h).subset hyT) rfl
  | .cycle γ S₁ S₂ ℓ B, T, hN, hroot, h, hne => by
      simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
      simp only [Phylogenetics.Net.leaves, List.nodup_append] at hN
      rcases h with h | (h | h) | h
      · exact absurd h hne
      · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (Phylogenetics.Net.leaves_ne_nil B)
        refine ⟨y, by simp [Phylogenetics.Net.leaves, hy], fun hyT => ?_⟩
        exact hN.2.2 _ (List.mem_append_left _
          ((Side.leaves_sublist_of_mem_subnets h).subset hyT)) _ hy rfl
      · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (Phylogenetics.Net.leaves_ne_nil B)
        refine ⟨y, by simp [Phylogenetics.Net.leaves, hy], fun hyT => ?_⟩
        exact hN.2.2 _ (List.mem_append_right _
          ((Side.leaves_sublist_of_mem_subnets h).subset hyT)) _ hy rfl
      · have hBl : T.leaves.Sublist B.leaves := Net.leaves_sublist_of_mem_subnets h
        cases S₁ with
        | node e b M S =>
            obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (Phylogenetics.Net.leaves_ne_nil M)
            refine ⟨y, by simp [Phylogenetics.Net.leaves, Phylogenetics.Side.leaves, hy],
              fun hyT => ?_⟩
            exact hN.2.2 _ (List.mem_append_left _ (by simp [Phylogenetics.Side.leaves, hy])) _
              (hBl.subset hyT) rfl
        | hyb a =>
            cases S₂ with
            | node e b M S =>
                obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (Phylogenetics.Net.leaves_ne_nil M)
                refine ⟨y, by simp [Phylogenetics.Net.leaves, Phylogenetics.Side.leaves, hy],
                  fun hyT => ?_⟩
                exact hN.2.2 _ (List.mem_append_right _ (by simp [Phylogenetics.Side.leaves, hy]))
                  _ (hBl.subset hyT) rfl
            | hyb b => exact absurd rfl (hroot γ a b ℓ B)

/-- **The component of the root is nonempty** if the root of `N` is not the top node of a cycle
whose two sides are single hybrid edges (whose top node is suppressed with the root, leaving the
hybrid node with two parallel edges). -/
theorem root_component_nonempty (hN : N.leaves.Nodup)
    (hroot : ∀ γ a b ℓ B, N ≠ Phylogenetics.Net.cycle γ (.hyb a) (.hyb b) ℓ B) (hne : Ω.top ≠ N) :
    (N.taxa \ Ω.top.taxa).Nonempty := by
  obtain ⟨y, hy, hy'⟩ := exists_leaf_not_mem N Ω.top hN hroot Ω.mem hne
  exact ⟨y, mem_sdiff.2 ⟨by simpa [Phylogenetics.Net.taxa] using hy,
    by simpa [Phylogenetics.Net.taxa] using hy'⟩⟩

end Components

end Snaq
