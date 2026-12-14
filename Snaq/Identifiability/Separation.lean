module

public import Snaq.Identifiability.Defs
public import Snaq.Identifiability.Closed
public import Snaq.Components.Pairs
public import Phylogenetics.NMSC.Level1.GeneTrees
import all Phylogenetics.NMSC.Level1.Consistency
import all Phylogenetics.NMSC.Level1.Symmetry
import all Phylogenetics.NMSC.Level1.Cycle
import all Phylogenetics.NMSC.Level1.Context

/-! # Separations, edges and components of a cycle under the model's parameters

* `Snaq.Net.Weak`: nonnegative edge lengths and inheritance probabilities in `[0, 1]`, the
  parameters of `Snaq.Stochastic`, `Snaq.A1` and `Snaq.A1Without`, as a recursive property kept by
  subnetworks and contexts.
* The separations of pairs of taxa: `0 ≤ pairSep ≤ 1` (`Snaq.pairSep_nonneg`,
  `Snaq.pairSep_le_one`); the separation of two taxa of a component of a cycle is positive
  (`Snaq.cyclePairSep_pos`). The coalescent keeps every lineage apart on every edge with positive
  probability (`Snaq.forestDistOf_singletons_pos`); for the component of the root, the four
  lineages of the context then reach its root apart with positive probability, and the CF of
  `w w' | ∙∙` in the context is at most `1 - (2/3)` that probability (`Snaq.rootPairSep_pos`).
* The edges of a cycle have nonnegative lengths, the tree edges positive ones under A1
  (`Snaq.edgeLen_nonneg`, `Snaq.edgeLen_pos_of_A1`); every component of a cycle has a taxon
  (`Snaq.component_nonempty`).
* `Snaq.quartetCF_eq_pcf_single`, `Snaq.quartetCF_eq_pcf_pair`, `Snaq.quartetCF_eq_pcf_two`:
  `Snaq.quartetCF_eq_pairCycleCF` for four taxa in distinct components, a pair and two taxa, and
  two pairs. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

universe u

local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side

variable {X : Type u}

/-! ### Nonnegative parameters -/

mutual
/-- Nonnegative edge lengths and inheritance probabilities in `[0, 1]`. -/
def Net.Weak : PNet X → Prop
  | .leaf _ => True
  | .tree ℓ₁ N₁ ℓ₂ N₂ => 0 ≤ ℓ₁ ∧ 0 ≤ ℓ₂ ∧ Net.Weak N₁ ∧ Net.Weak N₂
  | .cycle γ S₁ S₂ ℓ N => 0 ≤ γ ∧ γ ≤ 1 ∧ 0 ≤ ℓ ∧ Side.Weak S₁ ∧ Side.Weak S₂ ∧ Net.Weak N

/-- Nonnegative edge lengths along a side, and below it. -/
def Side.Weak : PSide X → Prop
  | .hyb ℓ => 0 ≤ ℓ
  | .node ℓ b N S => 0 ≤ ℓ ∧ 0 ≤ b ∧ Net.Weak N ∧ Side.Weak S
end

mutual
/-- Nonnegative edges and inheritance probabilities in `[0, 1]` give `Snaq.Net.Weak`. -/
theorem Net.weak_of_nonneg : ∀ N : PNet X, Net.EdgesNonneg N →
    (∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 ≤ γ ∧ γ ≤ 1) →
      Net.Weak N
  | .leaf _, _, _ => trivial
  | .tree ℓ₁ N₁ ℓ₂ N₂, ⟨h₁, h₂, hN₁, hN₂⟩, hγ =>
      ⟨h₁, h₂, Net.weak_of_nonneg N₁ hN₁ fun γ S₁ S₂ ℓ B h =>
          hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Net.subnets, h]),
        Net.weak_of_nonneg N₂ hN₂ fun γ S₁ S₂ ℓ B h =>
          hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Net.subnets, h])⟩
  | .cycle γ S₁ S₂ ℓ N, ⟨hℓ, hS₁, hS₂, hN⟩, hγ =>
      ⟨(hγ γ S₁ S₂ ℓ N (by simp [Phylogenetics.Net.subnets])).1,
        (hγ γ S₁ S₂ ℓ N (by simp [Phylogenetics.Net.subnets])).2, hℓ,
        Side.weak_of_nonneg S₁ hS₁ fun γ' T₁ T₂ ℓ' B h =>
          hγ γ' T₁ T₂ ℓ' B (by simp [Phylogenetics.Net.subnets, h]),
        Side.weak_of_nonneg S₂ hS₂ fun γ' T₁ T₂ ℓ' B h =>
          hγ γ' T₁ T₂ ℓ' B (by simp [Phylogenetics.Net.subnets, h]),
        Net.weak_of_nonneg N hN fun γ' T₁ T₂ ℓ' B h =>
          hγ γ' T₁ T₂ ℓ' B (by simp [Phylogenetics.Net.subnets, h])⟩

/-- The same along a side. -/
theorem Side.weak_of_nonneg : ∀ S : PSide X, Side.EdgesNonneg S →
    (∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ S.subnets → 0 ≤ γ ∧ γ ≤ 1) →
      Side.Weak S
  | .hyb _, h, _ => h
  | .node ℓ b N S, ⟨hℓ, hb, hN, hS⟩, hγ =>
      ⟨hℓ, hb, Net.weak_of_nonneg N hN fun γ T₁ T₂ ℓ' B h =>
          hγ γ T₁ T₂ ℓ' B (by simp [Phylogenetics.Side.subnets, h]),
        Side.weak_of_nonneg S hS fun γ T₁ T₂ ℓ' B h =>
          hγ γ T₁ T₂ ℓ' B (by simp [Phylogenetics.Side.subnets, h])⟩
end

mutual
/-- The edge lengths of A1 are nonnegative. -/
theorem Net.edgesNonneg_of_A1 : ∀ N : PNet X, Net.EdgesA1 N → Net.EdgesNonneg N
  | .leaf _, _ => trivial
  | .tree _ N₁ _ N₂, ⟨h₁, h₂, hN₁, hN₂⟩ =>
      ⟨h₁.le, h₂.le, Net.edgesNonneg_of_A1 N₁ hN₁, Net.edgesNonneg_of_A1 N₂ hN₂⟩
  | .cycle _ S₁ S₂ _ N, ⟨hℓ, hS₁, hS₂, hN⟩ =>
      ⟨hℓ.le, Side.edgesNonneg_of_A1 S₁ hS₁, Side.edgesNonneg_of_A1 S₂ hS₂,
        Net.edgesNonneg_of_A1 N hN⟩

/-- The same along a side. -/
theorem Side.edgesNonneg_of_A1 : ∀ S : PSide X, Side.EdgesA1 S → Side.EdgesNonneg S
  | .hyb _, h => h
  | .node _ _ N S, ⟨hℓ, hb, hN, hS⟩ =>
      ⟨hℓ.le, hb.le, Net.edgesNonneg_of_A1 N hN, Side.edgesNonneg_of_A1 S hS⟩
end

/-- A network of `Snaq.Stochastic` has nonnegative parameters. -/
theorem Stochastic.weak {N : PNet X} (h : Stochastic N) : Net.Weak N :=
  Net.weak_of_nonneg N h.2.2.1 h.2.2.2

/-- A network under A1 has nonnegative parameters. -/
theorem A1.weak {N : PNet X} (h : A1 N) : Net.Weak N :=
  Net.weak_of_nonneg N (Net.edgesNonneg_of_A1 N h.2.2.1) fun γ S₁ S₂ ℓ B hm =>
    ⟨(h.2.2.2 γ S₁ S₂ ℓ B hm).1.le, (h.2.2.2 γ S₁ S₂ ℓ B hm).2.le⟩

/-- A network with the parameters of `N'` has nonnegative parameters. -/
theorem A1Without.weak {N : PNet X} {Ω : N.Cycle} (h : A1Without N Ω) : Net.Weak N := by
  refine Net.weak_of_nonneg N (Net.edgesNonneg_of_A1 N h.2.2.1) fun γ S₁ S₂ ℓ B hm => ?_
  by_cases ht : Phylogenetics.Net.cycle γ S₁ S₂ ℓ B = Ω.top
  · have hγ : γ = Ω.γ := by
      unfold Phylogenetics.Net.Cycle.top at ht
      injection ht
    rw [hγ]
    rcases h.2.2.2.1 with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  · exact ⟨(h.2.2.2.2 γ S₁ S₂ ℓ B hm ht).1.le, (h.2.2.2.2 γ S₁ S₂ ℓ B hm ht).2.le⟩

mutual
/-- The subnetworks of a network with nonnegative parameters have nonnegative parameters. -/
theorem Net.weak_of_mem_subnets : ∀ {N M : PNet X}, M ∈ N.subnets → Net.Weak N → Net.Weak M
  | .leaf x, M, h, hN => by
    simp only [Phylogenetics.Net.subnets, List.mem_singleton] at h
    subst h
    exact hN
  | .tree ℓ₁ N₁ ℓ₂ N₂, M, h, hN => by
    simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact hN
    · exact Net.weak_of_mem_subnets h hN.2.2.1
    · exact Net.weak_of_mem_subnets h hN.2.2.2
  | .cycle γ S₁ S₂ ℓ N, M, h, hN => by
    simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
    rcases h with rfl | (h | h) | h
    · exact hN
    · exact Side.weak_of_mem_subnets h hN.2.2.2.1
    · exact Side.weak_of_mem_subnets h hN.2.2.2.2.1
    · exact Net.weak_of_mem_subnets h hN.2.2.2.2.2

/-- The same for the subnetworks hanging from a side. -/
theorem Side.weak_of_mem_subnets : ∀ {S : PSide X} {M : PNet X}, M ∈ S.subnets → Side.Weak S →
    Net.Weak M
  | .hyb ℓ, M, h, _ => by simp [Phylogenetics.Side.subnets] at h
  | .node ℓ b N S, M, h, hS => by
    simp only [Phylogenetics.Side.subnets, List.mem_append] at h
    rcases h with h | h
    · exact Net.weak_of_mem_subnets h hS.2.2.1
    · exact Side.weak_of_mem_subnets h hS.2.2.2
end

open Classical in
mutual
/-- The context of a subnetwork has nonnegative parameters. -/
theorem Net.weak_punch (C : PNet X) : ∀ N : PNet X, Net.Weak N → Net.Weak (Net.punch C N)
  | .leaf x, _ => by
    unfold Net.punch
    split_ifs <;> trivial
  | .tree ℓ₁ N₁ ℓ₂ N₂, ⟨h₁, h₂, hN₁, hN₂⟩ => by
    unfold Net.punch
    split_ifs
    · trivial
    · exact ⟨h₁, h₂, Net.weak_punch C N₁ hN₁, Net.weak_punch C N₂ hN₂⟩
  | .cycle γ S₁ S₂ ℓ N, ⟨hγ₀, hγ₁, hℓ, hS₁, hS₂, hN⟩ => by
    unfold Net.punch
    split_ifs
    · trivial
    · exact ⟨hγ₀, hγ₁, hℓ, Side.weak_punch C S₁ hS₁, Side.weak_punch C S₂ hS₂,
        Net.weak_punch C N hN⟩

/-- The same along a side. -/
theorem Side.weak_punch (C : PNet X) : ∀ S : PSide X, Side.Weak S → Side.Weak (Side.punch C S)
  | .hyb _, h => h
  | .node ℓ b N S, ⟨hℓ, hb, hN, hS⟩ => by
    unfold Side.punch
    exact ⟨hℓ, hb, Net.weak_punch C N hN, Side.weak_punch C S hS⟩
end

/-! ### The coalescent with nonnegative parameters -/

section Coalescent

variable {α : Type*} {L : Type*} [Fintype L] [DecidableEq L]

mutual
/-- With nonnegative parameters and inputs, the coalescent has nonnegative weights. -/
theorem Net.forestDistOf_nonneg (ι : α → Finset (Finset L) → ℝ) (hι : ∀ a F, 0 ≤ ι a F) :
    ∀ N : PNet α, Net.Weak N → ∀ G, 0 ≤ N.forestDistOf ι G
  | .leaf a, _, G => hι a G
  | .tree ℓ₁ N₁ ℓ₂ N₂, ⟨h₁, h₂, hN₁, hN₂⟩, G =>
      forestUnion_nonneg (vecMul_kingmanTransition_nonneg (Net.forestDistOf_nonneg ι hι N₁ hN₁) h₁)
        (vecMul_kingmanTransition_nonneg (Net.forestDistOf_nonneg ι hι N₂ hN₂) h₂) G
  | .cycle γ S₁ S₂ ℓ N, ⟨hγ₀, hγ₁, hℓ, hS₁, hS₂, hN⟩, G => by
      simp only [Phylogenetics.Net.forestDistOf]
      exact Finset.sum_nonneg fun F _ => mul_nonneg
        (vecMul_kingmanTransition_nonneg (Net.forestDistOf_nonneg ι hι N hN) hℓ F)
        (Finset.sum_nonneg fun A _ => mul_nonneg
          (mul_nonneg (pow_nonneg hγ₀ _) (pow_nonneg (by linarith) _))
          (forestUnion_nonneg (Side.forestDistOf_nonneg ι hι S₁ hS₁ _)
            (Side.forestDistOf_nonneg ι hι S₂ hS₂ _) G))

/-- The same along a side. -/
theorem Side.forestDistOf_nonneg (ι : α → Finset (Finset L) → ℝ) (hι : ∀ a F, 0 ≤ ι a F) :
    ∀ S : PSide α, Side.Weak S → ∀ F G, 0 ≤ S.forestDistOf ι F G
  | .hyb _, h, F, G => kingmanTransition_nonneg h F G
  | .node _ _ N S, ⟨hℓ, hb, hN, hS⟩, F, G =>
      vecMul_kingmanTransition_nonneg (forestUnion_nonneg (Side.forestDistOf_nonneg ι hι S hS F)
        (vecMul_kingmanTransition_nonneg (Net.forestDistOf_nonneg ι hι N hN) hb)) hℓ G
end

/-- A forest of singletons: every lineage is its own root. -/
def IsSingletons (F : Finset (Finset L)) : Prop := ∀ C ∈ F, #C = 1

omit [Fintype L] in
/-- A union of forests of singletons is one. -/
theorem IsSingletons.union {F F' : Finset (Finset L)} (h : IsSingletons F)
    (h' : IsSingletons F') : IsSingletons (F ∪ F') := fun C hC => by
  rcases mem_union.1 hC with hC | hC
  · exact h C hC
  · exact h' C hC

omit [Fintype L] in
/-- A union of forests of singletons is one. -/
theorem isSingletons_biUnion {β : Type*} [DecidableEq β] (s : Finset β)
    {E : β → Finset (Finset L)} (hE : ∀ b, IsSingletons (E b)) : IsSingletons (s.biUnion E) :=
  fun C hC => by
    obtain ⟨b, -, hb⟩ := mem_biUnion.1 hC
    exact hE b C hb

omit [Fintype L] in
/-- A forest of singletons is a forest. -/
theorem IsSingletons.isForest {F : Finset (Finset L)} (h : IsSingletons F) : IsForest F := by
  refine ⟨fun C hC => card_pos.1 (by rw [h C hC]; norm_num), fun A hA B hB => ?_⟩
  obtain ⟨a, rfl⟩ := card_eq_one.1 (h A hA)
  obtain ⟨b, rfl⟩ := card_eq_one.1 (h B hB)
  by_cases hab : a = b
  · exact Or.inl (by rw [hab])
  · exact Or.inr (Or.inr (disjoint_singleton.2 hab))

/-- The roots of a forest of singletons are all its clusters. -/
theorem IsSingletons.roots_eq {F : Finset (Finset L)} (h : IsSingletons F) : roots F = F := by
  refine Finset.filter_true_of_mem fun A hA B hB hAB => ?_
  have hA1 := h A hA
  have hB1 := h B hB
  exact (eq_of_subset_of_card_le hAB (by rw [hA1, hB1])).symm

omit [Fintype L] in
/-- The part of a forest below all its clusters is the forest. -/
theorem forestBelow_self (F : Finset (Finset L)) : forestBelow F F = F :=
  Finset.filter_true_of_mem fun B hB => ⟨B, hB, subset_rfl⟩

omit [Fintype L] in
/-- The part of a forest below no root is empty. -/
theorem forestBelow_empty (F : Finset (Finset L)) : forestBelow F ∅ = ∅ :=
  Finset.filter_false_of_mem fun _ _ ⟨C, hC, _⟩ => absurd hC (Finset.notMem_empty C)

/-- A forest stays unchanged for a time `t` with positive probability. -/
theorem kingmanTransition_self_pos {F : Finset (Finset L)} (hF : IsForest F) (t : ℝ) :
    0 < kingmanTransition t F F := by
  rw [kingmanTransition_apply_self hF]
  exact Real.exp_pos _

omit [DecidableEq L] in
/-- One term of `μ ᵥ* M` with nonnegative entries bounds it from below. -/
theorem le_vecMul {μ : Finset (Finset L) → ℝ} {M : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ}
    (hμ : ∀ F, 0 ≤ μ F) (hM : ∀ F G, 0 ≤ M F G) (F G : Finset (Finset L)) :
    μ F * M F G ≤ (μ ᵥ* M) G :=
  Finset.single_le_sum (f := fun F => μ F * M F G) (fun F _ => mul_nonneg (hμ F) (hM F G))
    (mem_univ F)

/-- One term of `forestUnion` with nonnegative weights bounds it from below. -/
theorem le_forestUnion {μ ν : Finset (Finset L) → ℝ} (hμ : ∀ F, 0 ≤ μ F) (hν : ∀ F, 0 ≤ ν F)
    (F F' : Finset (Finset L)) : μ F * ν F' ≤ forestUnion μ ν (F ∪ F') := by
  unfold forestUnion
  have h1 : (if F ∪ F' = F ∪ F' then μ F * ν F' else 0) ≤
      ∑ F'', if F ∪ F'' = F ∪ F' then μ F * ν F'' else 0 :=
    Finset.single_le_sum (f := fun F'' => if F ∪ F'' = F ∪ F' then μ F * ν F'' else 0)
      (fun F'' _ => by split_ifs <;> [exact mul_nonneg (hμ F) (hν F''); exact le_rfl]) (mem_univ F')
  rw [ite_eq_left rfl] at h1
  refine h1.trans (Finset.single_le_sum (f := fun F₀ => ∑ F'', if F₀ ∪ F'' = F ∪ F' then
      μ F₀ * ν F'' else 0) (fun F₀ _ => Finset.sum_nonneg fun F'' _ => by
        split_ifs <;> [exact mul_nonneg (hμ F₀) (hν F''); exact le_rfl]) (mem_univ F))

variable [DecidableEq α]

mutual
/-- **Every lineage apart, with positive probability**: if every leaf `a` holds the forest of
singletons `E a` with positive probability, the forest at the root of a network with nonnegative
parameters is the union of these forests (no coalescence anywhere) with positive probability. -/
theorem Net.forestDistOf_singletons_pos (ι : α → Finset (Finset L) → ℝ) (hι : ∀ a F, 0 ≤ ι a F)
    (E : α → Finset (Finset L)) (hE : ∀ a, 0 < ι a (E a)) (hEs : ∀ a, IsSingletons (E a)) :
    ∀ N : PNet α, Net.Weak N → 0 < N.forestDistOf ι (N.leaves.toFinset.biUnion E)
  | .leaf a, _ => by
    simp only [Phylogenetics.Net.forestDistOf, Phylogenetics.Net.leaves, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, singleton_biUnion]
    exact hE a
  | .tree ℓ₁ N₁ ℓ₂ N₂, ⟨h₁, h₂, hN₁, hN₂⟩ => by
    simp only [Phylogenetics.Net.forestDistOf, Phylogenetics.Net.leaves, List.toFinset_append,
      union_biUnion]
    have hU₁ := (isSingletons_biUnion N₁.leaves.toFinset hEs).isForest
    have hU₂ := (isSingletons_biUnion N₂.leaves.toFinset hEs).isForest
    have hμ₁ := Net.forestDistOf_nonneg ι hι N₁ hN₁
    have hμ₂ := Net.forestDistOf_nonneg ι hι N₂ hN₂
    refine lt_of_lt_of_le ?_ (le_forestUnion (vecMul_kingmanTransition_nonneg hμ₁ h₁)
      (vecMul_kingmanTransition_nonneg hμ₂ h₂) _ _)
    refine mul_pos (lt_of_lt_of_le ?_ (le_vecMul hμ₁ (fun F G => kingmanTransition_nonneg h₁ F G)
      (N₁.leaves.toFinset.biUnion E) _)) (lt_of_lt_of_le ?_ (le_vecMul hμ₂
        (fun F G => kingmanTransition_nonneg h₂ F G) (N₂.leaves.toFinset.biUnion E) _))
    · exact mul_pos (Net.forestDistOf_singletons_pos ι hι E hE hEs N₁ hN₁)
        (kingmanTransition_self_pos hU₁ ℓ₁)
    · exact mul_pos (Net.forestDistOf_singletons_pos ι hι E hE hEs N₂ hN₂)
        (kingmanTransition_self_pos hU₂ ℓ₂)
  | .cycle γ S₁ S₂ ℓ B, ⟨hγ₀, hγ₁, hℓ, hS₁, hS₂, hB⟩ => by
    simp only [Phylogenetics.Net.forestDistOf, Phylogenetics.Net.leaves, List.toFinset_append,
      union_biUnion]
    set U₁ := S₁.leaves.toFinset.biUnion E
    set U₂ := S₂.leaves.toFinset.biUnion E
    set UB := B.leaves.toFinset.biUnion E
    have hUB : IsSingletons UB := isSingletons_biUnion _ hEs
    have hμ := Net.forestDistOf_nonneg ι hι B hB
    have hμ' := vecMul_kingmanTransition_nonneg hμ hℓ
    have hside₁ := Side.forestDistOf_nonneg ι hι S₁ hS₁
    have hside₂ := Side.forestDistOf_nonneg ι hι S₂ hS₂
    -- the terms of the sum are nonnegative
    have hterm : ∀ F A, 0 ≤ γ ^ #A * (1 - γ) ^ #(roots F \ A) *
        forestUnion (S₁.forestDistOf ι (forestBelow F A))
          (S₂.forestDistOf ι (forestBelow F (roots F \ A))) (U₁ ∪ U₂ ∪ UB) := fun F A =>
      mul_nonneg (mul_nonneg (pow_nonneg hγ₀ _) (pow_nonneg (by linarith) _))
        (forestUnion_nonneg (hside₁ _) (hside₂ _) _)
    have hin : ∀ F, 0 ≤ ∑ A ∈ (roots F).powerset, γ ^ #A * (1 - γ) ^ #(roots F \ A) *
        forestUnion (S₁.forestDistOf ι (forestBelow F A))
          (S₂.forestDistOf ι (forestBelow F (roots F \ A))) (U₁ ∪ U₂ ∪ UB) := fun F =>
      Finset.sum_nonneg fun A _ => hterm F A
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun F _ => mul_nonneg (hμ' F) (hin F))
      (mem_univ UB))
    refine mul_pos (lt_of_lt_of_le (mul_pos (Net.forestDistOf_singletons_pos ι hι E hE hEs B hB)
      (kingmanTransition_self_pos hUB.isForest ℓ)) (le_vecMul hμ
        (fun F G => kingmanTransition_nonneg hℓ F G) UB UB)) ?_
    have hU₁ := Side.forestDistOf_singletons_pos ι hι E hE hEs S₁ hS₁
    have hU₂ := Side.forestDistOf_singletons_pos ι hι E hE hEs S₂ hS₂
    have hemp : IsSingletons (∅ : Finset (Finset L)) := fun C hC => absurd hC (Finset.notMem_empty C)
    by_cases hγ : 0 < γ
    · -- every lineage takes the hybrid edge of `γ`
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun A _ => hterm UB A)
        (mem_powerset_self (roots UB)))
      rw [Finset.sdiff_self, hUB.roots_eq, forestBelow_self, forestBelow_empty, card_empty, pow_zero,
        mul_one]
      refine mul_pos (pow_pos hγ _) (lt_of_lt_of_le (mul_pos (hU₁ UB hUB) (hU₂ ∅ hemp))
        ((le_forestUnion (hside₁ _) (hside₂ _) _ _).trans_eq ?_))
      congr 1
      ext C
      simp only [mem_union, empty_union]
      tauto
    · -- `γ = 0`: every lineage takes the other hybrid edge
      have hγ0 : γ = 0 := le_antisymm (not_lt.1 hγ) hγ₀
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun A _ => hterm UB A)
        (empty_mem_powerset (roots UB)))
      rw [sdiff_empty, hUB.roots_eq, forestBelow_self, forestBelow_empty, card_empty, pow_zero,
        one_mul, hγ0, sub_zero, one_pow, one_mul]
      refine lt_of_lt_of_le (mul_pos (hU₁ ∅ hemp) (hU₂ UB hUB))
        ((le_forestUnion (hside₁ _) (hside₂ _) _ _).trans_eq ?_)
      congr 1
      ext C
      simp only [mem_union, empty_union]
      tauto

/-- The same along a side, the forest of singletons `F` entering at its bottom. -/
theorem Side.forestDistOf_singletons_pos (ι : α → Finset (Finset L) → ℝ)
    (hι : ∀ a F, 0 ≤ ι a F) (E : α → Finset (Finset L)) (hE : ∀ a, 0 < ι a (E a))
    (hEs : ∀ a, IsSingletons (E a)) :
    ∀ S : PSide α, Side.Weak S → ∀ F, IsSingletons F →
      0 < S.forestDistOf ι F (F ∪ S.leaves.toFinset.biUnion E)
  | .hyb ℓ, h, F, hF => by
    simp only [Phylogenetics.Side.forestDistOf, Phylogenetics.Side.leaves, List.toFinset_nil,
      biUnion_empty, union_empty]
    exact kingmanTransition_self_pos hF.isForest ℓ
  | .node ℓ b M S, ⟨hℓ, hb, hM, hS⟩, F, hF => by
    simp only [Phylogenetics.Side.forestDistOf, Phylogenetics.Side.leaves, List.toFinset_append,
      union_biUnion]
    set UM := M.leaves.toFinset.biUnion E
    set US := S.leaves.toFinset.biUnion E
    have hG : IsSingletons (F ∪ (UM ∪ US)) :=
      hF.union ((isSingletons_biUnion _ hEs).union (isSingletons_biUnion _ hEs))
    have hμ := Net.forestDistOf_nonneg ι hι M hM
    have hside := Side.forestDistOf_nonneg ι hι S hS
    have hu := forestUnion_nonneg (hside F) (vecMul_kingmanTransition_nonneg hμ hb)
    refine lt_of_lt_of_le (mul_pos ?_ (kingmanTransition_self_pos hG.isForest ℓ))
      (le_vecMul hu (fun F G => kingmanTransition_nonneg hℓ F G) (F ∪ (UM ∪ US)) _)
    refine lt_of_lt_of_le (mul_pos (Side.forestDistOf_singletons_pos ι hι E hE hEs S hS F hF)
      (lt_of_lt_of_le (mul_pos (Net.forestDistOf_singletons_pos ι hι E hE hEs M hM)
        (kingmanTransition_self_pos (isSingletons_biUnion _ hEs).isForest b))
        (le_vecMul hμ (fun F G => kingmanTransition_nonneg hb F G) UM UM)))
      ((le_forestUnion (hside F) (vecMul_kingmanTransition_nonneg hμ hb) _ _).trans_eq ?_)
    congr 1
    ext C
    simp only [mem_union]
    tauto
end

end Coalescent

/-! ### Separations -/

variable [DecidableEq X]

/-- The leaves of a network from which the two lineages of `![a, b]` are sampled hold, together,
the two singletons. -/
theorem biUnion_sampledAt_pair (M : PNet X) {a b : X} (ha : a ∈ M.taxa) (hb : b ∈ M.taxa) :
    M.leaves.toFinset.biUnion (sampledAt ![a, b]) = {{0}, {1}} := by
  ext C
  simp only [mem_biUnion, List.mem_toFinset, sampledAt, mem_image, mem_filter, mem_univ, true_and,
    mem_insert, mem_singleton]
  constructor
  · rintro ⟨x, -, l, -, rfl⟩
    fin_cases l <;> simp
  · rintro (rfl | rfl)
    · exact ⟨a, by simpa [Phylogenetics.Net.taxa] using ha, 0, rfl, rfl⟩
    · exact ⟨b, by simpa [Phylogenetics.Net.taxa] using hb, 1, rfl, rfl⟩

/-- The forests at the leaves are singletons. -/
theorem isSingletons_sampledAt {L : Type*} [Fintype L] [DecidableEq L] (s : L → X) (x : X) :
    IsSingletons (sampledAt s x) := fun C hC => by
  obtain ⟨l, -, rfl⟩ := mem_image.1 hC
  exact card_singleton l

/-- **The separation of two taxa of a subnetwork is positive**: under nonnegative parameters, the
two lineages stay apart up to the top of the edge above it with positive probability. -/
theorem pairSep_pos_of_weak (M : PNet X) (hM : Net.Weak M) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {a b : X}
    (ha : a ∈ M.taxa) (hb : b ∈ M.taxa) : 0 < pairSep M ℓ a b := by
  unfold pairSep
  rw [Phylogenetics.Net.forestDist_eq]
  have hι : ∀ x F, 0 ≤ sampledInput ![a, b] x F := fun x F => by
    unfold sampledInput
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hpos := Net.forestDistOf_singletons_pos (sampledInput ![a, b]) hι (sampledAt ![a, b])
    (fun x => by simp [sampledInput]) (isSingletons_sampledAt _) M hM
  rw [biUnion_sampledAt_pair M ha hb] at hpos
  have hF : IsForest ({{0}, {1}} : Finset (Finset (Fin 2))) := by
    refine IsSingletons.isForest fun C hC => ?_
    simp only [mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl <;> rfl
  exact lt_of_lt_of_le (mul_pos hpos (kingmanTransition_self_pos hF ℓ))
    (le_vecMul (Net.forestDistOf_nonneg _ hι M hM) (fun F G => kingmanTransition_nonneg hℓ F G)
      _ _)

/-- The forests of the NMSC on a network with distinct leaves, carried along an edge of length
`t ≥ 0`, form a probability distribution. -/
theorem sum_forestDist_vecMul {L : Type*} [Fintype L] [DecidableEq L] (M : PNet X)
    (hM : M.leaves.Nodup) (s : L → X) (t : ℝ) :
    ∑ G, (M.forestDist s ᵥ* kingmanTransition t) G = 1 := by
  have hE : ∀ x ∈ M.leaves, IsGoodForest (sampledAt s x) := fun _ _ => isGoodForest_singletons _
  have hdisj : ∀ x ∈ M.leaves, ∀ y ∈ M.leaves, x ≠ y →
      Disjoint (lineages (sampledAt s x)) (lineages (sampledAt s y)) :=
    fun _ _ _ _ h => disjoint_lineages_sampledAt s h
  have hsum : ∑ F, M.forestDist s F = 1 := by
    rw [Phylogenetics.Net.forestDist_eq]
    exact Phylogenetics.Net.forestDistOf_single_sum M hM (sampledAt s) hE hdisj
  simp only [vecMul, dotProduct]
  rw [Finset.sum_comm, ← hsum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [← Finset.mul_sum]
  by_cases hF : M.forestDist s F = 0
  · rw [hF, zero_mul]
  · rw [Phylogenetics.Net.forestDist_eq] at hF
    have hFg := (Phylogenetics.Net.forestDistOf_single_support M hM (sampledAt s) hE hdisj hF).1
    rw [kingmanTransition_sum hFg.1, mul_one]

/-- The separation of two taxa is nonnegative. -/
theorem pairSep_nonneg (M : PNet X) (hM : Net.Weak M) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a b : X) :
    0 ≤ pairSep M ℓ a b := by
  unfold pairSep
  rw [Phylogenetics.Net.forestDist_eq]
  exact vecMul_kingmanTransition_nonneg (Net.forestDistOf_nonneg _ (fun x F => by
    unfold sampledInput
    rw [Pi.single_apply]
    split_ifs <;> norm_num) M hM) hℓ _

/-- The separation of two taxa is a probability: at most `1`. -/
theorem pairSep_le_one (M : PNet X) (hM : Net.Weak M) (hnd : M.leaves.Nodup) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (a b : X) : pairSep M ℓ a b ≤ 1 := by
  have hnn : ∀ G, 0 ≤ (M.forestDist ![a, b] ᵥ* kingmanTransition ℓ) G := fun G => by
    rw [Phylogenetics.Net.forestDist_eq]
    exact vecMul_kingmanTransition_nonneg (Net.forestDistOf_nonneg _ (fun x F => by
      unfold sampledInput
      rw [Pi.single_apply]
      split_ifs <;> norm_num) M hM) hℓ _
  rw [← sum_forestDist_vecMul M hnd ![a, b] ℓ]
  exact Finset.single_le_sum (fun G _ => hnn G) (mem_univ _)

/-- The forest of the four singletons. -/
theorem quartetScore_singletons :
    quartetScore ((univ : Finset (Fin 4)).image fun l => ({l} : Finset (Fin 4))) = 1 / 3 := by
  unfold quartetScore
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]

/-- **Four lineages that enter the population above the root apart give each split with
probability `1/3`.** -/
theorem splitProb_singletons :
    ∑ G, (if ({0, 1} : Finset (Fin 4)) ∈ unroot G then
      kingmanAbsorption ((univ : Finset (Fin 4)).image fun l => ({l} : Finset (Fin 4))) G
        else 0) = 1 / 3 := by
  set S := (univ : Finset (Fin 4)).image fun l => ({l} : Finset (Fin 4))
  have hS : IsGoodForest S := isGoodForest_singletons _
  have hscore := niceKernel_kingmanAbsorption.score hS (disjoint_empty_right _)
    (by rw [lineages_image_singleton]; decide)
  rw [quartetScore_singletons] at hscore
  rw [← hscore]
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases hG : kingmanAbsorption S G = 0
  · rw [hG, zero_mul]
    split_ifs <;> rfl
  obtain ⟨hGg, -, hGl, hroot⟩ := kingmanAbsorption_support_good hS hG
  have huniv : (univ : Finset (Fin 4)) ∈ G := by
    have := lineages_mem_of_card_roots_eq_one (hroot ⟨{0}, by simp [S]⟩)
    rwa [hGl, lineages_image_singleton] at this
  rw [quartetScore_eq_of_univ_mem hGg huniv]
  split_ifs <;> simp

/-- **The separation of two taxa of the component of the root is positive** (under nonnegative
parameters): in the context of `C`, the lineages of `w`, `w'` and the two lineages arriving at the
hole reach the root apart with some probability `p > 0`, and the CF of `w w' | ∙∙` is at most
`1 - (2/3) p`. -/
theorem rootPairSep_pos {N C : PNet X} (hN : N.leaves.Nodup) (hW : Net.Weak N)
    (hC : C ∈ N.subnets) {w w' : X} (hw : w ∈ N.taxa) (hw' : w' ∈ N.taxa) (hwC : w ∉ C.taxa)
    (hw'C : w' ∉ C.taxa) (hww : w ≠ w') : 0 < rootPairSep N C w w' := by
  set K := Net.punch C N with hKdef
  have hK : none ∈ K.leaves := Net.none_mem_leaves_punch C N hC
  have hNK : N = K.bind fun o => o.elim C Phylogenetics.Net.leaf := (Net.bind_punch C N).symm
  obtain ⟨hKnd, -, -⟩ := ns_context_nodup hN hK hNK
  have hmemK : ∀ z ∈ N.taxa, z ∉ C.taxa → some z ∈ K.leaves := fun z hz hzC => by
    rcases ns_context_cover hNK (by simpa [Phylogenetics.Net.taxa] using hz) with h | h
    · exact absurd (by simpa [Phylogenetics.Net.taxa] using h) hzC
    · exact h
  have hKw := hmemK w hw hwC
  have hKw' := hmemK w' hw' hw'C
  have hKW : Net.Weak K := Net.weak_punch C N hW
  set μ := K.forestDistOf (rootInput w w') with hμdef
  have hμ : μ = K.forestDistOf fun o => Pi.single (rootForest w w' o) 1 := by
    rw [hμdef, rootInput_eq]
  have hι : ∀ o F, 0 ≤ (Pi.single (rootForest w w' o) (1 : ℝ) : Finset (Finset (Fin 4)) → ℝ) F :=
    fun o F => by rw [Pi.single_apply]; split_ifs <;> norm_num
  have hμnn : ∀ F, 0 ≤ μ F := fun F => by
    rw [hμ]
    exact Net.forestDistOf_nonneg _ hι K hKW F
  have hEs : ∀ o, IsSingletons (rootForest w w' o) := fun o C hC => by
    cases o with
    | none =>
      simp only [rootForest, mem_insert, mem_singleton] at hC
      rcases hC with rfl | rfl <;> rfl
    | some z =>
      obtain ⟨l, -, rfl⟩ := mem_image.1 hC
      exact card_singleton l
  -- the four lineages reach the root of the context apart with positive probability
  set S := (univ : Finset (Fin 4)).image fun l => ({l} : Finset (Fin 4)) with hSdef
  have hU : K.leaves.toFinset.biUnion (rootForest w w') = S := by
    ext C
    constructor
    · intro hC
      obtain ⟨l, rfl⟩ := card_eq_one.1 (isSingletons_biUnion K.leaves.toFinset hEs C hC)
      exact mem_image.2 ⟨l, mem_univ _, rfl⟩
    · intro hC
      obtain ⟨l, -, rfl⟩ := mem_image.1 hC
      rw [mem_biUnion]
      fin_cases l
      · exact ⟨some w, List.mem_toFinset.2 hKw, by simp [rootForest]⟩
      · exact ⟨some w', List.mem_toFinset.2 hKw', by simp [rootForest, hww.symm]⟩
      · exact ⟨none, List.mem_toFinset.2 hK, by simp [rootForest]⟩
      · exact ⟨none, List.mem_toFinset.2 hK, by simp [rootForest]⟩
  have hpos : 0 < μ S := by
    rw [hμ, ← hU]
    exact Net.forestDistOf_singletons_pos _ hι _ (fun o => by simp) hEs K hKW
  -- the forests at the root of the context form a probability distribution on good forests
  have hgood : ∀ o ∈ K.leaves, IsGoodForest (rootForest w w' o) :=
    fun o _ => rootForest_good w w' o
  have hdisj : ∀ a ∈ K.leaves, ∀ b ∈ K.leaves, a ≠ b →
      Disjoint (lineages (rootForest w w' a)) (lineages (rootForest w w' b)) :=
    fun _ _ _ _ h => rootForest_disjoint w w' h
  have hsum : ∑ F, μ F = 1 := by
    rw [hμ]
    exact Phylogenetics.Net.forestDistOf_single_sum K hKnd _ hgood hdisj
  have hsupp : ∀ F, μ F ≠ 0 → IsGoodForest F := fun F hF =>
    (Phylogenetics.Net.forestDistOf_single_support K hKnd _ hgood hdisj (by rwa [hμ] at hF)).1
  -- the probability of the split `w w' | ∙∙` from each forest at the root
  set sp : Finset (Finset (Fin 4)) → ℝ := fun F =>
    ∑ G, if ({0, 1} : Finset (Fin 4)) ∈ unroot G then kingmanAbsorption F G else 0 with hsp
  have hexp : (∑ G, if ({0, 1} : Finset (Fin 4)) ∈ unroot G then
      (μ ᵥ* kingmanAbsorption) G else 0) = ∑ F, μ F * sp F := by
    simp only [vecMul, dotProduct, hsp, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun G _ => ?_
    split_ifs <;> simp
  have hsp1 : ∀ F, μ F * sp F ≤ μ F := fun F => by
    by_cases hF : μ F = 0
    · rw [hF, zero_mul]
    have hg := hsupp F hF
    refine mul_le_of_le_one_right (hμnn F) ?_
    rw [← kingmanAbsorption_sum hg.1]
    refine Finset.sum_le_sum fun G _ => ?_
    split_ifs
    · exact le_rfl
    · exact kingmanAbsorption_nonneg hg.1 G
  have hspS : sp S = 1 / 3 := splitProb_singletons
  have hbound : ∑ F, μ F * sp F ≤ 1 - 2 / 3 * μ S := by
    have h1 : μ S - μ S * sp S ≤ ∑ F, (μ F - μ F * sp F) :=
      Finset.single_le_sum (f := fun F => μ F - μ F * sp F) (fun F _ => by linarith [hsp1 F])
        (mem_univ S)
    rw [Finset.sum_sub_distrib, hsum, hspS] at h1
    linarith
  unfold rootPairSep
  rw [← hμdef, hexp]
  linarith

/-! ### The cycle -/

omit [DecidableEq X] in
/-- The nodes of a side with nonnegative parameters. -/
theorem Side.weak_nodes : ∀ {S : PSide X}, Side.Weak S →
    (∀ n ∈ S.nodes, 0 ≤ n.1 ∧ 0 ≤ n.2.1 ∧ Net.Weak n.2.2) ∧ 0 ≤ S.hybLen
  | .hyb _, h => ⟨by simp [Phylogenetics.Side.nodes], h⟩
  | .node _ _ _ _, h => by
    obtain ⟨h1, h2⟩ := Side.weak_nodes h.2.2.2
    refine ⟨fun n hn => ?_, h2⟩
    simp only [Phylogenetics.Side.nodes, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact ⟨h.1, h.2.1, h.2.2.1⟩
    · exact h1 n hn

omit [DecidableEq X] in
mutual
/-- The subnetworks of a network under the edge lengths of A1 satisfy them. -/
theorem Net.edgesA1_of_mem_subnets : ∀ {N M : PNet X}, M ∈ N.subnets → Net.EdgesA1 N →
    Net.EdgesA1 M
  | .leaf x, M, h, hN => by
    simp only [Phylogenetics.Net.subnets, List.mem_singleton] at h
    subst h
    exact hN
  | .tree ℓ₁ N₁ ℓ₂ N₂, M, h, hN => by
    simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact hN
    · exact Net.edgesA1_of_mem_subnets h hN.2.2.1
    · exact Net.edgesA1_of_mem_subnets h hN.2.2.2
  | .cycle γ S₁ S₂ ℓ N, M, h, hN => by
    simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
    rcases h with rfl | (h | h) | h
    · exact hN
    · exact Side.edgesA1_of_mem_subnets h hN.2.1
    · exact Side.edgesA1_of_mem_subnets h hN.2.2.1
    · exact Net.edgesA1_of_mem_subnets h hN.2.2.2

/-- The same for the subnetworks hanging from a side. -/
theorem Side.edgesA1_of_mem_subnets : ∀ {S : PSide X} {M : PNet X}, M ∈ S.subnets →
    Side.EdgesA1 S → Net.EdgesA1 M
  | .hyb ℓ, M, h, _ => by simp [Phylogenetics.Side.subnets] at h
  | .node ℓ b N S, M, h, hS => by
    simp only [Phylogenetics.Side.subnets, List.mem_append] at h
    rcases h with h | h
    · exact Net.edgesA1_of_mem_subnets h hS.2.2.1
    · exact Side.edgesA1_of_mem_subnets h hS.2.2.2
end

omit [DecidableEq X] in
/-- The nodes of a side under the edge lengths of A1: tree edges are positive, the hybrid edge
nonnegative. -/
theorem Side.edgesA1_nodes : ∀ {S : PSide X}, Side.EdgesA1 S →
    (∀ n ∈ S.nodes, 0 < n.1) ∧ 0 ≤ S.hybLen
  | .hyb _, h => ⟨by simp [Phylogenetics.Side.nodes], h⟩
  | .node _ _ _ _, h => by
    refine ⟨fun n hn => ?_, (Side.edgesA1_nodes h.2.2.2).2⟩
    simp only [Phylogenetics.Side.nodes, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact h.1
    · exact (Side.edgesA1_nodes h.2.2.2).1 n hn

section Cycle

variable {N : PNet X} (Ω : N.Cycle)

omit [DecidableEq X] in
/-- The subnetwork below the top node of a cycle has nonnegative parameters. -/
theorem weak_top (hW : Net.Weak N) : Net.Weak Ω.top := Net.weak_of_mem_subnets Ω.mem hW

omit [DecidableEq X] in
/-- The subnetworks attached to a cycle, and the edges joining them to it, have nonnegative
parameters. -/
theorem cyclePendants_weak (hW : Net.Weak N) {i : ℕ} {b : ℝ} {M : PNet X}
    (h : (cyclePendants Ω).getD i none = some (b, M)) : 0 ≤ b ∧ Net.Weak M := by
  have hmem : some (b, M) ∈ cyclePendants Ω := by
    rcases lt_or_ge i (cyclePendants Ω).length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi] at h
      exact h ▸ List.getElem_mem hi
    · rw [List.getD_eq_default _ _ hi] at h
      exact absurd h (by simp)
  obtain ⟨-, -, hℓ, hS₁, hS₂, hB⟩ := weak_top Ω hW
  unfold cyclePendants at hmem
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse,
    Option.some.injEq, Prod.mk.injEq] at hmem
  rcases hmem with ((⟨rfl, rfl⟩ | ⟨n, hn, rfl, rfl⟩) | hr) | ⟨n, hn, rfl, rfl⟩
  · exact ⟨hℓ, hB⟩
  · exact ⟨((Side.weak_nodes hS₁).1 n hn).2.1, ((Side.weak_nodes hS₁).1 n hn).2.2⟩
  · split_ifs at hr <;> simp at hr
  · exact ⟨((Side.weak_nodes hS₂).1 n hn).2.1, ((Side.weak_nodes hS₂).1 n hn).2.2⟩

/-- **The separations of a cycle are positive** under nonnegative parameters: for a subnetwork
attached to the cycle by `Snaq.pairSep_pos_of_weak`, for the component of the root by
`Snaq.rootPairSep_pos`. -/
theorem cyclePairSep_pos (hN : N.leaves.Nodup) (hW : Net.Weak N) {i : ℕ} (hi : i < Ω.size)
    {a b : X} (ha : a ∈ Ω.component i) (hb : b ∈ Ω.component i) (hab : a ≠ b) :
    0 < cyclePairSep Ω i a b := by
  have hc := component_eq_cyclePendants Ω hi
  unfold cyclePairSep
  cases hp : (cyclePendants Ω).getD i none with
  | none =>
    rw [hp] at hc
    simp only [Option.elim_none] at hc
    rw [hc] at ha hb
    exact rootPairSep_pos hN hW Ω.mem (mem_sdiff.1 ha).1 (mem_sdiff.1 hb).1 (mem_sdiff.1 ha).2
      (mem_sdiff.1 hb).2 hab
  | some bm =>
    obtain ⟨b', M⟩ := bm
    rw [hp] at hc
    simp only [Option.elim_some] at hc
    obtain ⟨hb0, hMW⟩ := cyclePendants_weak Ω hW hp
    exact pairSep_pos_of_weak M hMW hb0 (hc ▸ ha) (hc ▸ hb)

/-- The separation at the hybrid component is that of the network below the hybrid node. -/
theorem cyclePairSep_zero (a b : X) : cyclePairSep Ω 0 a b = pairSep Ω.below Ω.ℓ a b := by
  unfold cyclePairSep
  rw [cyclePendants_zero]

/-- The separation at the hybrid component is a probability. -/
theorem cyclePairSep_zero_mem (hN : N.leaves.Nodup) (hW : Net.Weak N) (a b : X) :
    0 ≤ cyclePairSep Ω 0 a b ∧ cyclePairSep Ω 0 a b ≤ 1 := by
  obtain ⟨-, -, hℓ, -, -, hB⟩ := weak_top Ω hW
  rw [cyclePairSep_zero]
  exact ⟨pairSep_nonneg _ hB hℓ a b,
    pairSep_le_one _ hB ((nc_below_sublist Ω).nodup hN) hℓ a b⟩

omit [DecidableEq X] in
/-- **The edges of a cycle have nonnegative lengths.** -/
theorem edgeLen_nonneg (hW : Net.Weak N) (m : ℕ) : 0 ≤ Ω.edgeLen m := by
  obtain ⟨-, -, -, hS₁, hS₂, -⟩ := weak_top Ω hW
  have hE : ∀ y ∈ ncE Ω, 0 ≤ y := by
    intro y hy
    simp only [ncE, List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hy
    rcases hy with ((rfl | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩) | rfl
    · exact (Side.weak_nodes hS₁).2
    · exact ((Side.weak_nodes hS₁).1 n hn).1
    · exact ((Side.weak_nodes hS₂).1 n hn).1
    · exact (Side.weak_nodes hS₂).2
  have hEd : ∀ m, 0 ≤ (ncE Ω).getD m 0 := fun m => by
    rcases lt_or_ge m (ncE Ω).length with hm | hm
    · rw [List.getD_eq_getElem _ _ hm]
      exact hE _ (List.getElem_mem hm)
    · rw [List.getD_eq_default _ _ hm]
  by_cases h : Ω.top = N
  · rcases lt_trichotomy m Ω.side₁.nodes.length with hm | rfl | hm
    · rw [nc_edgeLen_of_lt Ω hm]
      exact hEd m
    · rw [nc_edgeLen_of_eq_p Ω h]
      exact add_nonneg (hEd _) (hEd _)
    · rw [nc_edgeLen_of_eq_of_gt Ω h hm]
      exact hEd _
  · rw [nc_edgeLen_of_ne Ω h]
    exact hEd m

/-- **The tree edges of a cycle have positive lengths under A1**: the edges between the positions
`m` and `m + 1` for `1 ≤ m ≤ d - 2`. -/
theorem edgeLen_pos_of_A1 (hA : Net.EdgesA1 N) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ Ω.size - 2) :
    0 < Ω.edgeLen m := by
  obtain ⟨-, hS₁, hS₂, -⟩ := Net.edgesA1_of_mem_subnets Ω.mem hA
  have hE : ∀ y ∈ ncE Ω, 0 ≤ y := by
    intro y hy
    simp only [ncE, List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hy
    rcases hy with ((rfl | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩) | rfl
    · exact (Side.edgesA1_nodes hS₁).2
    · exact ((Side.edgesA1_nodes hS₁).1 n hn).le
    · exact ((Side.edgesA1_nodes hS₂).1 n hn).le
    · exact (Side.edgesA1_nodes hS₂).2
  have hnn : ∀ m, 0 ≤ (ncE Ω).getD m 0 := fun m => by
    rcases lt_or_ge m (ncE Ω).length with hm | hm
    · rw [List.getD_eq_getElem _ _ hm]
      exact hE _ (List.getElem_mem hm)
    · rw [List.getD_eq_default _ _ hm]
  have hpos : ∀ m, 1 ≤ m → m ≤ Ω.side₁.nodes.length + Ω.side₂.nodes.length →
      0 < (ncE Ω).getD m 0 := by
    intro m hm1 hm2
    by_cases hp : m ≤ Ω.side₁.nodes.length
    · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      rw [ncE_side₁ Ω (by omega)]
      exact (Side.edgesA1_nodes hS₁).1 _ (List.mem_reverse.1 (List.getElem_mem _))
    · obtain ⟨j, rfl⟩ : ∃ j, m = Ω.side₁.nodes.length + 1 + j :=
        ⟨m - Ω.side₁.nodes.length - 1, by omega⟩
      rw [ncE_side₂ Ω (by omega)]
      exact (Side.edgesA1_nodes hS₂).1 _ (List.getElem_mem _)
  by_cases h : Ω.top = N
  · have hs := Net.Cycle.size_of_top_eq Ω h
    rcases lt_trichotomy m Ω.side₁.nodes.length with hm' | rfl | hm'
    · rw [nc_edgeLen_of_lt Ω hm']
      exact hpos m hm1 (by omega)
    · rw [nc_edgeLen_of_eq_p Ω h]
      exact add_pos_of_pos_of_nonneg (hpos _ hm1 (by omega)) (hnn _)
    · rw [nc_edgeLen_of_eq_of_gt Ω h hm']
      exact hpos _ (by omega) (by omega)
  · have hs := Net.Cycle.size_of_top_ne Ω h
    rw [nc_edgeLen_of_ne Ω h]
    exact hpos m hm1 (by omega)

omit [DecidableEq X] in
/-- The inheritance probability of a cycle under A1 lies in `(0, 1)`. -/
theorem gamma_mem_of_A1 (hA : A1 N) : 0 < Ω.γ ∧ Ω.γ < 1 :=
  hA.2.2.2 Ω.γ Ω.side₁ Ω.side₂ Ω.ℓ Ω.below Ω.mem

/-! ### The components -/

/-- Cycles with the same components have the same size. -/
theorem size_eq_of_components {N₂ : PNet X} {Ω₂ : N₂.Cycle}
    (hc : Ω₂.components = Ω.components) : Ω₂.size = Ω.size := by
  unfold Phylogenetics.Net.Cycle.size
  rw [hc]

/-- Cycles with the same components have the same component at each position. -/
theorem component_eq_of_components {N₂ : PNet X} {Ω₂ : N₂.Cycle}
    (hc : Ω₂.components = Ω.components) (i : ℕ) : Ω₂.component i = Ω.component i := by
  unfold Phylogenetics.Net.Cycle.component
  rw [hc]

/-- The taxa of the components are taxa of the network. -/
theorem component_subset_taxa (i : ℕ) : Ω.component i ⊆ N.taxa := nc_component_subset Ω i

/-- A subnetwork other than the network itself misses a taxon, if the root is not on two parallel
hybrid edges. -/
theorem taxa_sdiff_nonempty {N C : PNet X} (hN : N.leaves.Nodup) (hR : NoRootTwoCycle N)
    (hC : C ∈ N.subnets) (hne : C ≠ N) : (N.taxa \ C.taxa).Nonempty := by
  -- a leaf `y` of `N` outside the leaves of `C`
  suffices h : ∃ y ∈ N.leaves, y ∉ C.leaves by
    obtain ⟨y, hy, hyC⟩ := h
    exact ⟨y, mem_sdiff.2 ⟨List.mem_toFinset.2 hy, fun h => hyC (List.mem_toFinset.1 h)⟩⟩
  have hhead : ∀ M : PNet X, ∃ y, y ∈ M.leaves := fun M => by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (Phylogenetics.Net.leaves_ne_nil M)
    exact ⟨y, hy⟩
  cases N with
  | leaf x =>
    simp only [Phylogenetics.Net.subnets, List.mem_singleton] at hC
    exact absurd hC hne
  | tree ℓ₁ N₁ ℓ₂ N₂ =>
    simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at hC
    simp only [Phylogenetics.Net.leaves, List.nodup_append] at hN
    rcases hC with h | h | h
    · exact absurd h hne
    · obtain ⟨y, hy⟩ := hhead N₂
      exact ⟨y, by simp [Phylogenetics.Net.leaves, hy], fun hyC =>
        hN.2.2 _ ((Phylogenetics.Net.leaves_sublist_of_mem_subnets h).subset hyC) _ hy rfl⟩
    · obtain ⟨y, hy⟩ := hhead N₁
      exact ⟨y, by simp [Phylogenetics.Net.leaves, hy], fun hyC =>
        hN.2.2 _ hy _ ((Phylogenetics.Net.leaves_sublist_of_mem_subnets h).subset hyC) rfl⟩
  | cycle γ S₁ S₂ ℓ B =>
    simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at hC
    simp only [Phylogenetics.Net.leaves, List.nodup_append, List.mem_append] at hN
    rcases hC with h | (h | h) | h
    · exact absurd h hne
    · obtain ⟨y, hy⟩ := hhead B
      exact ⟨y, by simp [Phylogenetics.Net.leaves, hy], fun hyC =>
        hN.2.2 _ (Or.inl ((Phylogenetics.Side.leaves_sublist_of_mem_subnets h).subset hyC)) _ hy
          rfl⟩
    · obtain ⟨y, hy⟩ := hhead B
      exact ⟨y, by simp [Phylogenetics.Net.leaves, hy], fun hyC =>
        hN.2.2 _ (Or.inr ((Phylogenetics.Side.leaves_sublist_of_mem_subnets h).subset hyC)) _ hy
          rfl⟩
    · -- one side has a node, whose leaves are outside `B`
      have hside : ∃ y, y ∈ S₁.leaves ∨ y ∈ S₂.leaves := by
        cases S₁ with
        | node ℓ' b M S =>
          obtain ⟨y, hy⟩ := hhead M
          exact ⟨y, Or.inl (by simp [Phylogenetics.Side.leaves, hy])⟩
        | hyb a =>
          cases S₂ with
          | node ℓ' b M S =>
            obtain ⟨y, hy⟩ := hhead M
            exact ⟨y, Or.inr (by simp [Phylogenetics.Side.leaves, hy])⟩
          | hyb b => exact absurd rfl (hR γ a b ℓ B)
      obtain ⟨y, hy⟩ := hside
      exact ⟨y, by simp [Phylogenetics.Net.leaves]; tauto, fun hyC =>
        hN.2.2 _ hy _ ((Phylogenetics.Net.leaves_sublist_of_mem_subnets h).subset hyC) rfl⟩

/-- **Every component of a cycle has a taxon** (with distinct leaf labels and the root not on two
parallel hybrid edges). -/
theorem component_nonempty (hN : N.leaves.Nodup) (hR : NoRootTwoCycle N) {i : ℕ}
    (hi : i < Ω.size) : (Ω.component i).Nonempty := by
  rw [component_eq_cyclePendants Ω hi]
  cases hp : (cyclePendants Ω).getD i none with
  | none =>
    simp only [Option.elim_none]
    refine taxa_sdiff_nonempty hN hR Ω.mem fun htop => ?_
    have hi' : i < (cyclePendants Ω).length := by rw [cyclePendants_length]; exact hi
    have hmem : none ∈ cyclePendants Ω := by
      rw [List.getD_eq_getElem _ _ hi'] at hp
      exact hp ▸ List.getElem_mem hi'
    unfold cyclePendants at hmem
    simp [htop] at hmem
  | some bm =>
    simp only [Option.elim_some]
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (Phylogenetics.Net.leaves_ne_nil bm.2)
    exact ⟨y, List.mem_toFinset.2 hy⟩

end Cycle

/-! ### Quartet CFs at given positions -/

/-- Four taxa in the components of a cycle, distinct if they share a component, are distinct. -/
theorem injective_of_components {N : PNet X} (hN : N.leaves.Nodup) (Ω : N.Cycle) (x : Fin 4 → X)
    (pos : Fin 4 → ℕ) (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (h : ∀ l l', l ≠ l' → pos l = pos l' → x l ≠ x l') : Function.Injective x := by
  intro l l' hx
  by_contra hne
  by_cases hp : pos l = pos l'
  · exact h l l' hne hp hx
  · exact disjoint_left.1 (Phylogenetics.Net.Cycle.component_disjoint Ω hN hp) (hmem l)
      (hx ▸ hmem l')

/-- At most two lineages per position, if no three share one. -/
theorem card_filter_le_two {pos : Fin 4 → ℕ}
    (h : ∀ l₁ l₂ l₃ : Fin 4, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → pos l₁ = pos l₂ → pos l₂ ≠ pos l₃)
    (i : ℕ) : #(univ.filter fun l => pos l = i) ≤ 2 := by
  by_contra hc
  obtain ⟨l₁, h₁, l₂, h₂, l₃, h₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.1 (show 2 < #(univ.filter fun l => pos l = i) by omega)
  simp only [mem_filter, mem_univ, true_and] at h₁ h₂ h₃
  exact h l₁ l₂ l₃ h12 h13 h23 (h₁.trans h₂.symm) (h₂.trans h₃.symm)

variable {N : PNet X}

/-- **Four taxa in four components**: their CF is `pairCycleCF` at their positions. -/
theorem quartetCF_eq_pcf_single (hN : N.leaves.Nodup) (Ω : N.Cycle) (ρ : ℕ → ℝ) {a b c e : X}
    {p₀ p₁ p₂ p₃ : ℕ} (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃) (h12 : p₁ ≠ p₂)
    (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) (hp₀ : p₀ < Ω.size) (hp₁ : p₁ < Ω.size)
    (hp₂ : p₂ < Ω.size) (hp₃ : p₃ < Ω.size) (ha : a ∈ Ω.component p₀)
    (hb : b ∈ Ω.component p₁) (hc : c ∈ Ω.component p₂) (he : e ∈ Ω.component p₃) :
    N.quartetCF a b c e = pairCycleCF Ω.size Ω.γ Ω.edgeLen ρ ![p₀, p₁, p₂, p₃] := by
  have hmem : ∀ l, (![a, b, c, e] : Fin 4 → X) l ∈ Ω.component ((![p₀, p₁, p₂, p₃] : Fin 4 → ℕ) l) :=
    fun l => by fin_cases l <;> assumption
  have hpne : ∀ l l' : Fin 4, l ≠ l' →
      (![p₀, p₁, p₂, p₃] : Fin 4 → ℕ) l ≠ (![p₀, p₁, p₂, p₃] : Fin 4 → ℕ) l' := fun l l' h => by
    fin_cases l <;> fin_cases l' <;> simp_all [eq_comm]
  exact quartetCF_eq_pairCycleCF N hN Ω ![a, b, c, e]
    (injective_of_components hN Ω _ _ hmem fun l l' h hp => absurd hp (hpne l l' h)) _
    (fun l => by fin_cases l <;> assumption) hmem
    (card_filter_le_two fun l₁ l₂ l₃ h12 _ _ hp => absurd hp (hpne _ _ h12)) ρ
    fun l l' hll hp => absurd hp (hpne l l' hll.ne)

/-- **A pair of taxa of one component and two taxa of two others**: their CF is `pairCycleCF`,
with the separation of the pair at its position. -/
theorem quartetCF_eq_pcf_pair (hN : N.leaves.Nodup) (Ω : N.Cycle) {a a' c e : X} {r j k : ℕ}
    (hrj : r ≠ j) (hrk : r ≠ k) (hjk : j ≠ k) (hr : r < Ω.size) (hj : j < Ω.size)
    (hk : k < Ω.size) (ha : a ∈ Ω.component r) (ha' : a' ∈ Ω.component r) (haa : a ≠ a')
    (hc : c ∈ Ω.component j) (he : e ∈ Ω.component k) :
    N.quartetCF a a' c e =
      pairCycleCF Ω.size Ω.γ Ω.edgeLen (fun _ => cyclePairSep Ω r a a') ![r, r, j, k] := by
  have hmem : ∀ l, (![a, a', c, e] : Fin 4 → X) l ∈ Ω.component ((![r, r, j, k] : Fin 4 → ℕ) l) :=
    fun l => by fin_cases l <;> assumption
  exact quartetCF_eq_pairCycleCF N hN Ω ![a, a', c, e]
    (injective_of_components hN Ω _ _ hmem fun l l' h hp => by
      fin_cases l <;> fin_cases l' <;> simp_all [eq_comm]) _
    (fun l => by fin_cases l <;> assumption) hmem
    (card_filter_le_two fun l₁ l₂ l₃ h12 h13 h23 hp => by
      fin_cases l₁ <;> fin_cases l₂ <;> fin_cases l₃ <;> simp_all [eq_comm]) _
    fun l l' hll hp => by
      fin_cases l <;> fin_cases l' <;> simp_all [eq_comm]

/-- **Two pairs of taxa of two components**: their CF is `pairCycleCF`, with the separations of
the pairs at their positions. -/
theorem quartetCF_eq_pcf_two (hN : N.leaves.Nodup) (Ω : N.Cycle) {a a' c c' : X} {r s : ℕ}
    (hrs : r ≠ s) (hr : r < Ω.size) (hs : s < Ω.size) (ha : a ∈ Ω.component r)
    (ha' : a' ∈ Ω.component r) (haa : a ≠ a') (hc : c ∈ Ω.component s)
    (hc' : c' ∈ Ω.component s) (hcc : c ≠ c') :
    N.quartetCF a a' c c' = pairCycleCF Ω.size Ω.γ Ω.edgeLen
      (fun i => if i = r then cyclePairSep Ω r a a' else cyclePairSep Ω s c c') ![r, r, s, s] := by
  have hmem : ∀ l, (![a, a', c, c'] : Fin 4 → X) l ∈ Ω.component ((![r, r, s, s] : Fin 4 → ℕ) l) :=
    fun l => by fin_cases l <;> assumption
  exact quartetCF_eq_pairCycleCF N hN Ω ![a, a', c, c']
    (injective_of_components hN Ω _ _ hmem fun l l' h hp => by
      fin_cases l <;> fin_cases l' <;> simp_all [eq_comm]) _
    (fun l => by fin_cases l <;> assumption) hmem
    (card_filter_le_two fun l₁ l₂ l₃ h12 h13 h23 hp => by
      fin_cases l₁ <;> fin_cases l₂ <;> fin_cases l₃ <;> simp_all [eq_comm]) _
    fun l l' hll hp => by
      fin_cases l <;> fin_cases l' <;> simp_all [eq_comm]

omit [DecidableEq X] in
/-- Four distinct taxa form a list without duplicates. -/
theorem nodup_of_injective {a b c e : X} (h : Function.Injective ![a, b, c, e]) :
    [a, b, c, e].Nodup := by
  have hne : ∀ i j : Fin 4, i ≠ j → (![a, b, c, e] : Fin 4 → X) i ≠ ![a, b, c, e] j :=
    fun i j hij hx => hij (h hx)
  have h01 := hne 0 1 (by decide)
  have h02 := hne 0 2 (by decide)
  have h03 := hne 0 3 (by decide)
  have h12 := hne 1 2 (by decide)
  have h13 := hne 1 3 (by decide)
  have h23 := hne 2 3 (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h01 h02 h03 h12 h13 h23
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or]
  exact ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, by simp⟩

variable {N₂ : PNet X}

/-- **Two networks with the same CFs and cycles of the same components, four taxa in four
components**: their `pairCycleCF` agree. -/
theorem sameCF_single (hs : SameCFs N N₂) (hN : N.leaves.Nodup) (hN₂ : N₂.leaves.Nodup)
    (Ω : N.Cycle) (Ω₂ : N₂.Cycle) (hc : Ω₂.components = Ω.components) (ρ ρ₂ : ℕ → ℝ)
    {a b c e : X} {p₀ p₁ p₂ p₃ : ℕ} (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) (hp₀ : p₀ < Ω.size) (hp₁ : p₁ < Ω.size)
    (hp₂ : p₂ < Ω.size) (hp₃ : p₃ < Ω.size) (ha : a ∈ Ω.component p₀)
    (hb : b ∈ Ω.component p₁) (hc' : c ∈ Ω.component p₂) (he : e ∈ Ω.component p₃) :
    pairCycleCF Ω.size Ω.γ Ω.edgeLen ρ ![p₀, p₁, p₂, p₃] =
      pairCycleCF Ω.size Ω₂.γ Ω₂.edgeLen ρ₂ ![p₀, p₁, p₂, p₃] := by
  have hmem : ∀ l, (![a, b, c, e] : Fin 4 → X) l ∈ Ω.component ((![p₀, p₁, p₂, p₃] : Fin 4 → ℕ) l) :=
    fun l => by fin_cases l <;> assumption
  have hx := injective_of_components hN Ω _ _ hmem fun l l' h hp => by
    fin_cases l <;> fin_cases l' <;> simp_all [eq_comm]
  have hS := size_eq_of_components Ω hc
  have hC := component_eq_of_components Ω hc
  have hq := hs.2 a (component_subset_taxa Ω _ ha) b (component_subset_taxa Ω _ hb) c
    (component_subset_taxa Ω _ hc') e (component_subset_taxa Ω _ he) (nodup_of_injective hx)
  rw [quartetCF_eq_pcf_single hN Ω ρ h01 h02 h03 h12 h13 h23 hp₀ hp₁ hp₂ hp₃ ha hb hc' he,
    quartetCF_eq_pcf_single hN₂ Ω₂ ρ₂ h01 h02 h03 h12 h13 h23 (hS ▸ hp₀) (hS ▸ hp₁) (hS ▸ hp₂)
      (hS ▸ hp₃) (hC _ ▸ ha) (hC _ ▸ hb) (hC _ ▸ hc') (hC _ ▸ he), hS] at hq
  exact hq

/-- **The same with a pair of taxa of one component.** -/
theorem sameCF_pair (hs : SameCFs N N₂) (hN : N.leaves.Nodup) (hN₂ : N₂.leaves.Nodup)
    (Ω : N.Cycle) (Ω₂ : N₂.Cycle) (hc : Ω₂.components = Ω.components) {a a' c e : X}
    {r j k : ℕ} (hrj : r ≠ j) (hrk : r ≠ k) (hjk : j ≠ k) (hr : r < Ω.size) (hj : j < Ω.size)
    (hk : k < Ω.size) (ha : a ∈ Ω.component r) (ha' : a' ∈ Ω.component r) (haa : a ≠ a')
    (hc' : c ∈ Ω.component j) (he : e ∈ Ω.component k) :
    pairCycleCF Ω.size Ω.γ Ω.edgeLen (fun _ => cyclePairSep Ω r a a') ![r, r, j, k] =
      pairCycleCF Ω.size Ω₂.γ Ω₂.edgeLen (fun _ => cyclePairSep Ω₂ r a a') ![r, r, j, k] := by
  have hmem : ∀ l, (![a, a', c, e] : Fin 4 → X) l ∈ Ω.component ((![r, r, j, k] : Fin 4 → ℕ) l) :=
    fun l => by fin_cases l <;> assumption
  have hx := injective_of_components hN Ω _ _ hmem fun l l' h hp => by
    fin_cases l <;> fin_cases l' <;> simp_all [eq_comm]
  have hS := size_eq_of_components Ω hc
  have hC := component_eq_of_components Ω hc
  have hq := hs.2 a (component_subset_taxa Ω _ ha) a' (component_subset_taxa Ω _ ha') c
    (component_subset_taxa Ω _ hc') e (component_subset_taxa Ω _ he) (nodup_of_injective hx)
  rw [quartetCF_eq_pcf_pair hN Ω hrj hrk hjk hr hj hk ha ha' haa hc' he,
    quartetCF_eq_pcf_pair hN₂ Ω₂ hrj hrk hjk (hS ▸ hr) (hS ▸ hj) (hS ▸ hk) (hC _ ▸ ha)
      (hC _ ▸ ha') haa (hC _ ▸ hc') (hC _ ▸ he), hS] at hq
  exact hq

/-- **The same with two pairs.** -/
theorem sameCF_two (hs : SameCFs N N₂) (hN : N.leaves.Nodup) (hN₂ : N₂.leaves.Nodup)
    (Ω : N.Cycle) (Ω₂ : N₂.Cycle) (hc : Ω₂.components = Ω.components) {a a' c c' : X}
    {r s : ℕ} (hrs : r ≠ s) (hr : r < Ω.size) (hs' : s < Ω.size) (ha : a ∈ Ω.component r)
    (ha' : a' ∈ Ω.component r) (haa : a ≠ a') (hc' : c ∈ Ω.component s)
    (hc'' : c' ∈ Ω.component s) (hcc : c ≠ c') :
    pairCycleCF Ω.size Ω.γ Ω.edgeLen
        (fun i => if i = r then cyclePairSep Ω r a a' else cyclePairSep Ω s c c') ![r, r, s, s] =
      pairCycleCF Ω.size Ω₂.γ Ω₂.edgeLen
        (fun i => if i = r then cyclePairSep Ω₂ r a a' else cyclePairSep Ω₂ s c c')
        ![r, r, s, s] := by
  have hmem : ∀ l, (![a, a', c, c'] : Fin 4 → X) l ∈ Ω.component ((![r, r, s, s] : Fin 4 → ℕ) l) :=
    fun l => by fin_cases l <;> assumption
  have hx := injective_of_components hN Ω _ _ hmem fun l l' h hp => by
    fin_cases l <;> fin_cases l' <;> simp_all [eq_comm]
  have hS := size_eq_of_components Ω hc
  have hC := component_eq_of_components Ω hc
  have hq := hs.2 a (component_subset_taxa Ω _ ha) a' (component_subset_taxa Ω _ ha') c
    (component_subset_taxa Ω _ hc') c' (component_subset_taxa Ω _ hc'') (nodup_of_injective hx)
  rw [quartetCF_eq_pcf_two hN Ω hrs hr hs' ha ha' haa hc' hc'' hcc,
    quartetCF_eq_pcf_two hN₂ Ω₂ hrs (hS ▸ hr) (hS ▸ hs') (hC _ ▸ ha) (hC _ ▸ ha') haa
      (hC _ ▸ hc') (hC _ ▸ hc'') hcc, hS] at hq
  exact hq

end Snaq
