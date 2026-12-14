module

public import Snaq.Model
public import Snaq.Components.Defs
public import Mathlib.Data.List.GetD

/-! # The cycles of the Challenge's networks are those of `Phylogenetics`

The Challenge restates on `Snaq.Net` the leaves, subnetworks and cycles of a network, the
components and edges of a cycle and the separations of pairs of taxa, which `Phylogenetics` and
`Snaq.Components.Defs` define on `Phylogenetics.Net`. This module proves that `Snaq.Net.toPhylo`
carries each to its counterpart:

* `Snaq.Net.leaves_toPhylo`, `Snaq.Net.subnets_toPhylo`, `Snaq.Side.nodes_toPhylo`,
  `Snaq.Net.taxa_toPhylo`;
* `Snaq.Net.Cycle.toPhylo`, a bijection from the cycles of `N` to those of `N.toPhylo` with inverse
  `Snaq.Net.Cycle.ofPhylo`, which keeps the components, the size, the edges and the inheritance
  probability (`Snaq.Net.Cycle.components_toPhylo`, `Snaq.Net.Cycle.edges_toPhylo`);
* `Snaq.Net.pairSep_toPhylo`, `Snaq.Net.rootPairSep_toPhylo` and `Snaq.Net.Cycle.pairSep_toPhylo`:
  the separations are `Snaq.pairSep`, `Snaq.rootPairSep` and `Snaq.cyclePairSep`. -/

@[expose] public noncomputable section

namespace Snaq

open Finset Matrix

universe u

local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side

variable {X : Type u}

/-! ### Leaves, subnetworks and the nodes of a side -/

mutual
theorem Net.leaves_toPhylo : ∀ N : Net X, N.toPhylo.leaves = N.leaves
  | .leaf _ => rfl
  | .tree _ N₁ _ N₂ => by
      simp only [Net.toPhylo, Phylogenetics.Net.leaves, Net.leaves, Net.leaves_toPhylo N₁,
        Net.leaves_toPhylo N₂]
  | .cycle _ S₁ S₂ _ N => by
      simp only [Net.toPhylo, Phylogenetics.Net.leaves, Net.leaves, Side.leaves_toPhylo S₁,
        Side.leaves_toPhylo S₂, Net.leaves_toPhylo N]

theorem Side.leaves_toPhylo : ∀ S : Side X, S.toPhylo.leaves = S.leaves
  | .hyb _ => rfl
  | .node _ _ N S => by
      simp only [Side.toPhylo, Phylogenetics.Side.leaves, Side.leaves, Net.leaves_toPhylo N,
        Side.leaves_toPhylo S]
end

mutual
theorem Net.subnets_toPhylo : ∀ N : Net X, N.toPhylo.subnets = N.subnets.map Net.toPhylo
  | .leaf _ => rfl
  | .tree _ N₁ _ N₂ => by
      simp only [Net.toPhylo, Phylogenetics.Net.subnets, Net.subnets, List.map_cons,
        List.map_append, Net.subnets_toPhylo N₁, Net.subnets_toPhylo N₂]
  | .cycle _ S₁ S₂ _ N => by
      simp only [Net.toPhylo, Phylogenetics.Net.subnets, Net.subnets, List.map_cons,
        List.map_append, Side.subnets_toPhylo S₁, Side.subnets_toPhylo S₂, Net.subnets_toPhylo N]

theorem Side.subnets_toPhylo : ∀ S : Side X, S.toPhylo.subnets = S.subnets.map Net.toPhylo
  | .hyb _ => rfl
  | .node _ _ N S => by
      simp only [Side.toPhylo, Phylogenetics.Side.subnets, Side.subnets, List.map_append,
        Net.subnets_toPhylo N, Side.subnets_toPhylo S]
end

theorem Net.mem_subnets_toPhylo (M N : Net X) : M.toPhylo ∈ N.toPhylo.subnets ↔ M ∈ N.subnets := by
  rw [Net.subnets_toPhylo, List.mem_map]
  exact ⟨fun ⟨M', h, e⟩ => Net.toPhylo_injective e ▸ h, fun h => ⟨M, h, rfl⟩⟩

theorem Side.nodes_toPhylo :
    ∀ S : Side X, S.toPhylo.nodes = S.nodes.map fun n => (n.1, n.2.1, n.2.2.toPhylo)
  | .hyb _ => rfl
  | .node _ _ _ S => by
      simp only [Side.toPhylo, Phylogenetics.Side.nodes, Side.nodes, List.map_cons,
        Side.nodes_toPhylo S]

theorem Side.hybLen_toPhylo : ∀ S : Side X, S.toPhylo.hybLen = S.hybLen
  | .hyb _ => rfl
  | .node _ _ _ S => by simp only [Side.toPhylo, Phylogenetics.Side.hybLen, Side.hybLen,
      Side.hybLen_toPhylo S]

/-! ### Cycles -/

/-- A cycle of a network of the Challenge as a cycle of its network of `Phylogenetics`. -/
def Net.Cycle.toPhylo {N : Net X} (Ω : N.Cycle) : N.toPhylo.Cycle where
  γ := Ω.γ
  side₁ := Ω.side₁.toPhylo
  side₂ := Ω.side₂.toPhylo
  ℓ := Ω.ℓ
  below := Ω.below.toPhylo
  mem := (Net.mem_subnets_toPhylo _ N).2 Ω.mem

/-- A cycle of the network of `Phylogenetics` of `N` as a cycle of `N`: the inverse of
`Snaq.Net.Cycle.toPhylo`. -/
def Net.Cycle.ofPhylo {N : Net X} (Ω : N.toPhylo.Cycle) : N.Cycle where
  γ := Ω.γ
  side₁ := Side.ofPhylo Ω.side₁
  side₂ := Side.ofPhylo Ω.side₂
  ℓ := Ω.ℓ
  below := Net.ofPhylo Ω.below
  mem := (Net.mem_subnets_toPhylo _ N).1 (by
    simpa only [Net.toPhylo, Side.toPhylo_ofPhylo, Net.toPhylo_ofPhylo] using Ω.mem)

namespace Net.Cycle

variable {N : Net X}

theorem toPhylo_ofPhylo (Ω : N.toPhylo.Cycle) : (Net.Cycle.ofPhylo Ω).toPhylo = Ω := by
  cases Ω
  simp only [Net.Cycle.ofPhylo, Net.Cycle.toPhylo, Side.toPhylo_ofPhylo, Net.toPhylo_ofPhylo]

theorem ofPhylo_toPhylo (Ω : N.Cycle) : Net.Cycle.ofPhylo Ω.toPhylo = Ω := by
  cases Ω
  simp only [Net.Cycle.ofPhylo, Net.Cycle.toPhylo, Side.ofPhylo_toPhylo, Net.ofPhylo_toPhylo]

/-- **The cycles of `N` are those of its network of `Phylogenetics`.** -/
def equivPhylo : N.Cycle ≃ N.toPhylo.Cycle where
  toFun := Net.Cycle.toPhylo
  invFun := Net.Cycle.ofPhylo
  left_inv := ofPhylo_toPhylo
  right_inv := toPhylo_ofPhylo

theorem toPhylo_surjective : Function.Surjective (Net.Cycle.toPhylo (N := N)) :=
  equivPhylo.surjective

variable (Ω : N.Cycle)

@[simp] theorem γ_toPhylo : Ω.toPhylo.γ = Ω.γ := rfl

@[simp] theorem top_toPhylo : Ω.toPhylo.top = Ω.top.toPhylo := rfl

theorem top_toPhylo_eq_iff : Ω.toPhylo.top = N.toPhylo ↔ Ω.top = N :=
  Net.toPhylo_injective.eq_iff (a := Ω.top) (b := N)

end Net.Cycle

/-! ### Contexts -/

open Classical in
mutual
theorem Net.context_toPhylo (C : Net X) :
    ∀ N : Net X, (Net.context C N).toPhylo = Net.punch C.toPhylo N.toPhylo
  | .leaf x => by
      have hP : Phylogenetics.Net.leaf x = C.toPhylo ↔ Net.leaf x = C :=
        Net.toPhylo_injective.eq_iff (a := Net.leaf x) (b := C)
      simp only [Net.context, Net.punch, Net.toPhylo, hP]
      split_ifs <;> rfl
  | .tree ℓ₁ N₁ ℓ₂ N₂ => by
      have hP : Phylogenetics.Net.tree ℓ₁ N₁.toPhylo ℓ₂ N₂.toPhylo = C.toPhylo ↔
          Net.tree ℓ₁ N₁ ℓ₂ N₂ = C :=
        Net.toPhylo_injective.eq_iff (a := Net.tree ℓ₁ N₁ ℓ₂ N₂) (b := C)
      simp only [Net.context, Net.punch, Net.toPhylo, hP]
      split_ifs
      · rfl
      · simp only [Net.toPhylo, Net.context_toPhylo C N₁, Net.context_toPhylo C N₂]
  | .cycle γ S₁ S₂ ℓ N => by
      have hP : Phylogenetics.Net.cycle γ S₁.toPhylo S₂.toPhylo ℓ N.toPhylo = C.toPhylo ↔
          Net.cycle γ S₁ S₂ ℓ N = C :=
        Net.toPhylo_injective.eq_iff (a := Net.cycle γ S₁ S₂ ℓ N) (b := C)
      simp only [Net.context, Net.punch, Net.toPhylo, hP]
      split_ifs
      · rfl
      · simp only [Net.toPhylo, Side.context_toPhylo C S₁, Side.context_toPhylo C S₂,
          Net.context_toPhylo C N]

theorem Side.context_toPhylo (C : Net X) :
    ∀ S : Side X, (Side.context C S).toPhylo = Side.punch C.toPhylo S.toPhylo
  | .hyb _ => rfl
  | .node ℓ b N S => by
      simp only [Side.context, Side.toPhylo, Side.punch, Net.context_toPhylo C N,
        Side.context_toPhylo C S]
end

variable [DecidableEq X]

theorem Net.taxa_toPhylo (N : Net X) : N.toPhylo.taxa = N.taxa := by
  simp only [Phylogenetics.Net.taxa, Net.taxa, Net.leaves_toPhylo]

namespace Net.Cycle

variable {N : Net X} (Ω : N.Cycle)

theorem components_toPhylo : Ω.toPhylo.components = Ω.components := by
  unfold Phylogenetics.Net.Cycle.components Net.Cycle.components
  by_cases h : Ω.top = N
  · rw [ite_eq_left ((top_toPhylo_eq_iff Ω).2 h), ite_eq_left h]
    simp [Net.Cycle.toPhylo, Side.nodes_toPhylo, Net.taxa_toPhylo, Function.comp_def]
  · rw [ite_eq_right (mt (top_toPhylo_eq_iff Ω).1 h), ite_eq_right h]
    simp only [top_toPhylo, Net.taxa_toPhylo]
    simp [Net.Cycle.toPhylo, Side.nodes_toPhylo, Net.taxa_toPhylo, Function.comp_def]

theorem size_toPhylo : Ω.toPhylo.size = Ω.size := by
  simp only [Phylogenetics.Net.Cycle.size, Net.Cycle.size, components_toPhylo]

theorem component_toPhylo (i : ℕ) : Ω.toPhylo.component i = Ω.component i := by
  simp only [Phylogenetics.Net.Cycle.component, Net.Cycle.component, components_toPhylo]

omit [DecidableEq X] in
theorem edges_toPhylo : Ω.toPhylo.edges = Ω.edges := by
  unfold Phylogenetics.Net.Cycle.edges Net.Cycle.edges
  by_cases h : Ω.top = N
  · rw [ite_eq_left ((top_toPhylo_eq_iff Ω).2 h), ite_eq_left h]
    simp [Net.Cycle.toPhylo, Side.nodes_toPhylo, Side.hybLen_toPhylo, Function.comp_def]
  · rw [ite_eq_right (mt (top_toPhylo_eq_iff Ω).1 h), ite_eq_right h]
    simp [Net.Cycle.toPhylo, Side.nodes_toPhylo, Side.hybLen_toPhylo, Function.comp_def]

omit [DecidableEq X] in
theorem edgeLen_toPhylo (m : ℕ) : Ω.toPhylo.edgeLen m = Ω.edgeLen m := by
  simp only [Phylogenetics.Net.Cycle.edgeLen, Net.Cycle.edgeLen, edges_toPhylo]

end Net.Cycle

/-! ### Separations -/

theorem Net.pairSep_toPhylo (M : Net X) (ℓ : ℝ) (a b : X) :
    Snaq.pairSep M.toPhylo ℓ a b = M.pairSep ℓ a b := by
  simp only [Snaq.pairSep, Net.pairSep, Net.forestDist_toPhylo, kingmanTransition_eq]

/-- The forests at the leaves of a context in `Snaq.rootPairSep` are those of one lineage sampled
from each of `w`, `w'` and two from the leaf `none`. -/
theorem rootInput_eq_sampledInput (w w' : X) :
    rootInput w w' = Phylogenetics.sampledInput ![some w, some w', none, none] := by
  funext o G
  simp only [Phylogenetics.sampledInput]
  cases o with
  | none =>
      simp only [rootInput]
      congr 1
  | some x =>
      simp only [rootInput]
      congr 1
      ext K
      simp only [Phylogenetics.sampledAt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_union]
      constructor
      · rintro (h | h)
        · split_ifs at h with hw
          · exact ⟨0, by simp [hw], (Finset.mem_singleton.1 h).symm⟩
          · simp at h
        · split_ifs at h with hw
          · exact ⟨1, by simp [hw], (Finset.mem_singleton.1 h).symm⟩
          · simp at h
      · rintro ⟨l, hl, rfl⟩
        fin_cases l <;> simp_all [eq_comm]

theorem Net.rootPairSep_toPhylo (N C : Net X) (w w' : X) :
    Snaq.rootPairSep N.toPhylo C.toPhylo w w' = N.rootPairSep C w w' := by
  simp only [Snaq.rootPairSep, Net.rootPairSep, Net.quartetCF_toPhylo, ← Net.context_toPhylo,
    Phylogenetics.Net.quartetCF, Phylogenetics.Net.geneTreeDist, Phylogenetics.Net.forestDist_eq,
    rootInput_eq_sampledInput]

namespace Net.Cycle

variable {N : Net X} (Ω : N.Cycle)

omit [DecidableEq X] in
theorem pendants_toPhylo :
    cyclePendants Ω.toPhylo = Ω.pendants.map (Option.map fun p => (p.1, p.2.toPhylo)) := by
  unfold cyclePendants Net.Cycle.pendants
  by_cases h : Ω.top = N
  · rw [ite_eq_left ((top_toPhylo_eq_iff Ω).2 h), ite_eq_left h]
    simp [Net.Cycle.toPhylo, Side.nodes_toPhylo, Function.comp_def]
  · rw [ite_eq_right (mt (top_toPhylo_eq_iff Ω).1 h), ite_eq_right h]
    simp [Net.Cycle.toPhylo, Side.nodes_toPhylo, Function.comp_def]

theorem pairSep_toPhylo (i : ℕ) (a b : X) : cyclePairSep Ω.toPhylo i a b = Ω.pairSep i a b := by
  unfold cyclePairSep Net.Cycle.pairSep
  rw [pendants_toPhylo, ← Option.map_none (f := fun p : ℝ × Net X => (p.1, p.2.toPhylo)),
    List.getD_map]
  cases Ω.pendants.getD i none with
  | none => exact Net.rootPairSep_toPhylo N Ω.top a b
  | some p =>
      obtain ⟨ℓ, M⟩ := p
      exact Net.pairSep_toPhylo M ℓ a b

end Net.Cycle

end Snaq
