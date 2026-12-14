module

public import Snaq.Identifiability.Defs
public import Snaq.Components.Pairs
import all Phylogenetics.NMSC.Level1.Process
import all Phylogenetics.NMSC.Level1.Context
import all Phylogenetics.NMSC.Level1.Cycle

/-! # Another cycle with the shape of a cycle of `N`

The witnesses of non-detectability and non-identifiability replace the subnetwork `Ω.top` below
the top node of a cycle `Ω` of `N` by a cycle term with the same attached subnetworks and other
parameters: `(Net.punch Ω.top N).bind (Option.elim T .leaf)`. This module gives the tools on terms.

* `Snaq.Side.relen`: a side with the same pendant subnetworks and other edge lengths.
* `Snaq.Net.stretch`: the context of a subnetwork with the edge above its hole `none` lengthened by
  `δ`; the coalescent on it is the coalescent on the context with the forest at `none` carried
  along the extra length (`Snaq.Net.forestDistOf_stretch`).
* Substitution (`Phylogenetics.Net.bind`): its subnetworks, its shape, the edge lengths of A1;
  `Snaq.Net.punch_bind`: the context of the substituted cycle term is the context it was
  substituted into. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

universe u v

local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side

/-! ### Subnetworks -/

section Subnets

variable {α : Type u} {β : Type v}

/-- A network is one of its subnetworks. -/
theorem Net.mem_subnets_self : ∀ N : PNet α, N ∈ N.subnets
  | .leaf _ => by simp [Phylogenetics.Net.subnets]
  | .tree _ _ _ _ => by simp [Phylogenetics.Net.subnets]
  | .cycle _ _ _ _ _ => by simp [Phylogenetics.Net.subnets]

mutual
/-- The subnetworks of a subnetwork are subnetworks. -/
theorem Net.mem_subnets_trans {K : PNet α} :
    ∀ {N M : PNet α}, M ∈ N.subnets → K ∈ M.subnets → K ∈ N.subnets
  | .leaf x, M, h, hK => by
      simp only [Phylogenetics.Net.subnets, List.mem_singleton] at h
      subst h
      exact hK
  | .tree ℓ₁ N₁ ℓ₂ N₂, M, h, hK => by
      simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · simpa [Phylogenetics.Net.subnets] using hK
      · exact Or.inr (Or.inl (Net.mem_subnets_trans h hK))
      · exact Or.inr (Or.inr (Net.mem_subnets_trans h hK))
  | .cycle γ S₁ S₂ ℓ N, M, h, hK => by
      simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | (h | h) | h
      · simpa [Phylogenetics.Net.subnets, or_assoc] using hK
      · exact Or.inr (Or.inl (Or.inl (Side.mem_subnets_trans h hK)))
      · exact Or.inr (Or.inl (Or.inr (Side.mem_subnets_trans h hK)))
      · exact Or.inr (Or.inr (Net.mem_subnets_trans h hK))

/-- The same for the subnetworks hanging from a side. -/
theorem Side.mem_subnets_trans {K : PNet α} :
    ∀ {S : PSide α} {M : PNet α}, M ∈ S.subnets → K ∈ M.subnets → K ∈ S.subnets
  | .hyb _, M, h, _ => by simp [Phylogenetics.Side.subnets] at h
  | .node ℓ b N S, M, h, hK => by
      simp only [Phylogenetics.Side.subnets, List.mem_append] at h ⊢
      rcases h with h | h
      · exact Or.inl (Net.mem_subnets_trans h hK)
      · exact Or.inr (Side.mem_subnets_trans h hK)
end

mutual
/-- A subnetwork is no larger than the network. -/
theorem Net.sizeOf_le_of_mem_subnets :
    ∀ {N M : PNet α}, M ∈ N.subnets → sizeOf M ≤ sizeOf N
  | .leaf x, M, h => by
      simp only [Phylogenetics.Net.subnets, List.mem_singleton] at h
      subst h
      exact le_rfl
  | .tree ℓ₁ N₁ ℓ₂ N₂, M, h => by
      simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact le_rfl
      · have := Net.sizeOf_le_of_mem_subnets h
        simp only [Phylogenetics.Net.tree.sizeOf_spec]
        omega
      · have := Net.sizeOf_le_of_mem_subnets h
        simp only [Phylogenetics.Net.tree.sizeOf_spec]
        omega
  | .cycle γ S₁ S₂ ℓ N, M, h => by
      simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
      rcases h with rfl | (h | h) | h
      · exact le_rfl
      · have := Side.sizeOf_le_of_mem_subnets h
        simp only [Phylogenetics.Net.cycle.sizeOf_spec]
        omega
      · have := Side.sizeOf_le_of_mem_subnets h
        simp only [Phylogenetics.Net.cycle.sizeOf_spec]
        omega
      · have := Net.sizeOf_le_of_mem_subnets h
        simp only [Phylogenetics.Net.cycle.sizeOf_spec]
        omega

/-- The subnetworks hanging from a side are smaller than the side. -/
theorem Side.sizeOf_le_of_mem_subnets :
    ∀ {S : PSide α} {M : PNet α}, M ∈ S.subnets → sizeOf M < sizeOf S
  | .hyb _, M, h => by simp [Phylogenetics.Side.subnets] at h
  | .node ℓ b N S, M, h => by
      simp only [Phylogenetics.Side.subnets, List.mem_append] at h
      rcases h with h | h
      · have := Net.sizeOf_le_of_mem_subnets h
        simp only [Phylogenetics.Side.node.sizeOf_spec]
        omega
      · have := Side.sizeOf_le_of_mem_subnets h
        simp only [Phylogenetics.Side.node.sizeOf_spec]
        omega
end

/-- A cycle term is not a subnetwork of the network below its hybrid node. -/
theorem Net.cycle_not_mem_subnets_below {γ ℓ : ℝ} {S₁ S₂ : PSide α} {B : PNet α} :
    Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∉ B.subnets := fun h => by
  have := Net.sizeOf_le_of_mem_subnets h
  simp only [Phylogenetics.Net.cycle.sizeOf_spec] at this
  omega

/-- A cycle term is not a subnetwork hanging from one of its sides. -/
theorem Net.cycle_not_mem_subnets_side₁ {γ ℓ : ℝ} {S₁ S₂ : PSide α} {B : PNet α} :
    Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∉ S₁.subnets := fun h => by
  have := Side.sizeOf_le_of_mem_subnets h
  simp only [Phylogenetics.Net.cycle.sizeOf_spec] at this
  omega

/-- A cycle term is not a subnetwork hanging from one of its sides. -/
theorem Net.cycle_not_mem_subnets_side₂ {γ ℓ : ℝ} {S₁ S₂ : PSide α} {B : PNet α} :
    Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∉ S₂.subnets := fun h => by
  have := Side.sizeOf_le_of_mem_subnets h
  simp only [Phylogenetics.Net.cycle.sizeOf_spec] at this
  omega

end Subnets

/-! ### Substitution -/

section Bind

variable {α : Type u} {β : Type v}

mutual
/-- The network substituted for a leaf is a subnetwork of the result. -/
theorem Net.mem_subnets_bind_of_mem (f : α → PNet β) :
    ∀ (K : PNet α) {a : α}, a ∈ K.leaves → f a ∈ (K.bind f).subnets
  | .leaf x, a, h => by
      simp only [Phylogenetics.Net.leaves, List.mem_singleton] at h
      subst h
      exact Net.mem_subnets_self _
  | .tree ℓ₁ K₁ ℓ₂ K₂, a, h => by
      simp only [Phylogenetics.Net.leaves, List.mem_append] at h
      simp only [Phylogenetics.Net.bind, Phylogenetics.Net.subnets, List.mem_cons,
        List.mem_append]
      rcases h with h | h
      · exact Or.inr (Or.inl (Net.mem_subnets_bind_of_mem f K₁ h))
      · exact Or.inr (Or.inr (Net.mem_subnets_bind_of_mem f K₂ h))
  | .cycle γ S₁ S₂ ℓ K, a, h => by
      simp only [Phylogenetics.Net.leaves, List.mem_append] at h
      simp only [Phylogenetics.Net.bind, Phylogenetics.Net.subnets, List.mem_cons,
        List.mem_append]
      rcases h with (h | h) | h
      · exact Or.inr (Or.inl (Or.inl (Side.mem_subnets_bind_of_mem f S₁ h)))
      · exact Or.inr (Or.inl (Or.inr (Side.mem_subnets_bind_of_mem f S₂ h)))
      · exact Or.inr (Or.inr (Net.mem_subnets_bind_of_mem f K h))

/-- The same along a side. -/
theorem Side.mem_subnets_bind_of_mem (f : α → PNet β) :
    ∀ (S : PSide α) {a : α}, a ∈ S.leaves → f a ∈ (S.bind f).subnets
  | .hyb _, a, h => by simp [Phylogenetics.Side.leaves] at h
  | .node ℓ b K S, a, h => by
      simp only [Phylogenetics.Side.leaves, List.mem_append] at h
      simp only [Phylogenetics.Side.bind, Phylogenetics.Side.subnets, List.mem_append]
      rcases h with h | h
      · exact Or.inl (Net.mem_subnets_bind_of_mem f K h)
      · exact Or.inr (Side.mem_subnets_bind_of_mem f S h)
end

mutual
/-- Substitution maps subnetworks to subnetworks. -/
theorem Net.bind_mem_subnets_bind (f : α → PNet β) :
    ∀ (K : PNet α) {M : PNet α}, M ∈ K.subnets → M.bind f ∈ (K.bind f).subnets
  | .leaf x, M, h => by
      simp only [Phylogenetics.Net.subnets, List.mem_singleton] at h
      subst h
      exact Net.mem_subnets_self _
  | .tree ℓ₁ K₁ ℓ₂ K₂, M, h => by
      simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
      simp only [Phylogenetics.Net.bind, Phylogenetics.Net.subnets, List.mem_cons,
        List.mem_append]
      rcases h with rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Net.bind_mem_subnets_bind f K₁ h))
      · exact Or.inr (Or.inr (Net.bind_mem_subnets_bind f K₂ h))
  | .cycle γ S₁ S₂ ℓ K, M, h => by
      simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
      simp only [Phylogenetics.Net.bind, Phylogenetics.Net.subnets, List.mem_cons,
        List.mem_append]
      rcases h with rfl | (h | h) | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Side.bind_mem_subnets_bind f S₁ h)))
      · exact Or.inr (Or.inl (Or.inr (Side.bind_mem_subnets_bind f S₂ h)))
      · exact Or.inr (Or.inr (Net.bind_mem_subnets_bind f K h))

/-- The same along a side. -/
theorem Side.bind_mem_subnets_bind (f : α → PNet β) :
    ∀ (S : PSide α) {M : PNet α}, M ∈ S.subnets → M.bind f ∈ (S.bind f).subnets
  | .hyb _, M, h => by simp [Phylogenetics.Side.subnets] at h
  | .node ℓ b K S, M, h => by
      simp only [Phylogenetics.Side.subnets, List.mem_append] at h
      simp only [Phylogenetics.Side.bind, Phylogenetics.Side.subnets, List.mem_append]
      rcases h with h | h
      · exact Or.inl (Net.bind_mem_subnets_bind f K h)
      · exact Or.inr (Side.bind_mem_subnets_bind f S h)
end

mutual
/-- The subnetworks of a substitution: inside a substituted network, or the substitution of a
subnetwork that is not a leaf. -/
theorem Net.mem_subnets_bind (f : α → PNet β) :
    ∀ (K : PNet α) {M : PNet β}, M ∈ (K.bind f).subnets →
      (∃ a ∈ K.leaves, M ∈ (f a).subnets) ∨
        ∃ M₀ ∈ K.subnets, M = M₀.bind f ∧ ∀ a, M₀ ≠ .leaf a
  | .leaf x, M, h => Or.inl ⟨x, by simp [Phylogenetics.Net.leaves], h⟩
  | .tree ℓ₁ K₁ ℓ₂ K₂, M, h => by
      simp only [Phylogenetics.Net.bind, Phylogenetics.Net.subnets, List.mem_cons,
        List.mem_append] at h
      rcases h with rfl | h | h
      · exact Or.inr ⟨.tree ℓ₁ K₁ ℓ₂ K₂, Net.mem_subnets_self _, rfl, fun a => by simp⟩
      · rcases Net.mem_subnets_bind f K₁ h with ⟨a, ha, hM⟩ | ⟨M₀, hM₀, rfl, hl⟩
        · exact Or.inl ⟨a, by simp [Phylogenetics.Net.leaves, ha], hM⟩
        · exact Or.inr ⟨M₀, by simp [Phylogenetics.Net.subnets, hM₀], rfl, hl⟩
      · rcases Net.mem_subnets_bind f K₂ h with ⟨a, ha, hM⟩ | ⟨M₀, hM₀, rfl, hl⟩
        · exact Or.inl ⟨a, by simp [Phylogenetics.Net.leaves, ha], hM⟩
        · exact Or.inr ⟨M₀, by simp [Phylogenetics.Net.subnets, hM₀], rfl, hl⟩
  | .cycle γ S₁ S₂ ℓ K, M, h => by
      simp only [Phylogenetics.Net.bind, Phylogenetics.Net.subnets, List.mem_cons,
        List.mem_append] at h
      rcases h with rfl | (h | h) | h
      · exact Or.inr ⟨.cycle γ S₁ S₂ ℓ K, Net.mem_subnets_self _, rfl, fun a => by simp⟩
      · rcases Side.mem_subnets_bind f S₁ h with ⟨a, ha, hM⟩ | ⟨M₀, hM₀, rfl, hl⟩
        · exact Or.inl ⟨a, by simp [Phylogenetics.Net.leaves, ha], hM⟩
        · exact Or.inr ⟨M₀, by simp [Phylogenetics.Net.subnets, hM₀], rfl, hl⟩
      · rcases Side.mem_subnets_bind f S₂ h with ⟨a, ha, hM⟩ | ⟨M₀, hM₀, rfl, hl⟩
        · exact Or.inl ⟨a, by simp [Phylogenetics.Net.leaves, ha], hM⟩
        · exact Or.inr ⟨M₀, by simp [Phylogenetics.Net.subnets, hM₀], rfl, hl⟩
      · rcases Net.mem_subnets_bind f K h with ⟨a, ha, hM⟩ | ⟨M₀, hM₀, rfl, hl⟩
        · exact Or.inl ⟨a, by simp [Phylogenetics.Net.leaves, ha], hM⟩
        · exact Or.inr ⟨M₀, by simp [Phylogenetics.Net.subnets, hM₀], rfl, hl⟩

/-- The same along a side. -/
theorem Side.mem_subnets_bind (f : α → PNet β) :
    ∀ (S : PSide α) {M : PNet β}, M ∈ (S.bind f).subnets →
      (∃ a ∈ S.leaves, M ∈ (f a).subnets) ∨
        ∃ M₀ ∈ S.subnets, M = M₀.bind f ∧ ∀ a, M₀ ≠ .leaf a
  | .hyb _, M, h => by simp [Phylogenetics.Side.bind, Phylogenetics.Side.subnets] at h
  | .node ℓ b K S, M, h => by
      simp only [Phylogenetics.Side.bind, Phylogenetics.Side.subnets, List.mem_append] at h
      rcases h with h | h
      · rcases Net.mem_subnets_bind f K h with ⟨a, ha, hM⟩ | ⟨M₀, hM₀, rfl, hl⟩
        · exact Or.inl ⟨a, by simp [Phylogenetics.Side.leaves, ha], hM⟩
        · exact Or.inr ⟨M₀, by simp [Phylogenetics.Side.subnets, hM₀], rfl, hl⟩
      · rcases Side.mem_subnets_bind f S h with ⟨a, ha, hM⟩ | ⟨M₀, hM₀, rfl, hl⟩
        · exact Or.inl ⟨a, by simp [Phylogenetics.Side.leaves, ha], hM⟩
        · exact Or.inr ⟨M₀, by simp [Phylogenetics.Side.subnets, hM₀], rfl, hl⟩
end

mutual
/-- Substitution preserves the shape. -/
theorem Net.sameShape_bind {f g : α → PNet β} (hfg : ∀ a, Net.SameShape (f a) (g a)) :
    ∀ {K K' : PNet α}, Net.SameShape K K' → Net.SameShape (K.bind f) (K'.bind g)
  | _, _, .leaf x => hfg x
  | _, _, .tree h₁ h₂ => .tree (Net.sameShape_bind hfg h₁) (Net.sameShape_bind hfg h₂)
  | _, _, .cycle h₁ h₂ h₀ =>
      .cycle (Side.sameShape_bind hfg h₁) (Side.sameShape_bind hfg h₂)
        (Net.sameShape_bind hfg h₀)

/-- The same along a side. -/
theorem Side.sameShape_bind {f g : α → PNet β} (hfg : ∀ a, Net.SameShape (f a) (g a)) :
    ∀ {S S' : PSide α}, Side.SameShape S S' → Side.SameShape (S.bind f) (S'.bind g)
  | _, _, .hyb ℓ ℓ' => .hyb ℓ ℓ'
  | _, _, .node h₁ h₂ => .node (Net.sameShape_bind hfg h₁) (Side.sameShape_bind hfg h₂)
end

mutual
/-- Every network has its own shape. -/
theorem Net.sameShape_refl : ∀ N : PNet α, Net.SameShape N N
  | .leaf x => .leaf x
  | .tree _ N₁ _ N₂ => .tree (Net.sameShape_refl N₁) (Net.sameShape_refl N₂)
  | .cycle _ S₁ S₂ _ N =>
      .cycle (Side.sameShape_refl S₁) (Side.sameShape_refl S₂) (Net.sameShape_refl N)

/-- Every side has its own shape. -/
theorem Side.sameShape_refl : ∀ S : PSide α, Side.SameShape S S
  | .hyb ℓ => .hyb ℓ ℓ
  | .node _ _ N S => .node (Net.sameShape_refl N) (Side.sameShape_refl S)
end

mutual
/-- The edge lengths of A1 on a substitution. -/
theorem Net.edgesA1_bind (f : α → PNet β) :
    ∀ K : PNet α, Net.EdgesA1 (K.bind f) ↔ Net.EdgesA1 K ∧ ∀ a ∈ K.leaves, Net.EdgesA1 (f a)
  | .leaf x => by simp [Phylogenetics.Net.bind, Net.EdgesA1, Phylogenetics.Net.leaves]
  | .tree ℓ₁ K₁ ℓ₂ K₂ => by
      simp only [Phylogenetics.Net.bind, Net.EdgesA1, Net.edgesA1_bind f K₁,
        Net.edgesA1_bind f K₂, Phylogenetics.Net.leaves, List.mem_append]
      constructor
      · rintro ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩
        exact ⟨⟨h1, h2, h3, h5⟩, fun a ha => ha.elim (h4 a) (h6 a)⟩
      · rintro ⟨⟨h1, h2, h3, h5⟩, h⟩
        exact ⟨h1, h2, ⟨h3, fun a ha => h a (Or.inl ha)⟩, h5, fun a ha => h a (Or.inr ha)⟩
  | .cycle γ S₁ S₂ ℓ K => by
      simp only [Phylogenetics.Net.bind, Net.EdgesA1, Side.edgesA1_bind f S₁,
        Side.edgesA1_bind f S₂, Net.edgesA1_bind f K, Phylogenetics.Net.leaves,
        List.mem_append]
      constructor
      · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩
        exact ⟨⟨h1, h2, h4, h6⟩, fun a ha => ha.elim (fun ha => ha.elim (h3 a) (h5 a)) (h7 a)⟩
      · rintro ⟨⟨h1, h2, h4, h6⟩, h⟩
        exact ⟨h1, ⟨h2, fun a ha => h a (Or.inl (Or.inl ha))⟩,
          ⟨h4, fun a ha => h a (Or.inl (Or.inr ha))⟩, h6, fun a ha => h a (Or.inr ha)⟩

/-- The same along a side. -/
theorem Side.edgesA1_bind (f : α → PNet β) :
    ∀ S : PSide α, Side.EdgesA1 (S.bind f) ↔ Side.EdgesA1 S ∧ ∀ a ∈ S.leaves, Net.EdgesA1 (f a)
  | .hyb ℓ => by simp [Phylogenetics.Side.bind, Side.EdgesA1, Phylogenetics.Side.leaves]
  | .node ℓ b K S => by
      simp only [Phylogenetics.Side.bind, Side.EdgesA1, Net.edgesA1_bind f K,
        Side.edgesA1_bind f S, Phylogenetics.Side.leaves, List.mem_append]
      constructor
      · rintro ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩
        exact ⟨⟨h1, h2, h3, h5⟩, fun a ha => ha.elim (h4 a) (h6 a)⟩
      · rintro ⟨⟨h1, h2, h3, h5⟩, h⟩
        exact ⟨h1, h2, ⟨h3, fun a ha => h a (Or.inl ha)⟩, h5, fun a ha => h a (Or.inr ha)⟩
end

mutual
/-- Positive edge lengths satisfy A1. -/
theorem Net.edgesA1_of_edgesPos : ∀ {N : PNet α}, Net.EdgesPos N → Net.EdgesA1 N
  | .leaf _, _ => trivial
  | .tree _ _ _ _, ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, Net.edgesA1_of_edgesPos h3, Net.edgesA1_of_edgesPos h4⟩
  | .cycle _ _ _ _ _, ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, Side.edgesA1_of_edgesPos h2, Side.edgesA1_of_edgesPos h3, Net.edgesA1_of_edgesPos h4⟩

/-- The same along a side. -/
theorem Side.edgesA1_of_edgesPos : ∀ {S : PSide α}, Side.EdgesPos S → Side.EdgesA1 S
  | .hyb _, h => le_of_lt h
  | .node _ _ _ _, ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, Net.edgesA1_of_edgesPos h3, Side.edgesA1_of_edgesPos h4⟩
end

mutual
/-- Positive edge lengths pass to subnetworks. -/
theorem Net.edgesPos_of_mem_subnets :
    ∀ {N M : PNet α}, M ∈ N.subnets → Net.EdgesPos N → Net.EdgesPos M
  | .leaf x, M, h, hN => by
      simp only [Phylogenetics.Net.subnets, List.mem_singleton] at h
      subst h
      exact hN
  | .tree ℓ₁ N₁ ℓ₂ N₂, M, h, hN => by
      simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact hN
      · exact Net.edgesPos_of_mem_subnets h hN.2.2.1
      · exact Net.edgesPos_of_mem_subnets h hN.2.2.2
  | .cycle γ S₁ S₂ ℓ N, M, h, hN => by
      simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
      rcases h with rfl | (h | h) | h
      · exact hN
      · exact Side.edgesPos_of_mem_subnets h hN.2.1
      · exact Side.edgesPos_of_mem_subnets h hN.2.2.1
      · exact Net.edgesPos_of_mem_subnets h hN.2.2.2

/-- The same along a side. -/
theorem Side.edgesPos_of_mem_subnets :
    ∀ {S : PSide α} {M : PNet α}, M ∈ S.subnets → Side.EdgesPos S → Net.EdgesPos M
  | .hyb _, M, h, _ => by simp [Phylogenetics.Side.subnets] at h
  | .node ℓ b N S, M, h, hS => by
      simp only [Phylogenetics.Side.subnets, List.mem_append] at h
      rcases h with h | h
      · exact Net.edgesPos_of_mem_subnets h hS.2.2.1
      · exact Side.edgesPos_of_mem_subnets h hS.2.2.2
end

mutual
/-- The edge lengths of A1 pass to subnetworks. -/
theorem Net.edgesA1_of_mem_subnets :
    ∀ {N M : PNet α}, M ∈ N.subnets → Net.EdgesA1 N → Net.EdgesA1 M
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

/-- The same along a side. -/
theorem Side.edgesA1_of_mem_subnets :
    ∀ {S : PSide α} {M : PNet α}, M ∈ S.subnets → Side.EdgesA1 S → Net.EdgesA1 M
  | .hyb _, M, h, _ => by simp [Phylogenetics.Side.subnets] at h
  | .node ℓ b N S, M, h, hS => by
      simp only [Phylogenetics.Side.subnets, List.mem_append] at h
      rcases h with h | h
      · exact Net.edgesA1_of_mem_subnets h hS.2.2.1
      · exact Side.edgesA1_of_mem_subnets h hS.2.2.2
end

/-- The root of a network with the shape of a network whose root is not on two parallel hybrid
edges is not either. -/
theorem noRootTwoCycle_of_sameShape {N N₂ : PNet α} (h : Net.SameShape N N₂)
    (hN : NoRootTwoCycle N) : NoRootTwoCycle N₂ := by
  intro γ a b ℓ B hN₂
  subst hN₂
  cases h with
  | cycle h₁ h₂ _ =>
    cases h₁
    cases h₂
    exact hN _ _ _ _ _ rfl

end Bind

/-! ### The context with the edge above the hole lengthened -/

section Stretch

variable {X : Type u}

/-- Whether a network is the hole `none` of a context. -/
def isHole : PNet (Option X) → Bool
  | .leaf none => true
  | _ => false

theorem isHole_iff {K : PNet (Option X)} : isHole K = true ↔ K = .leaf none := by
  cases K with
  | leaf o => cases o <;> simp [isHole]
  | tree => simp [isHole]
  | cycle => simp [isHole]

/-- The length added to the edge above `K`: `δ` if `K` is the hole. -/
def holeExtra (δ : ℝ) (K : PNet (Option X)) : ℝ := if isHole K then δ else 0

theorem holeExtra_of_ne {δ : ℝ} {K : PNet (Option X)} (h : K ≠ .leaf none) :
    holeExtra δ K = 0 := by
  rw [holeExtra, ite_eq_right (fun h' => h (isHole_iff.1 h'))]

mutual
/-- **The context with the edge above the hole lengthened by `δ`.** -/
def Net.stretch (δ : ℝ) : PNet (Option X) → PNet (Option X)
  | .leaf o => .leaf o
  | .tree ℓ₁ N₁ ℓ₂ N₂ =>
      .tree (ℓ₁ + holeExtra δ N₁) (Net.stretch δ N₁) (ℓ₂ + holeExtra δ N₂) (Net.stretch δ N₂)
  | .cycle γ S₁ S₂ ℓ N =>
      .cycle γ (Side.stretch δ S₁) (Side.stretch δ S₂) (ℓ + holeExtra δ N) (Net.stretch δ N)

/-- The same along a side. -/
def Side.stretch (δ : ℝ) : PSide (Option X) → PSide (Option X)
  | .hyb ℓ => .hyb ℓ
  | .node ℓ b N S => .node ℓ (b + holeExtra δ N) (Net.stretch δ N) (Side.stretch δ S)
end

mutual
/-- The lengths of the edges above the hole. -/
def Net.holeLens : PNet (Option X) → List ℝ
  | .leaf _ => []
  | .tree ℓ₁ N₁ ℓ₂ N₂ => (if isHole N₁ then [ℓ₁] else []) ++ (if isHole N₂ then [ℓ₂] else []) ++
      (Net.holeLens N₁ ++ Net.holeLens N₂)
  | .cycle _ S₁ S₂ ℓ N => (if isHole N then [ℓ] else []) ++
      (Side.holeLens S₁ ++ Side.holeLens S₂ ++ Net.holeLens N)

/-- The same along a side. -/
def Side.holeLens : PSide (Option X) → List ℝ
  | .hyb _ => []
  | .node _ b N S => (if isHole N then [b] else []) ++ (Net.holeLens N ++ Side.holeLens S)
end

mutual
theorem Net.stretch_leaves (δ : ℝ) : ∀ K : PNet (Option X), (Net.stretch δ K).leaves = K.leaves
  | .leaf _ => rfl
  | .tree _ K₁ _ K₂ => by
      simp only [Net.stretch, Phylogenetics.Net.leaves, Net.stretch_leaves δ K₁,
        Net.stretch_leaves δ K₂]
  | .cycle _ S₁ S₂ _ K => by
      simp only [Net.stretch, Phylogenetics.Net.leaves, Side.stretch_leaves δ S₁,
        Side.stretch_leaves δ S₂, Net.stretch_leaves δ K]

theorem Side.stretch_leaves (δ : ℝ) :
    ∀ S : PSide (Option X), (Side.stretch δ S).leaves = S.leaves
  | .hyb _ => rfl
  | .node _ _ K S => by
      simp only [Side.stretch, Phylogenetics.Side.leaves, Net.stretch_leaves δ K,
        Side.stretch_leaves δ S]
end

theorem Net.stretch_eq_hole_iff {δ : ℝ} {K : PNet (Option X)} :
    Net.stretch δ K = .leaf none ↔ K = .leaf none := by
  cases K with
  | leaf o => simp [Net.stretch]
  | tree => simp [Net.stretch]
  | cycle => simp [Net.stretch]

mutual
/-- Lengthening an edge keeps the shape. -/
theorem Net.sameShape_stretch (δ : ℝ) : ∀ K : PNet (Option X), Net.SameShape K (Net.stretch δ K)
  | .leaf o => .leaf o
  | .tree _ K₁ _ K₂ => .tree (Net.sameShape_stretch δ K₁) (Net.sameShape_stretch δ K₂)
  | .cycle _ S₁ S₂ _ K =>
      .cycle (Side.sameShape_stretch δ S₁) (Side.sameShape_stretch δ S₂)
        (Net.sameShape_stretch δ K)

theorem Side.sameShape_stretch (δ : ℝ) :
    ∀ S : PSide (Option X), Side.SameShape S (Side.stretch δ S)
  | .hyb ℓ => .hyb ℓ ℓ
  | .node _ _ K S => .node (Net.sameShape_stretch δ K) (Side.sameShape_stretch δ S)
end

private theorem rp_add_holeExtra_pos {δ ℓ : ℝ} {K : PNet (Option X)} (hℓ : 0 < ℓ)
    (h : isHole K = true → 0 < ℓ + δ) : 0 < ℓ + holeExtra δ K := by
  unfold holeExtra
  split_ifs with hK
  · exact h hK
  · rwa [add_zero]

mutual
/-- The lengths of the edges above the hole are lengths of A1 tree edges. -/
theorem Net.holeLens_pos : ∀ {K : PNet (Option X)}, Net.EdgesA1 K → ∀ ℓ ∈ Net.holeLens K, 0 < ℓ
  | .leaf _, _, ℓ, h => by simp [Net.holeLens] at h
  | .tree ℓ₁ K₁ ℓ₂ K₂, hK, ℓ, h => by
      simp only [Net.holeLens, List.mem_append] at h
      rcases h with (h | h) | h | h
      · split_ifs at h <;> simp at h; exact h ▸ hK.1
      · split_ifs at h <;> simp at h; exact h ▸ hK.2.1
      · exact Net.holeLens_pos hK.2.2.1 ℓ h
      · exact Net.holeLens_pos hK.2.2.2 ℓ h
  | .cycle _ S₁ S₂ ℓ' K, hK, ℓ, h => by
      simp only [Net.holeLens, List.mem_append] at h
      rcases h with h | (h | h) | h
      · split_ifs at h <;> simp at h; exact h ▸ hK.1
      · exact Side.holeLens_pos hK.2.1 ℓ h
      · exact Side.holeLens_pos hK.2.2.1 ℓ h
      · exact Net.holeLens_pos hK.2.2.2 ℓ h

theorem Side.holeLens_pos :
    ∀ {S : PSide (Option X)}, Side.EdgesA1 S → ∀ ℓ ∈ Side.holeLens S, 0 < ℓ
  | .hyb _, _, ℓ, h => by simp [Side.holeLens] at h
  | .node _ b K S, hS, ℓ, h => by
      simp only [Side.holeLens, List.mem_append] at h
      rcases h with h | h | h
      · split_ifs at h <;> simp at h; exact h ▸ hS.2.1
      · exact Net.holeLens_pos hS.2.2.1 ℓ h
      · exact Side.holeLens_pos hS.2.2.2 ℓ h
end

mutual
/-- **The edge lengths of A1 on the stretched context**, if the edges above the hole stay
positive. -/
theorem Net.edgesA1_stretch {δ : ℝ} :
    ∀ {K : PNet (Option X)}, Net.EdgesA1 K → (∀ ℓ ∈ Net.holeLens K, 0 < ℓ + δ) →
      Net.EdgesA1 (Net.stretch δ K)
  | .leaf _, _, _ => trivial
  | .tree ℓ₁ K₁ ℓ₂ K₂, hK, h => by
      simp only [Net.holeLens, List.mem_append] at h
      refine ⟨rp_add_holeExtra_pos hK.1 fun hh => h ℓ₁ (Or.inl (Or.inl (by simp [hh]))),
        rp_add_holeExtra_pos hK.2.1 fun hh => h ℓ₂ (Or.inl (Or.inr (by simp [hh]))),
        Net.edgesA1_stretch hK.2.2.1 fun ℓ hℓ => h ℓ (Or.inr (Or.inl hℓ)),
        Net.edgesA1_stretch hK.2.2.2 fun ℓ hℓ => h ℓ (Or.inr (Or.inr hℓ))⟩
  | .cycle _ S₁ S₂ ℓ' K, hK, h => by
      simp only [Net.holeLens, List.mem_append] at h
      refine ⟨rp_add_holeExtra_pos hK.1 fun hh => h ℓ' (Or.inl (by simp [hh])),
        Side.edgesA1_stretch hK.2.1 fun ℓ hℓ => h ℓ (Or.inr (Or.inl (Or.inl hℓ))),
        Side.edgesA1_stretch hK.2.2.1 fun ℓ hℓ => h ℓ (Or.inr (Or.inl (Or.inr hℓ))),
        Net.edgesA1_stretch hK.2.2.2 fun ℓ hℓ => h ℓ (Or.inr (Or.inr hℓ))⟩

theorem Side.edgesA1_stretch {δ : ℝ} :
    ∀ {S : PSide (Option X)}, Side.EdgesA1 S → (∀ ℓ ∈ Side.holeLens S, 0 < ℓ + δ) →
      Side.EdgesA1 (Side.stretch δ S)
  | .hyb _, hS, _ => hS
  | .node ℓ' b K S, hS, h => by
      simp only [Side.holeLens, List.mem_append] at h
      exact ⟨hS.1, rp_add_holeExtra_pos hS.2.1 fun hh => h b (Or.inl (by simp [hh])),
        Net.edgesA1_stretch hS.2.2.1 fun ℓ hℓ => h ℓ (Or.inr (Or.inl hℓ)),
        Side.edgesA1_stretch hS.2.2.2 fun ℓ hℓ => h ℓ (Or.inr (Or.inr hℓ))⟩
end

mutual
/-- The cycles of the stretched context are those of the context, with their inheritance
probabilities. -/
theorem Net.cycle_mem_subnets_stretch {δ γ ℓ : ℝ} {S₁ S₂ : PSide (Option X)}
    {B : PNet (Option X)} :
    ∀ {K : PNet (Option X)}, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ (Net.stretch δ K).subnets →
      ∃ S₁' S₂' ℓ' B', Phylogenetics.Net.cycle γ S₁' S₂' ℓ' B' ∈ K.subnets
  | .leaf _, h => by simp [Net.stretch, Phylogenetics.Net.subnets] at h
  | .tree ℓ₁ K₁ ℓ₂ K₂, h => by
      simp only [Net.stretch, Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
      rcases h with h | h | h
      · simp at h
      · obtain ⟨a, b, c, e, he⟩ := Net.cycle_mem_subnets_stretch h
        exact ⟨a, b, c, e, by simp [Phylogenetics.Net.subnets, he]⟩
      · obtain ⟨a, b, c, e, he⟩ := Net.cycle_mem_subnets_stretch h
        exact ⟨a, b, c, e, by simp [Phylogenetics.Net.subnets, he]⟩
  | .cycle γ' S₁' S₂' ℓ' K, h => by
      simp only [Net.stretch, Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
      rcases h with h | (h | h) | h
      · simp only [Phylogenetics.Net.cycle.injEq] at h
        exact ⟨S₁', S₂', ℓ', K, h.1 ▸ Net.mem_subnets_self _⟩
      · obtain ⟨a, b, c, e, he⟩ := Side.cycle_mem_subnets_stretch h
        exact ⟨a, b, c, e, by simp [Phylogenetics.Net.subnets, he]⟩
      · obtain ⟨a, b, c, e, he⟩ := Side.cycle_mem_subnets_stretch h
        exact ⟨a, b, c, e, by simp [Phylogenetics.Net.subnets, he]⟩
      · obtain ⟨a, b, c, e, he⟩ := Net.cycle_mem_subnets_stretch h
        exact ⟨a, b, c, e, by simp [Phylogenetics.Net.subnets, he]⟩

theorem Side.cycle_mem_subnets_stretch {δ γ ℓ : ℝ} {S₁ S₂ : PSide (Option X)}
    {B : PNet (Option X)} :
    ∀ {S : PSide (Option X)}, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ (Side.stretch δ S).subnets →
      ∃ S₁' S₂' ℓ' B', Phylogenetics.Net.cycle γ S₁' S₂' ℓ' B' ∈ S.subnets
  | .hyb _, h => by simp [Side.stretch, Phylogenetics.Side.subnets] at h
  | .node ℓ' b K S, h => by
      simp only [Side.stretch, Phylogenetics.Side.subnets, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨a, b, c, e, he⟩ := Net.cycle_mem_subnets_stretch h
        exact ⟨a, b, c, e, by simp [Phylogenetics.Side.subnets, he]⟩
      · obtain ⟨a, b, c, e, he⟩ := Side.cycle_mem_subnets_stretch h
        exact ⟨a, b, c, e, by simp [Phylogenetics.Side.subnets, he]⟩
end

section Coalescent

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The inputs of the stretched context: the forest at the hole is carried along the extra
length. -/
def stretchInput (δ : ℝ) (ι : Option X → Finset (Finset L) → ℝ) :
    Option X → Finset (Finset L) → ℝ :=
  fun o => o.elim (ι none ᵥ* kingmanTransition δ) fun x => ι (some x)

private theorem rp_child_stretch (δ : ℝ) (ι : Option X → Finset (Finset L) → ℝ) (ℓ : ℝ)
    {K : PNet (Option X)}
    (ih : K ≠ .leaf none → (Net.stretch δ K).forestDistOf ι = K.forestDistOf (stretchInput δ ι)) :
    (Net.stretch δ K).forestDistOf ι ᵥ* kingmanTransition (ℓ + holeExtra δ K) =
      K.forestDistOf (stretchInput δ ι) ᵥ* kingmanTransition ℓ := by
  by_cases hK : K = .leaf none
  · subst hK
    simp only [Net.stretch, Phylogenetics.Net.forestDistOf, stretchInput, Option.elim, holeExtra,
      isHole, ite_true]
    rw [kingmanTransition_add_vecMul, add_comm]
  · rw [holeExtra_of_ne hK, add_zero, ih hK]

mutual
/-- **The coalescent on the stretched context.** -/
theorem Net.forestDistOf_stretch (δ : ℝ) (ι : Option X → Finset (Finset L) → ℝ) :
    ∀ K : PNet (Option X), K ≠ .leaf none →
      (Net.stretch δ K).forestDistOf ι = K.forestDistOf (stretchInput δ ι)
  | .leaf none, h => absurd rfl h
  | .leaf (some x), _ => rfl
  | .tree ℓ₁ K₁ ℓ₂ K₂, _ => by
      have h₁ := rp_child_stretch δ ι ℓ₁ (Net.forestDistOf_stretch δ ι K₁)
      have h₂ := rp_child_stretch δ ι ℓ₂ (Net.forestDistOf_stretch δ ι K₂)
      simp only [Net.stretch, Phylogenetics.Net.forestDistOf, h₁, h₂]
  | .cycle γ S₁ S₂ ℓ K, _ => by
      have h₀ := rp_child_stretch δ ι ℓ (Net.forestDistOf_stretch δ ι K)
      have h₁ := Side.forestDistOf_stretch δ ι S₁
      have h₂ := Side.forestDistOf_stretch δ ι S₂
      simp only [Net.stretch, Phylogenetics.Net.forestDistOf, h₀, h₁, h₂]

/-- The same along a side. -/
theorem Side.forestDistOf_stretch (δ : ℝ) (ι : Option X → Finset (Finset L) → ℝ) :
    ∀ S : PSide (Option X), (Side.stretch δ S).forestDistOf ι = S.forestDistOf (stretchInput δ ι)
  | .hyb _ => rfl
  | .node ℓ b K S => by
      have h₀ := rp_child_stretch δ ι b (Net.forestDistOf_stretch δ ι K)
      have h₁ := Side.forestDistOf_stretch δ ι S
      simp only [Side.stretch, Phylogenetics.Side.forestDistOf, h₀, h₁]
end

end Coalescent

end Stretch

/-! ### Sides with other lengths -/

section Relen

variable {X : Type u}

/-- **A side with other edge lengths**: the edge above its node `j` (from the top) has length
`ℓs j`, the pendant edge of that node `fb j b` (`b` its length in `S`), the hybrid edge `h`; the
pendant subnetworks are those of `S`. -/
def Side.relen : PSide X → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → ℝ → PSide X
  | .hyb _, _, _, h => .hyb h
  | .node _ b M S, ℓs, fb, h =>
      .node (ℓs 0) (fb 0 b) M (Side.relen S (fun j => ℓs (j + 1)) (fun j => fb (j + 1)) h)

theorem Side.relen_leaves : ∀ (S : PSide X) (ℓs : ℕ → ℝ) (fb : ℕ → ℝ → ℝ) (h : ℝ),
    (Side.relen S ℓs fb h).leaves = S.leaves
  | .hyb _, _, _, _ => rfl
  | .node _ _ M S, ℓs, fb, h => by
      simp only [Side.relen, Phylogenetics.Side.leaves, Side.relen_leaves S]

theorem Side.relen_subnets : ∀ (S : PSide X) (ℓs : ℕ → ℝ) (fb : ℕ → ℝ → ℝ) (h : ℝ),
    (Side.relen S ℓs fb h).subnets = S.subnets
  | .hyb _, _, _, _ => rfl
  | .node _ _ M S, ℓs, fb, h => by
      simp only [Side.relen, Phylogenetics.Side.subnets, Side.relen_subnets S]

theorem Side.relen_hybLen : ∀ (S : PSide X) (ℓs : ℕ → ℝ) (fb : ℕ → ℝ → ℝ) (h : ℝ),
    (Side.relen S ℓs fb h).hybLen = h
  | .hyb _, _, _, _ => rfl
  | .node _ _ M S, ℓs, fb, h => by
      simp only [Side.relen, Phylogenetics.Side.hybLen, Side.relen_hybLen S]

theorem Side.relen_nodes : ∀ (S : PSide X) (ℓs : ℕ → ℝ) (fb : ℕ → ℝ → ℝ) (h : ℝ),
    (Side.relen S ℓs fb h).nodes = S.nodes.mapIdx fun j n => (ℓs j, fb j n.2.1, n.2.2)
  | .hyb _, _, _, _ => rfl
  | .node _ _ M S, ℓs, fb, h => by
      simp only [Side.relen, Phylogenetics.Side.nodes, Side.relen_nodes S, List.mapIdx_cons]

theorem Side.relen_nodes_length (S : PSide X) (ℓs : ℕ → ℝ) (fb : ℕ → ℝ → ℝ) (h : ℝ) :
    (Side.relen S ℓs fb h).nodes.length = S.nodes.length := by
  rw [Side.relen_nodes, List.length_mapIdx]

theorem Side.relen_nodes_getElem (S : PSide X) (ℓs : ℕ → ℝ) (fb : ℕ → ℝ → ℝ) (h : ℝ) {j : ℕ}
    (hj : j < (Side.relen S ℓs fb h).nodes.length) :
    (Side.relen S ℓs fb h).nodes[j] =
      (ℓs j, fb j (S.nodes[j]'(by rwa [Side.relen_nodes_length] at hj)).2.1,
        (S.nodes[j]'(by rwa [Side.relen_nodes_length] at hj)).2.2) := by
  simp only [Side.relen_nodes, List.getElem_mapIdx]

theorem Side.sameShape_relen : ∀ (S : PSide X) (ℓs : ℕ → ℝ) (fb : ℕ → ℝ → ℝ) (h : ℝ),
    Side.SameShape S (Side.relen S ℓs fb h)
  | .hyb _, _, _, h => .hyb _ h
  | .node _ _ M S, _, _, h => .node (Net.sameShape_refl M) (Side.sameShape_relen S _ _ h)

/-- The edge lengths of A1 on a side with other lengths. -/
theorem Side.edgesA1_relen : ∀ (S : PSide X) (ℓs : ℕ → ℝ) (fb : ℕ → ℝ → ℝ) (h : ℝ),
    Side.EdgesA1 S → (∀ j (hj : j < S.nodes.length), 0 < ℓs j ∧ 0 < fb j (S.nodes[j]).2.1) →
      0 ≤ h → Side.EdgesA1 (Side.relen S ℓs fb h)
  | .hyb _, _, _, _, _, _, hh => hh
  | .node _ b M S, ℓs, fb, h, hS, hl, hh => by
      have h0 := hl 0 (by simp [Phylogenetics.Side.nodes])
      exact ⟨h0.1, h0.2, hS.2.2.1, Side.edgesA1_relen S _ _ h hS.2.2.2
        (fun j hj => hl (j + 1) (by simp [Phylogenetics.Side.nodes]; omega)) hh⟩

end Relen

/-! ### The context of a substituted cycle -/

section Punch

variable {X : Type u}

/-- The context of `C` in `N` is the hole exactly when `N` is `C`. -/
theorem Net.punch_eq_hole_iff {C N : PNet X} : Net.punch C N = .leaf none ↔ N = C := by
  cases N with
  | leaf x =>
    simp only [Net.punch]
    split_ifs with h <;> simp [h]
  | tree ℓ₁ N₁ ℓ₂ N₂ =>
    simp only [Net.punch]
    split_ifs with h <;> simp [h]
  | cycle γ S₁ S₂ ℓ N =>
    simp only [Net.punch]
    split_ifs with h <;> simp [h]

mutual
/-- **The context of a cycle term substituted into a context `K`** is `K`, if the leaves of `K`
other than the hole are not leaves of the cycle term. -/
theorem Net.punch_bind {γ ℓ : ℝ} {S₁ S₂ : PSide X} {B : PNet X} :
    ∀ K : PNet (Option X),
      (∀ x, some x ∈ K.leaves → x ∉ (Phylogenetics.Net.cycle γ S₁ S₂ ℓ B).leaves) →
        Net.punch (.cycle γ S₁ S₂ ℓ B)
          (K.bind fun o => o.elim (.cycle γ S₁ S₂ ℓ B) .leaf) = K
  | .leaf none, _ => by simp [Phylogenetics.Net.bind, Net.punch]
  | .leaf (some x), _ => by simp [Phylogenetics.Net.bind, Net.punch]
  | .tree ℓ₁ K₁ ℓ₂ K₂, h => by
      simp only [Phylogenetics.Net.bind, Net.punch]
      rw [ite_eq_right (by simp), Net.punch_bind K₁ fun x hx => h x (by
          simp [Phylogenetics.Net.leaves, hx]),
        Net.punch_bind K₂ fun x hx => h x (by simp [Phylogenetics.Net.leaves, hx])]
  | .cycle γ' S₁' S₂' ℓ' K₀, h => by
      simp only [Phylogenetics.Net.bind, Net.punch]
      rw [ite_eq_right, Side.punch_bind S₁' fun x hx => h x (by simp [Phylogenetics.Net.leaves, hx]),
        Side.punch_bind S₂' fun x hx => h x (by simp [Phylogenetics.Net.leaves, hx]),
        Net.punch_bind K₀ fun x hx => h x (by simp [Phylogenetics.Net.leaves, hx])]
      intro heq
      have heq' := heq
      simp only [Phylogenetics.Net.cycle.injEq] at heq'
      obtain ⟨-, h₁, h₂, -, h₀⟩ := heq'
      set T : PNet X := .cycle γ S₁ S₂ ℓ B
      set f : Option X → PNet X := fun o => o.elim T .leaf
      by_cases hn : none ∈ (Phylogenetics.Net.cycle γ' S₁' S₂' ℓ' K₀).leaves
      · simp only [Phylogenetics.Net.leaves, List.mem_append] at hn
        rcases hn with (hn | hn) | hn
        · have := Side.mem_subnets_bind_of_mem f S₁' hn
          rw [h₁] at this
          exact Net.cycle_not_mem_subnets_side₁ this
        · have := Side.mem_subnets_bind_of_mem f S₂' hn
          rw [h₂] at this
          exact Net.cycle_not_mem_subnets_side₂ this
        · have := Net.mem_subnets_bind_of_mem f K₀ hn
          rw [h₀] at this
          exact Net.cycle_not_mem_subnets_below this
      · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ T.leaves_ne_nil
        have hy' : y ∈ ((Phylogenetics.Net.cycle γ' S₁' S₂' ℓ' K₀).bind f).leaves := by
          rw [show (Phylogenetics.Net.cycle γ' S₁' S₂' ℓ' K₀).bind f = T from heq]
          exact hy
        rw [Phylogenetics.Net.leaves_bind, List.mem_flatMap] at hy'
        obtain ⟨o, ho, hyo⟩ := hy'
        cases o with
        | none => exact hn ho
        | some z =>
          simp only [f, Option.elim, Phylogenetics.Net.leaves, List.mem_singleton] at hyo
          subst hyo
          exact h y ho hy

/-- The same along a side. -/
theorem Side.punch_bind {γ ℓ : ℝ} {S₁ S₂ : PSide X} {B : PNet X} :
    ∀ S : PSide (Option X),
      (∀ x, some x ∈ S.leaves → x ∉ (Phylogenetics.Net.cycle γ S₁ S₂ ℓ B).leaves) →
        Side.punch (.cycle γ S₁ S₂ ℓ B)
          (S.bind fun o => o.elim (.cycle γ S₁ S₂ ℓ B) .leaf) = S
  | .hyb _, _ => rfl
  | .node ℓ' b K S, h => by
      simp only [Phylogenetics.Side.bind, Side.punch]
      rw [Net.punch_bind K fun x hx => h x (by simp [Phylogenetics.Side.leaves, hx]),
        Side.punch_bind S fun x hx => h x (by simp [Phylogenetics.Side.leaves, hx])]
end

end Punch

/-! ### The cycle with new parameters -/

section Reparam

variable {X : Type u} [DecidableEq X] {N : PNet X} (Ω : N.Cycle)

/-- **New parameters for a cycle** `Ω` of `N`, with `p` nodes on `side₁` and `q` on `side₂`: the
inheritance probability `γ`; the lengths `edge e` of the edges of the two sides, in the order of
the cycle from the hybrid node (`edge 0` the hybrid edge of `side₁`, `edge 1, …, edge p` up
`side₁`, `edge (p + 1), …, edge (p + q)` down `side₂`, `edge (p + q + 1)` its hybrid edge); the
factor `lam i` of the separations of the pairs of the component at position `i`, which the pendant
edge of that component (or the edge above the top node, for the component of the root) realizes:
the edge grows by `-log (lam i)`. -/
structure CycleParams where
  /-- The inheritance probability. -/
  γ : ℝ
  /-- The lengths of the edges of the two sides. -/
  edge : ℕ → ℝ
  /-- The factor of the separations of each component. -/
  lam : ℕ → ℝ

variable (P : CycleParams)

/-- The new `side₁`. -/
def reparamSide₁ : PSide X :=
  Side.relen Ω.side₁ (fun j => P.edge (Ω.side₁.nodes.length - j))
    (fun j b => b - Real.log (P.lam (Ω.side₁.nodes.length - j))) (P.edge 0)

/-- The new `side₂`. -/
def reparamSide₂ : PSide X :=
  Side.relen Ω.side₂ (fun j => P.edge (Ω.side₁.nodes.length + 1 + j))
    (fun j b => b - Real.log (P.lam (Ω.size - (Ω.side₂.nodes.length - j))))
    (P.edge (Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1))

/-- The new cycle term, below the top node. -/
def reparamTop : PNet X :=
  .cycle P.γ (reparamSide₁ Ω P) (reparamSide₂ Ω P) (Ω.ℓ - Real.log (P.lam 0)) Ω.below

/-- The context of the new cycle: the context of `Ω.top`, with the edge above the hole lengthened
for the component of the root. -/
def reparamContext : PNet (Option X) :=
  Net.stretch (-Real.log (P.lam (Ω.side₁.nodes.length + 1))) (Net.punch Ω.top N)

/-- **The network with the new parameters**: `N` with `Ω.top` replaced by `reparamTop`. -/
def reparamNet : PNet X :=
  (reparamContext Ω P).bind fun o => o.elim (reparamTop Ω P) .leaf

omit [DecidableEq X] in
theorem none_mem_reparamContext : none ∈ (reparamContext Ω P).leaves := by
  rw [reparamContext, Net.stretch_leaves]
  exact Net.none_mem_leaves_punch Ω.top N Ω.mem

/-- **The new cycle.** -/
def reparamCycle : (reparamNet Ω P).Cycle where
  γ := P.γ
  side₁ := reparamSide₁ Ω P
  side₂ := reparamSide₂ Ω P
  ℓ := Ω.ℓ - Real.log (P.lam 0)
  below := Ω.below
  mem := Net.mem_subnets_bind_of_mem _ _ (none_mem_reparamContext Ω P)

theorem reparamCycle_top : (reparamCycle Ω P).top = reparamTop Ω P := rfl

theorem reparamCycle_γ : (reparamCycle Ω P).γ = P.γ := rfl

omit [DecidableEq X] in
theorem reparamSide₁_leaves : (reparamSide₁ Ω P).leaves = Ω.side₁.leaves :=
  Side.relen_leaves _ _ _ _

theorem reparamSide₂_leaves : (reparamSide₂ Ω P).leaves = Ω.side₂.leaves :=
  Side.relen_leaves _ _ _ _

theorem reparamTop_leaves : (reparamTop Ω P).leaves = Ω.top.leaves := by
  simp only [reparamTop, Net.Cycle.top, Phylogenetics.Net.leaves, reparamSide₁_leaves,
    reparamSide₂_leaves]

omit [DecidableEq X] in
theorem reparamSide₁_nodes_length :
    (reparamSide₁ Ω P).nodes.length = Ω.side₁.nodes.length :=
  Side.relen_nodes_length _ _ _ _

theorem reparamSide₂_nodes_length :
    (reparamSide₂ Ω P).nodes.length = Ω.side₂.nodes.length :=
  Side.relen_nodes_length _ _ _ _

omit [DecidableEq X] in
theorem reparamSide₁_pendants :
    (reparamSide₁ Ω P).nodes.map (fun n => n.2.2) = Ω.side₁.nodes.map (fun n => n.2.2) := by
  rw [reparamSide₁, Side.relen_nodes]
  exact List.ext_getElem (by simp) fun j h₁ h₂ => by simp [List.getElem_mapIdx]

theorem reparamSide₂_pendants :
    (reparamSide₂ Ω P).nodes.map (fun n => n.2.2) = Ω.side₂.nodes.map (fun n => n.2.2) := by
  rw [reparamSide₂, Side.relen_nodes]
  exact List.ext_getElem (by simp) fun j h₁ h₂ => by simp [List.getElem_mapIdx]

/-- The leaves of the new network are those of `N`. -/
theorem reparamNet_leaves : (reparamNet Ω P).leaves = N.leaves := by
  conv_rhs => rw [← Net.bind_punch Ω.top N]
  rw [reparamNet, reparamContext, Phylogenetics.Net.leaves_bind,
    Phylogenetics.Net.leaves_bind, Net.stretch_leaves]
  refine List.flatMap_congr fun o _ => ?_
  cases o with
  | none => exact reparamTop_leaves Ω P
  | some x => rfl

theorem reparamNet_taxa : (reparamNet Ω P).taxa = N.taxa := by
  rw [Phylogenetics.Net.taxa, Phylogenetics.Net.taxa, reparamNet_leaves]

theorem reparamTop_taxa : (reparamTop Ω P).taxa = Ω.top.taxa := by
  rw [Phylogenetics.Net.taxa, Phylogenetics.Net.taxa, reparamTop_leaves]

/-- **The context of the new cycle in the new network** is `reparamContext`. -/
theorem punch_reparamNet (hN : N.leaves.Nodup) :
    Net.punch (reparamTop Ω P) (reparamNet Ω P) = reparamContext Ω P := by
  have hK : none ∈ (Net.punch Ω.top N).leaves := Net.none_mem_leaves_punch Ω.top N Ω.mem
  obtain ⟨-, -, hKC⟩ := ns_context_nodup hN hK (Net.bind_punch Ω.top N).symm
  exact Net.punch_bind _ fun x hx => by
    rw [reparamContext, Net.stretch_leaves] at hx
    show x ∉ (reparamTop Ω P).leaves
    rw [reparamTop_leaves]
    exact hKC x hx

/-- The new cycle has its top node at the root exactly when `Ω` has. -/
theorem reparamCycle_top_eq_iff (hN : N.leaves.Nodup) :
    (reparamCycle Ω P).top = reparamNet Ω P ↔ Ω.top = N := by
  rw [reparamCycle_top]
  constructor
  · intro h
    have h1 := punch_reparamNet Ω P hN
    rw [← h] at h1
    have h2 : Net.punch (reparamTop Ω P) (reparamTop Ω P) = .leaf none :=
      Net.punch_eq_hole_iff.2 rfl
    rw [h2, reparamContext, eq_comm, Net.stretch_eq_hole_iff] at h1
    exact (Net.punch_eq_hole_iff.1 h1).symm
  · intro h
    have h1 : Net.punch Ω.top N = .leaf none := Net.punch_eq_hole_iff.2 h.symm
    rw [reparamNet, reparamContext, h1]
    rfl

/-- The components of the new cycle are those of `Ω`. -/
theorem reparamCycle_components (hN : N.leaves.Nodup) :
    (reparamCycle Ω P).components = Ω.components := by
  have e₁ : (reparamCycle Ω P).side₁.nodes.reverse.map (fun n => n.2.2.taxa) =
      Ω.side₁.nodes.reverse.map (fun n => n.2.2.taxa) := by
    have p₁ := congrArg (List.map Phylogenetics.Net.taxa) (reparamSide₁_pendants Ω P)
    rw [List.map_map, List.map_map] at p₁
    rw [List.map_reverse, List.map_reverse]
    exact congrArg List.reverse p₁
  have e₂ : (reparamCycle Ω P).side₂.nodes.map (fun n => n.2.2.taxa) =
      Ω.side₂.nodes.map (fun n => n.2.2.taxa) := by
    have p₂ := congrArg (List.map Phylogenetics.Net.taxa) (reparamSide₂_pendants Ω P)
    rw [List.map_map, List.map_map] at p₂
    exact p₂
  have ht := reparamCycle_top_eq_iff Ω P hN
  have hb : (reparamCycle Ω P).below = Ω.below := rfl
  rw [Net.Cycle.components, Net.Cycle.components, e₁, e₂, hb, reparamCycle_top, reparamNet_taxa,
    reparamTop_taxa]
  rw [reparamCycle_top] at ht
  by_cases h : Ω.top = N
  · rw [ite_eq_left (ht.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (ht.1 h')), ite_eq_right h]

theorem reparamCycle_size (hN : N.leaves.Nodup) : (reparamCycle Ω P).size = Ω.size := by
  rw [Net.Cycle.size, Net.Cycle.size, reparamCycle_components Ω P hN]

theorem reparamCycle_component (hN : N.leaves.Nodup) (i : ℕ) :
    (reparamCycle Ω P).component i = Ω.component i := by
  rw [Net.Cycle.component, Net.Cycle.component, reparamCycle_components Ω P hN]

/-- The new network has the shape of `N`. -/
theorem sameShape_reparamNet : Net.SameShape N (reparamNet Ω P) := by
  have hfg : ∀ o : Option X, Net.SameShape (o.elim Ω.top .leaf) (o.elim (reparamTop Ω P) .leaf) := by
    intro o
    cases o with
    | none =>
      exact .cycle (Side.sameShape_relen _ _ _ _) (Side.sameShape_relen _ _ _ _)
        (Net.sameShape_refl _)
    | some x => exact .leaf x
  have := Net.sameShape_bind hfg (Net.sameShape_stretch
    (-Real.log (P.lam (Ω.side₁.nodes.length + 1))) (Net.punch Ω.top N))
  rwa [Net.bind_punch] at this

/-! ### The edges of the new cycle -/

/-- The lengths of the edges of the two sides of `Ω`, from the hybrid node up `side₁` and down
`side₂`: the edges of the cycle, the two edges at the top node apart. -/
def sideEdges : List ℝ :=
  [Ω.side₁.hybLen] ++ Ω.side₁.nodes.reverse.map (fun n => n.1) ++
    Ω.side₂.nodes.map (fun n => n.1) ++ [Ω.side₂.hybLen]

omit [DecidableEq X] in
private theorem sideEdges_eq : sideEdges Ω = ncE Ω := rfl

/-- The edges of the sides of the new cycle are `P.edge`. -/
theorem reparam_sideEdges {e : ℕ}
    (he : e < Ω.side₁.nodes.length + Ω.side₂.nodes.length + 2) :
    (sideEdges (reparamCycle Ω P)).getD e 0 = P.edge e := by
  rw [sideEdges_eq]
  have hp : (reparamCycle Ω P).side₁.nodes.length = Ω.side₁.nodes.length :=
    reparamSide₁_nodes_length Ω P
  have hq : (reparamCycle Ω P).side₂.nodes.length = Ω.side₂.nodes.length :=
    reparamSide₂_nodes_length Ω P
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · rw [ncE_zero]
    exact Side.relen_hybLen _ _ _ _
  by_cases h1 : e ≤ Ω.side₁.nodes.length
  · obtain ⟨i, rfl⟩ : ∃ i, e = i + 1 := ⟨e - 1, by omega⟩
    rw [ncE_side₁ _ (by omega), List.getElem_reverse]
    simp only [reparamCycle, reparamSide₁, Side.relen_nodes, List.getElem_mapIdx,
      List.length_mapIdx]
    congr 1
    omega
  by_cases h2 : e ≤ Ω.side₁.nodes.length + Ω.side₂.nodes.length
  · obtain ⟨j, rfl⟩ : ∃ j, e = Ω.side₁.nodes.length + 1 + j :=
      ⟨e - Ω.side₁.nodes.length - 1, by omega⟩
    have := ncE_side₂ (reparamCycle Ω P) (j := j) (by omega)
    rw [hp] at this
    rw [this]
    simp only [reparamCycle, reparamSide₂, Side.relen_nodes, List.getElem_mapIdx]
  · have he' : e = Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1 := by omega
    have := ncE_last (reparamCycle Ω P)
    rw [hp, hq] at this
    rw [he', this]
    exact Side.relen_hybLen _ _ _ _

/-- **The edges of the new cycle, the top node not at the root.** -/
theorem reparam_edgeLen_of_ne (hN : N.leaves.Nodup) (h : Ω.top ≠ N) {m : ℕ} (hm : m < Ω.size) :
    (reparamCycle Ω P).edgeLen m = P.edge m := by
  have h₂ : (reparamCycle Ω P).top ≠ reparamNet Ω P :=
    fun h' => h ((reparamCycle_top_eq_iff Ω P hN).1 h')
  rw [nc_edgeLen_of_ne _ h₂, ← sideEdges_eq, reparam_sideEdges]
  rw [Net.Cycle.size_of_top_ne Ω h] at hm
  exact hm

/-- **The edges of the new cycle, the top node at the root**: the two edges at the root form one
edge of the cycle. -/
theorem reparam_edgeLen_of_eq (hN : N.leaves.Nodup) (h : Ω.top = N) {m : ℕ} (hm : m < Ω.size) :
    (reparamCycle Ω P).edgeLen m =
      if m < Ω.side₁.nodes.length then P.edge m
      else if m = Ω.side₁.nodes.length then
        P.edge Ω.side₁.nodes.length + P.edge (Ω.side₁.nodes.length + 1)
      else P.edge (m + 1) := by
  have h₂ : (reparamCycle Ω P).top = reparamNet Ω P := (reparamCycle_top_eq_iff Ω P hN).2 h
  have hp : (reparamCycle Ω P).side₁.nodes.length = Ω.side₁.nodes.length :=
    reparamSide₁_nodes_length Ω P
  rw [Net.Cycle.size_of_top_eq Ω h] at hm
  split_ifs with h1 h2
  · rw [nc_edgeLen_of_lt _ (by omega), ← sideEdges_eq, reparam_sideEdges _ _ (by omega)]
  · subst h2
    have := nc_edgeLen_of_eq_p (reparamCycle Ω P) h₂
    rw [hp] at this
    rw [this, ← sideEdges_eq, reparam_sideEdges _ _ (by omega), reparam_sideEdges _ _ (by omega)]
  · rw [nc_edgeLen_of_eq_of_gt _ h₂ (by omega), ← sideEdges_eq, reparam_sideEdges _ _ (by omega)]

omit [DecidableEq X] in
/-- The edges of `Ω` itself, the top node not at the root. -/
theorem edgeLen_of_ne (h : Ω.top ≠ N) (m : ℕ) : Ω.edgeLen m = (sideEdges Ω).getD m 0 :=
  nc_edgeLen_of_ne Ω h m

omit [DecidableEq X] in
/-- The edges of `Ω` itself, the top node at the root. -/
theorem edgeLen_of_eq (h : Ω.top = N) (m : ℕ) :
    Ω.edgeLen m =
      if m < Ω.side₁.nodes.length then (sideEdges Ω).getD m 0
      else if m = Ω.side₁.nodes.length then
        (sideEdges Ω).getD Ω.side₁.nodes.length 0 + (sideEdges Ω).getD (Ω.side₁.nodes.length + 1) 0
      else (sideEdges Ω).getD (m + 1) 0 := by
  split_ifs with h1 h2
  · exact nc_edgeLen_of_lt Ω h1
  · subst h2; exact nc_edgeLen_of_eq_p Ω h
  · exact nc_edgeLen_of_eq_of_gt Ω h (by omega)

omit [DecidableEq X] in
theorem sideEdges_length :
    (sideEdges Ω).length = Ω.side₁.nodes.length + Ω.side₂.nodes.length + 2 := ncE_length Ω

/-- The edges of the sides of a cycle under A1: hybrid edges nonnegative, the others positive. -/
theorem Side.edgesA1_nodes {Y : Type u} :
    ∀ {S : PSide Y}, Side.EdgesA1 S → (∀ n ∈ S.nodes, 0 < n.1 ∧ 0 < n.2.1) ∧ 0 ≤ S.hybLen
  | .hyb ℓ, h => ⟨by simp [Phylogenetics.Side.nodes], h⟩
  | .node ℓ b M S, h => by
    obtain ⟨h1, h2⟩ := Side.edgesA1_nodes h.2.2.2
    refine ⟨?_, h2⟩
    intro n hn
    simp only [Phylogenetics.Side.nodes, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact ⟨h.1, h.2.1⟩
    · exact h1 n hn

/-- The edges of the sides of a cycle with positive edge lengths. -/
theorem Side.edgesPos_nodes {Y : Type u} :
    ∀ {S : PSide Y}, Side.EdgesPos S → (∀ n ∈ S.nodes, 0 < n.1 ∧ 0 < n.2.1) ∧ 0 < S.hybLen
  | .hyb ℓ, h => ⟨by simp [Phylogenetics.Side.nodes], h⟩
  | .node ℓ b M S, h => by
    obtain ⟨h1, h2⟩ := Side.edgesPos_nodes h.2.2.2
    refine ⟨?_, h2⟩
    intro n hn
    simp only [Phylogenetics.Side.nodes, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact ⟨h.1, h.2.1⟩
    · exact h1 n hn

omit [DecidableEq X] in
/-- Under A1, the edges of the sides of a cycle: the hybrid edges (the first and the last)
nonnegative, the others positive. -/
theorem sideEdges_of_edgesA1 (h : Net.EdgesA1 Ω.top) (e : ℕ)
    (he : e < Ω.side₁.nodes.length + Ω.side₂.nodes.length + 2) :
    0 ≤ (sideEdges Ω).getD e 0 ∧
      (1 ≤ e → e ≤ Ω.side₁.nodes.length + Ω.side₂.nodes.length → 0 < (sideEdges Ω).getD e 0) := by
  obtain ⟨-, h₁, h₂, -⟩ := h
  obtain ⟨n₁, k₁⟩ := Side.edgesA1_nodes h₁
  obtain ⟨n₂, k₂⟩ := Side.edgesA1_nodes h₂
  rw [sideEdges_eq]
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · rw [ncE_zero]; exact ⟨k₁, fun h => absurd h (by omega)⟩
  by_cases h1 : e ≤ Ω.side₁.nodes.length
  · obtain ⟨i, rfl⟩ : ∃ i, e = i + 1 := ⟨e - 1, by omega⟩
    rw [ncE_side₁ _ (by omega)]
    have hmem : Ω.side₁.nodes.reverse[i]'(by simp; omega) ∈ Ω.side₁.nodes.reverse :=
      List.getElem_mem _
    have := (n₁ _ (List.mem_reverse.1 hmem)).1
    exact ⟨this.le, fun _ _ => this⟩
  by_cases h2 : e ≤ Ω.side₁.nodes.length + Ω.side₂.nodes.length
  · obtain ⟨j, rfl⟩ : ∃ j, e = Ω.side₁.nodes.length + 1 + j :=
      ⟨e - Ω.side₁.nodes.length - 1, by omega⟩
    rw [ncE_side₂ _ (by omega)]
    have hmem : Ω.side₂.nodes[j]'(by omega) ∈ Ω.side₂.nodes := List.getElem_mem _
    have := (n₂ _ hmem).1
    exact ⟨this.le, fun _ _ => this⟩
  · have he' : e = Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1 := by omega
    rw [he', ncE_last]
    exact ⟨k₂, fun _ h => absurd h (by omega)⟩

omit [DecidableEq X] in
/-- With positive edge lengths, the edges of the sides of a cycle are positive. -/
theorem sideEdges_of_edgesPos (h : Net.EdgesPos Ω.top) (e : ℕ)
    (he : e < Ω.side₁.nodes.length + Ω.side₂.nodes.length + 2) :
    0 < (sideEdges Ω).getD e 0 := by
  obtain ⟨-, h₁, h₂, -⟩ := h
  obtain ⟨n₁, k₁⟩ := Side.edgesPos_nodes h₁
  obtain ⟨n₂, k₂⟩ := Side.edgesPos_nodes h₂
  rw [sideEdges_eq]
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · rw [ncE_zero]; exact k₁
  by_cases h1 : e ≤ Ω.side₁.nodes.length
  · obtain ⟨i, rfl⟩ : ∃ i, e = i + 1 := ⟨e - 1, by omega⟩
    rw [ncE_side₁ _ (by omega)]
    have hmem : Ω.side₁.nodes.reverse[i]'(by simp; omega) ∈ Ω.side₁.nodes.reverse :=
      List.getElem_mem _
    exact (n₁ _ (List.mem_reverse.1 hmem)).1
  by_cases h2 : e ≤ Ω.side₁.nodes.length + Ω.side₂.nodes.length
  · obtain ⟨j, rfl⟩ : ∃ j, e = Ω.side₁.nodes.length + 1 + j :=
      ⟨e - Ω.side₁.nodes.length - 1, by omega⟩
    rw [ncE_side₂ _ (by omega)]
    have hmem : Ω.side₂.nodes[j]'(by omega) ∈ Ω.side₂.nodes := List.getElem_mem _
    exact (n₂ _ hmem).1
  · have he' : e = Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1 := by omega
    rw [he', ncE_last]
    exact k₂

/-! ### The subnetworks attached to the new cycle -/

omit [DecidableEq X] in
/-- The subnetwork hanging from the node `j` of `side₁` (from the top) is at position `p - j`. -/
theorem cyclePendants_side₁_node {p j : ℕ} (hp : Ω.side₁.nodes.length = p) (hj : j < p) :
    (cyclePendants Ω).getD (p - j) none =
      some ((Ω.side₁.nodes[j]'(by omega)).2.1, (Ω.side₁.nodes[j]'(by omega)).2.2) := by
  subst hp
  obtain ⟨k, hk⟩ : ∃ k, Ω.side₁.nodes.length - j = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
    (by omega)).symm⟩
  rw [hk, cyclePendants_side₁ Ω (by omega)]
  have : Ω.side₁.nodes.reverse[k]'(by simp; omega) = Ω.side₁.nodes[j] := by
    rw [List.getElem_reverse]
    congr 1
    omega
  rw [this]

/-- The subnetwork hanging from the node `j` of `side₂` (from the top) is at position
`d - (q - j)`. -/
theorem cyclePendants_side₂_node {d q j : ℕ} (hd : Ω.size = d) (hq : Ω.side₂.nodes.length = q)
    (hj : j < q) :
    (cyclePendants Ω).getD (d - (q - j)) none =
      some ((Ω.side₂.nodes[j]'(by omega)).2.1, (Ω.side₂.nodes[j]'(by omega)).2.2) := by
  subst hd hq
  have h := cyclePendants_side₂ Ω (i := Ω.side₂.nodes.length - 1 - j) (by omega)
  rw [show Ω.side₂.nodes.length - 1 - j + 1 = Ω.side₂.nodes.length - j by omega] at h
  rw [h]
  have : Ω.side₂.nodes.reverse[Ω.side₂.nodes.length - 1 - j]'(by simp; omega) =
      Ω.side₂.nodes[j] := by
    rw [List.getElem_reverse]
    congr 1
    omega
  rw [this]

/-- **The subnetworks attached to the new cycle** are those of `Ω`, with the pendant edge at
position `i` lengthened by `-log (lam i)`. -/
theorem reparam_cyclePendants (hN : N.leaves.Nodup) (i : ℕ) :
    (cyclePendants (reparamCycle Ω P)).getD i none =
      ((cyclePendants Ω).getD i none).map fun bm => (bm.1 - Real.log (P.lam i), bm.2) := by
  set p := Ω.side₁.nodes.length with hpdef
  set q := Ω.side₂.nodes.length with hqdef
  have hp : (reparamCycle Ω P).side₁.nodes.length = p := reparamSide₁_nodes_length Ω P
  have hq : (reparamCycle Ω P).side₂.nodes.length = q := reparamSide₂_nodes_length Ω P
  have hs : (reparamCycle Ω P).size = Ω.size := reparamCycle_size Ω P hN
  have hsz : Ω.size = p + q + 1 ∨ (Ω.top ≠ N ∧ Ω.size = p + q + 2) := by
    by_cases h : Ω.top = N
    · exact Or.inl (Net.Cycle.size_of_top_eq Ω h)
    · exact Or.inr ⟨h, Net.Cycle.size_of_top_ne Ω h⟩
  -- position `0`
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [cyclePendants_zero, cyclePendants_zero]
    rfl
  -- positions of `side₁`
  by_cases h1 : i ≤ p
  · obtain ⟨j, hj, rfl⟩ : ∃ j < p, i = p - j := ⟨p - i, by omega, by omega⟩
    rw [cyclePendants_side₁_node (reparamCycle Ω P) hp hj, cyclePendants_side₁_node Ω rfl hj]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    simp [reparamCycle, reparamSide₁, Side.relen_nodes, List.getElem_mapIdx, hpdef]
  -- beyond the cycle
  by_cases h3 : Ω.size ≤ i
  · rw [List.getD_eq_default _ _ (by rw [cyclePendants_length, hs]; exact h3),
      List.getD_eq_default _ _ (by rw [cyclePendants_length]; exact h3)]
    rfl
  -- the component of the root
  by_cases h2 : Ω.top ≠ N ∧ i = p + 1
  · obtain ⟨hne, rfl⟩ := h2
    have hne₂ : (reparamCycle Ω P).top ≠ reparamNet Ω P :=
      fun h => hne ((reparamCycle_top_eq_iff Ω P hN).1 h)
    have e₂ := cyclePendants_root (reparamCycle Ω P) hne₂
    rw [hp] at e₂
    rw [e₂, cyclePendants_root Ω hne]
    rfl
  -- positions of `side₂`
  obtain ⟨j, hj, rfl⟩ : ∃ j < q, i = Ω.size - (q - j) := by
    rcases hsz with hsz | ⟨hne, hsz⟩
    · exact ⟨i + q - Ω.size, by omega, by omega⟩
    · have : i ≠ p + 1 := fun h => h2 ⟨hne, h⟩
      exact ⟨i + q - Ω.size, by omega, by omega⟩
  rw [cyclePendants_side₂_node (reparamCycle Ω P) hs hq hj, cyclePendants_side₂_node Ω rfl rfl hj]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
  simp [reparamCycle, reparamSide₂, Side.relen_nodes, List.getElem_mapIdx, hqdef]

/-! ### The parameters of A1 on the new network -/

/-- The cycles of the new network: the new cycle, or cycles of `N` with the same inheritance
probability. -/
theorem reparam_cycle_mem_subnets {γ ℓ : ℝ} {S₁ S₂ : PSide X} {B : PNet X}
    (h : Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ (reparamNet Ω P).subnets) :
    Phylogenetics.Net.cycle γ S₁ S₂ ℓ B = reparamTop Ω P ∨
      ∃ S₁' S₂' ℓ' B', Phylogenetics.Net.cycle γ S₁' S₂' ℓ' B' ∈ N.subnets := by
  rcases Net.mem_subnets_bind _ _ h with ⟨a, ha, hM⟩ | ⟨M₀, hM₀, hM, hl⟩
  · cases a with
    | none =>
      simp only [Option.elim, reparamTop, Phylogenetics.Net.subnets, List.mem_cons,
        List.mem_append, reparamSide₁, reparamSide₂, Side.relen_subnets] at hM
      rcases hM with hM | hM
      · exact Or.inl hM
      · refine Or.inr ⟨S₁, S₂, ℓ, B, Net.mem_subnets_trans Ω.mem ?_⟩
        simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append]
        exact Or.inr hM
    | some x => simp [Option.elim, Phylogenetics.Net.subnets] at hM
  · cases M₀ with
    | leaf a => exact absurd rfl (hl a)
    | tree => simp [Phylogenetics.Net.bind] at hM
    | cycle γ₀ T₁ T₂ ℓ₀ B₀ =>
      simp only [Phylogenetics.Net.bind, Phylogenetics.Net.cycle.injEq] at hM
      obtain ⟨rfl, -⟩ := hM
      obtain ⟨S₁', S₂', ℓ', B', h'⟩ := Net.cycle_mem_subnets_stretch hM₀
      refine Or.inr ⟨S₁'.bind fun o => o.elim Ω.top .leaf, S₂'.bind fun o => o.elim Ω.top .leaf,
        ℓ', B'.bind fun o => o.elim Ω.top .leaf, ?_⟩
      have := Net.bind_mem_subnets_bind (fun o => o.elim Ω.top .leaf) _ h'
      rwa [Net.bind_punch] at this

/-- **The edge lengths of A1 on the new network**: if the new edges of the sides are positive (the
hybrid edges nonnegative), the pendant edges stay positive and, for the component of the root, the
edge above the top node too. -/
theorem reparam_edgesA1 (hA : Net.EdgesA1 N)
    (hedge : 0 ≤ P.edge 0 ∧
      0 ≤ P.edge (Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1) ∧
      ∀ e, 1 ≤ e → e ≤ Ω.side₁.nodes.length + Ω.side₂.nodes.length → 0 < P.edge e)
    (hpend : ∀ i b M, (cyclePendants Ω).getD i none = some (b, M) → 0 < b - Real.log (P.lam i))
    (hhole : Ω.top ≠ N → ∀ ℓ ∈ Net.holeLens (Net.punch Ω.top N),
      0 < ℓ - Real.log (P.lam (Ω.side₁.nodes.length + 1))) :
    Net.EdgesA1 (reparamNet Ω P) := by
  have hNK := (Net.edgesA1_bind (fun o => o.elim Ω.top .leaf) (Net.punch Ω.top N)).1
    (by rw [Net.bind_punch]; exact hA)
  have htop : Net.EdgesA1 Ω.top := hNK.2 none (Net.none_mem_leaves_punch Ω.top N Ω.mem)
  obtain ⟨-, hS₁, hS₂, hB⟩ := htop
  rw [reparamNet, Net.edgesA1_bind]
  refine ⟨?_, fun a _ => ?_⟩
  · by_cases ht : Ω.top = N
    · rw [reparamContext, Net.punch_eq_hole_iff.2 ht.symm]
      trivial
    · exact Net.edgesA1_stretch hNK.1 fun ℓ hℓ => by
        rw [← sub_eq_add_neg]; exact hhole ht ℓ hℓ
  cases a with
  | some x => trivial
  | none =>
    refine ⟨?_, ?_, ?_, hB⟩
    · exact hpend 0 _ _ (cyclePendants_zero Ω)
    · refine Side.edgesA1_relen _ _ _ _ hS₁ (fun j hj => ⟨hedge.2.2 _ (by omega) (by omega),
        hpend _ _ _ (cyclePendants_side₁_node Ω rfl hj)⟩) hedge.1
    · refine Side.edgesA1_relen _ _ _ _ hS₂ (fun j hj => ⟨hedge.2.2 _ (by omega) (by omega),
        hpend _ _ _ (cyclePendants_side₂_node Ω rfl rfl hj)⟩) hedge.2.1

/-- **A1 on the new network.** -/
theorem reparam_A1 (hA : A1 N) (hγ : 0 < P.γ ∧ P.γ < 1)
    (hedge : 0 ≤ P.edge 0 ∧
      0 ≤ P.edge (Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1) ∧
      ∀ e, 1 ≤ e → e ≤ Ω.side₁.nodes.length + Ω.side₂.nodes.length → 0 < P.edge e)
    (hpend : ∀ i b M, (cyclePendants Ω).getD i none = some (b, M) → 0 < b - Real.log (P.lam i))
    (hhole : Ω.top ≠ N → ∀ ℓ ∈ Net.holeLens (Net.punch Ω.top N),
      0 < ℓ - Real.log (P.lam (Ω.side₁.nodes.length + 1))) :
    A1 (reparamNet Ω P) := by
  obtain ⟨hN, hR, hE, hC⟩ := hA
  refine ⟨by rw [reparamNet_leaves]; exact hN, noRootTwoCycle_of_sameShape
    (sameShape_reparamNet Ω P) hR, reparam_edgesA1 Ω P hE hedge hpend hhole,
    fun γ S₁ S₂ ℓ B h => ?_⟩
  rcases reparam_cycle_mem_subnets Ω P h with h' | ⟨S₁', S₂', ℓ', B', h'⟩
  · simp only [reparamTop, Phylogenetics.Net.cycle.injEq] at h'
    rw [h'.1]
    exact hγ
  · exact hC _ _ _ _ _ h'

/-- **The parameters of `N'` on the new network**, for an inheritance probability `0` or `1`. -/
theorem reparam_A1Without (hA : A1 N) (hγ : P.γ = 0 ∨ P.γ = 1)
    (hedge : 0 ≤ P.edge 0 ∧
      0 ≤ P.edge (Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1) ∧
      ∀ e, 1 ≤ e → e ≤ Ω.side₁.nodes.length + Ω.side₂.nodes.length → 0 < P.edge e)
    (hpend : ∀ i b M, (cyclePendants Ω).getD i none = some (b, M) → 0 < b - Real.log (P.lam i))
    (hhole : Ω.top ≠ N → ∀ ℓ ∈ Net.holeLens (Net.punch Ω.top N),
      0 < ℓ - Real.log (P.lam (Ω.side₁.nodes.length + 1))) :
    A1Without (reparamNet Ω P) (reparamCycle Ω P) := by
  obtain ⟨hN, hR, hE, hC⟩ := hA
  refine ⟨by rw [reparamNet_leaves]; exact hN, noRootTwoCycle_of_sameShape
    (sameShape_reparamNet Ω P) hR, reparam_edgesA1 Ω P hE hedge hpend hhole, hγ,
    fun γ S₁ S₂ ℓ B h hne => ?_⟩
  rcases reparam_cycle_mem_subnets Ω P h with h' | ⟨S₁', S₂', ℓ', B', h'⟩
  · exact absurd h' hne
  · exact hC _ _ _ _ _ h'

end Reparam

end Snaq
