module

public import Snaq.Components.Defs
import all Phylogenetics.NMSC.Level1.Context

/-! # The context of a subnetwork

`Snaq.Net.punch C N` replaces the subnetwork `C` of `N` by a leaf `none`; substituting `C` back
gives `N` (`Snaq.Net.bind_punch`), and the leaf `none` occurs in the context when `C` is a
subnetwork of `N` (`Snaq.Net.none_mem_leaves_punch`). The network coalescent on `N` is then the
coalescent on the context, with the forest at the root of `C` arriving at `none`
(`Snaq.forestDist_eq_punch`).

`Snaq.quartetCF_eq_punch_leaf_of_mem`: if at most one of four distinct taxa of `N` lies in `C`, the
quartet CF is that of the network in which `C` is replaced by a leaf, labelled by that taxon if
there is one (by a label that is not a taxon of `N` otherwise). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

universe u

local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side

variable {X : Type u}

mutual
/-- Substituting `C` for the leaf `none` of its context gives the network back. -/
theorem Net.bind_punch (C : PNet X) :
    ∀ N : PNet X, (Net.punch C N).bind (fun o => o.elim C .leaf) = N
  | .leaf x => by
      simp only [Net.punch]
      split_ifs with h
      · exact h.symm
      · rfl
  | .tree ℓ₁ N₁ ℓ₂ N₂ => by
      simp only [Net.punch]
      split_ifs with h
      · exact h.symm
      · simp only [Phylogenetics.Net.bind, Net.bind_punch C N₁, Net.bind_punch C N₂]
  | .cycle γ S₁ S₂ ℓ N => by
      simp only [Net.punch]
      split_ifs with h
      · exact h.symm
      · simp only [Phylogenetics.Net.bind, Side.bind_punch C S₁, Side.bind_punch C S₂,
          Net.bind_punch C N]

/-- The same along a side. -/
theorem Side.bind_punch (C : PNet X) :
    ∀ S : PSide X, (Side.punch C S).bind (fun o => o.elim C .leaf) = S
  | .hyb ℓ => rfl
  | .node ℓ b N S => by
      simp only [Side.punch, Phylogenetics.Side.bind, Net.bind_punch C N, Side.bind_punch C S]
end

mutual
/-- The leaf `none` occurs in the context of a subnetwork. -/
theorem Net.none_mem_leaves_punch (C : PNet X) :
    ∀ N : PNet X, C ∈ N.subnets → none ∈ (Net.punch C N).leaves
  | .leaf x, h => by
      simp only [Phylogenetics.Net.subnets, List.mem_singleton] at h
      simp [Net.punch, h, Phylogenetics.Net.leaves]
  | .tree ℓ₁ N₁ ℓ₂ N₂, h => by
      simp only [Net.punch]
      split_ifs with hC
      · simp [Phylogenetics.Net.leaves]
      · simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
        rcases h with h | h | h
        · exact absurd h.symm hC
        · simp [Phylogenetics.Net.leaves, Net.none_mem_leaves_punch C N₁ h]
        · simp [Phylogenetics.Net.leaves, Net.none_mem_leaves_punch C N₂ h]
  | .cycle γ S₁ S₂ ℓ N, h => by
      simp only [Net.punch]
      split_ifs with hC
      · simp [Phylogenetics.Net.leaves]
      · simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append] at h
        rcases h with h | (h | h) | h
        · exact absurd h.symm hC
        · simp [Phylogenetics.Net.leaves, Side.none_mem_leaves_punch C S₁ h]
        · simp [Phylogenetics.Net.leaves, Side.none_mem_leaves_punch C S₂ h]
        · simp [Phylogenetics.Net.leaves, Net.none_mem_leaves_punch C N h]

/-- The same along a side. -/
theorem Side.none_mem_leaves_punch (C : PNet X) :
    ∀ S : PSide X, C ∈ S.subnets → none ∈ (Side.punch C S).leaves
  | .hyb ℓ, h => by simp [Phylogenetics.Side.subnets] at h
  | .node ℓ b N S, h => by
      simp only [Phylogenetics.Side.subnets, List.mem_append] at h
      rcases h with h | h
      · simp [Side.punch, Phylogenetics.Side.leaves, Net.none_mem_leaves_punch C N h]
      · simp [Side.punch, Phylogenetics.Side.leaves, Side.none_mem_leaves_punch C S h]
end

variable [DecidableEq X]

/-- The coalescent on `N` is the coalescent on the context of `C`, with the forest at the root of
`C` arriving at the leaf `none`. -/
theorem forestDist_eq_punch {L : Type*} [Fintype L] [DecidableEq L] (N C : PNet X)
    (s : L → X) :
    N.forestDist s =
      (Net.punch C N).forestDistOf fun o => o.elim (C.forestDist s) (sampledInput s) := by
  conv_lhs => rw [← Net.bind_punch C N]
  rw [Phylogenetics.Net.forestDist_eq, Phylogenetics.Net.forestDistOf_bind]
  congr 1
  funext o
  cases o with
  | none => exact (Phylogenetics.Net.forestDist_eq s C).symm
  | some z => rfl

/-- The four lineages `![x 0, x 1, x 2, x 3]` are `x`. -/
theorem vec_four_eq {α : Type*} (x : Fin 4 → α) : ![x 0, x 1, x 2, x 3] = x := by
  funext i
  fin_cases i <;> rfl

/-- **Three taxa above a subnetwork**, with the four taxa among the taxa of `N`. If at most one of
four distinct taxa of `N` lies in the subnetwork `C` of `N`, their quartet CF is that of the
network in which `C` is replaced by a single leaf, labelled by that taxon if there is one. -/
theorem quartetCF_eq_punch_leaf_of_mem (N : PNet X) (C : PNet X) (x : Fin 4 → X)
    (hx : Function.Injective x) (hxN : ∀ l, x l ∈ N.taxa) (y : X)
    (hy : ∀ l, x l ∈ C.taxa → x l = y) (hyN : y ∉ N.taxa ∨ y ∈ C.taxa) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) =
      ((Net.punch C N).bind fun o => o.elim (.leaf y) .leaf).quartetCF (x 0) (x 1) (x 2)
        (x 3) := by
  -- the lineages sampled from `C` are those sampled from `y`
  have hiff : ∀ l, x l ∈ C.taxa ↔ x l = y := by
    intro l
    refine ⟨hy l, fun h => ?_⟩
    rcases hyN with h' | h'
    · exact absurd (h ▸ hxN l) h'
    · exact h ▸ h'
  have hC1 : #(univ.filter fun l => x l ∈ C.taxa) ≤ 1 :=
    card_le_one.2 fun a ha b hb => hx (((hiff a).1 (mem_filter.1 ha).2).trans
      ((hiff b).1 (mem_filter.1 hb).2).symm)
  have hC : C.forestDist x = (Phylogenetics.Net.leaf y).forestDist x := by
    rw [Phylogenetics.Net.forestDist_of_card_le_one C x hC1]
    funext G
    simp only [Phylogenetics.Net.forestDist, Phylogenetics.Net.sampledForest, sampledAt,
      Pi.single_apply]
    congr 2
    ext l
    simp [hiff]
  have hN' : ((Net.punch C N).bind fun o => o.elim (.leaf y) .leaf).forestDist x =
      N.forestDist x := by
    rw [forestDist_eq_punch N C x, hC, Phylogenetics.Net.forestDist_eq,
      Phylogenetics.Net.forestDistOf_bind]
    congr 1
    funext o
    cases o with
    | none => exact (Phylogenetics.Net.forestDist_eq x _).symm
    | some z => rfl
  unfold Phylogenetics.Net.quartetCF Phylogenetics.Net.geneTreeDist
  rw [vec_four_eq, hN']

end Snaq
