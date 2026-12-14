module

public import Snaq.Quartets.Displayed
public import Snaq.Quartets.Relabel

/-! # The network induced on a subset of the taxa (S1 Text, §2.1)

S1 Text computes the quartet CFs of a network on five taxa from the formulas of §1.1: the CFs of
four taxa are those of the 4-taxon network that the network induces on them. This module proves
that step on the network terms of `Phylogenetics`.

* **Removing a leaf.** `removeNet x N` is the network `N` with the leaf `x` removed, as a planted
  network `(e, M)` (the network `M` with an edge of length `e` above its root) or nothing. The
  nodes of degree two that the removal leaves are suppressed, their two edges merged: the parent of
  the leaf, a node of a side whose pendant subnetwork is removed (`removeSide`), and the root. A
  cycle whose hybrid node has nothing below becomes the tree of its two sides, its hybrid edges
  deleted (`Snaq.prune`).
* **The forest at the root does not change** (`forestDist_removeNet`): if no lineage is sampled
  from `x`, the forest at the root of `N` is that at the top of the planted network
  `removeNet x N`. Along an edge, Kingman's coalescent leaves the empty forest empty
  (`Snaq.single_empty_vecMul`), the empty forest joins another one without changing it
  (`Phylogenetics.forestUnion_single_empty`), and consecutive edges merge
  (`Phylogenetics.kingmanTransition_add_vecMul`). The quartet CFs of four taxa other than `x` are
  therefore those of the induced network (`quartetCF_induced`).
* **The same network, written otherwise** (`NetEq`): two terms that differ by the order of the
  children of tree nodes, by the order of the two sides of a cycle (with `γ` and `1 - γ`
  exchanged) and by the way their edge lengths are written have the same forest at the root
  (`netEq_forestDist`), hence the same quartet CFs (`NetEq.quartetCF_eq`). The tactic `net_eq`
  proves it for explicit terms.
* **The induced network is a network of S1 Text** (`quartetCF_of_induced`): if the induced network
  is a 4-taxon network `M` with its taxa relabelled by `σ`, the quartet CFs of the network are
  those of `M` (`Snaq.Net.quartetCF_relabel`). From the three CFs of `M` for the taxa `0, 1, 2, 3`,
  `quartetCF_eq_cf3` gives those of every ordering of the four taxa, and
  `quartetCF_of_induced_cf3` combines the two steps. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

universe u v

/- The names of the Challenge's definitions in the namespace `Snaq` hide those of `Phylogenetics`;
this module works with the latter. -/
local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side
local notation "kT" => Phylogenetics.kingmanTransition
local notation "fUnion" => Phylogenetics.forestUnion

/-! ### Removing a leaf -/

section Remove

variable {X : Type u}

/-- The side `S` with the edge at its top, below the top node of the cycle, lengthened by `ℓ`: the
node above that edge has lost its pendant subnetwork and is suppressed. -/
def extendSide (ℓ : ℝ) : PSide X → PSide X
  | .hyb h => .hyb (h + ℓ)
  | .node e b N S => .node (e + ℓ) b N S

/-- A planted network, or nothing, with an edge of length `ℓ` added above it. -/
def plantEdge (ℓ : ℝ) : Option (ℝ × PNet X) → Option (ℝ × PNet X)
  | none => none
  | some P => some (P.1 + ℓ, P.2)

/-- Two planted networks, or nothing, joined at a new root. If one of them is nothing, the root
has degree two and is suppressed: the other one is the result. -/
def joinOpt : Option (ℝ × PNet X) → Option (ℝ × PNet X) → Option (ℝ × PNet X)
  | none, O => O
  | some P, none => some P
  | some P, some Q => some (0, .tree P.1 P.2 Q.1 Q.2)

/-- A node of a side, with an edge of length `ℓ` above it and a pendant edge of length `b` to the
planted network `O`, above the rest `S` of the side. If `O` is nothing, the node is suppressed. -/
def sideJoin (ℓ b : ℝ) : Option (ℝ × PNet X) → PSide X → PSide X
  | none, S => extendSide ℓ S
  | some P, S => .node ℓ (P.1 + b) P.2 S

/-- The top node of a cycle with the sides `S₁`, `S₂`, whose hybrid node has a child edge of length
`ℓ` to the planted network `O`. If `O` is nothing, the hybrid edges are deleted and the cycle is
the tree of its two sides. -/
def cycleJoin (γ : ℝ) (S₁ S₂ : PSide X) (ℓ : ℝ) : Option (ℝ × PNet X) → Option (ℝ × PNet X)
  | none => joinOpt (prune S₁) (prune S₂)
  | some P => some (0, .cycle γ S₁ S₂ (P.1 + ℓ) P.2)

variable [DecidableEq X]

mutual
/-- **The network `N` with the leaf `x` removed**, as a planted network, or nothing if every leaf
of `N` is `x`. The nodes of degree two left by the removal are suppressed, their edges merged. -/
def removeNet (x : X) : PNet X → Option (ℝ × PNet X)
  | .leaf y => if y = x then none else some (0, .leaf y)
  | .tree ℓ₁ N₁ ℓ₂ N₂ => joinOpt (plantEdge ℓ₁ (removeNet x N₁)) (plantEdge ℓ₂ (removeNet x N₂))
  | .cycle γ S₁ S₂ ℓ N => cycleJoin γ (removeSide x S₁) (removeSide x S₂) ℓ (removeNet x N)

/-- The side `S` with the leaf `x` removed from the subnetworks hanging from it. -/
def removeSide (x : X) : PSide X → PSide X
  | .hyb ℓ => .hyb ℓ
  | .node ℓ b N S => sideJoin ℓ b (removeNet x N) (removeSide x S)
end

/-- **The network induced by `N` on its taxa other than `x`**: `removeNet x N` without the edge
above its root (`N` itself if every leaf of `N` is `x`). -/
def induced (x : X) (N : PNet X) : PNet X :=
  match removeNet x N with
  | some P => P.2
  | none => N

end Remove

section Dist

variable {X : Type u} [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L] (s : L → X)

/-- A side lengthened at its top: the forest at its top goes on along the added length. -/
theorem forestDist_extendSide (ℓ : ℝ) :
    ∀ (S : PSide X) (F : Finset (Finset L)),
      (extendSide ℓ S).forestDist s F = S.forestDist s F ᵥ* kT ℓ
  | .hyb h, F => by
      simp only [extendSide, Phylogenetics.Side.forestDist]
      rw [kingmanTransition_add]
      rfl
  | .node e b N S, F => by
      simp only [extendSide, Phylogenetics.Side.forestDist, kingmanTransition_add_vecMul]

/-- An edge added above a planted network: the forest at its top goes on along the edge. -/
theorem pdistOpt_plantEdge (ℓ : ℝ) :
    ∀ O : Option (ℝ × PNet X), pdistOpt s (plantEdge ℓ O) = pdistOpt s O ᵥ* kT ℓ
  | none => (single_empty_vecMul ℓ).symm
  | some P => by
      simp only [plantEdge, pdistOpt, pdist, kingmanTransition_add_vecMul]

/-- Two planted networks joined at a new root: the union of their independent forests. -/
theorem pdistOpt_joinOpt :
    ∀ O₁ O₂ : Option (ℝ × PNet X),
      pdistOpt s (joinOpt O₁ O₂) = fUnion (pdistOpt s O₁) (pdistOpt s O₂)
  | none, O => (forestUnion_single_empty_left _).symm
  | some P, none => (forestUnion_single_empty _).symm
  | some P, some Q => by
      simp only [joinOpt, pdistOpt, pdist, kingmanTransition_zero, vecMul_one,
        Phylogenetics.Net.forestDist]

/-- A taxon from which no lineage is sampled holds the empty forest. -/
theorem sampledAt_eq_empty {x : X} (hx : ∀ l, s l ≠ x) : Phylogenetics.sampledAt s x = ∅ := by
  rw [Phylogenetics.sampledAt, image_eq_empty, filter_eq_empty_iff]
  exact fun l _ => hx l

mutual
/-- **Removing a leaf without lineage does not change the forest at the root.** -/
theorem forestDist_removeNet {x : X} (hx : ∀ l, s l ≠ x) :
    ∀ N : PNet X, N.forestDist s = pdistOpt s (removeNet x N)
  | .leaf y => by
      by_cases h : y = x
      · subst h
        funext G
        simp only [removeNet, ite_true, pdistOpt, Phylogenetics.Net.forestDist,
          sampledAt_eq_empty s hx, Pi.single_apply]
      · simp only [removeNet, h, ite_false, pdistOpt, pdist, kingmanTransition_zero, vecMul_one]
  | .tree ℓ₁ N₁ ℓ₂ N₂ => by
      simp only [removeNet, pdistOpt_joinOpt, pdistOpt_plantEdge, Phylogenetics.Net.forestDist,
        ← forestDist_removeNet hx N₁, ← forestDist_removeNet hx N₂]
  | .cycle γ S₁ S₂ ℓ N => by
      have h₁ := forestDist_removeSide hx S₁
      have h₂ := forestDist_removeSide hx S₂
      have hN := forestDist_removeNet hx N
      simp only [removeNet]
      cases hO : removeNet x N with
      | none =>
          rw [hO] at hN
          have hkT : N.forestDist s ᵥ* kT ℓ = Pi.single ∅ 1 := by
            rw [hN]
            exact single_empty_vecMul ℓ
          rw [Net.forestDist_cycle_of_single s γ ℓ S₁ S₂ N ∅ (Or.inl rfl) hkT, ← add_smul,
            add_sub_cancel, one_smul, cycleJoin, pdistOpt_joinOpt, h₁, h₂,
            forestDist_empty_eq_prune, forestDist_empty_eq_prune]
      | some P =>
          rw [hO] at hN
          funext G
          simp only [cycleJoin, pdistOpt, pdist, kingmanTransition_zero, vecMul_one,
            Phylogenetics.Net.forestDist, h₁, h₂, hN, kingmanTransition_add_vecMul]

/-- Removing a leaf without lineage from the subnetworks of a side does not change the forest
arriving at the top of the side. -/
theorem forestDist_removeSide {x : X} (hx : ∀ l, s l ≠ x) :
    ∀ S : PSide X, S.forestDist s = (removeSide x S).forestDist s
  | .hyb ℓ => rfl
  | .node ℓ b N S => by
      have hS := forestDist_removeSide hx S
      have hN := forestDist_removeNet hx N
      simp only [removeSide]
      funext F
      cases hO : removeNet x N with
      | none =>
          rw [hO] at hN
          simp only [sideJoin, Phylogenetics.Side.forestDist, hN, pdistOpt, single_empty_vecMul,
            forestUnion_single_empty, forestDist_extendSide, hS]
      | some P =>
          rw [hO] at hN
          simp only [sideJoin, Phylogenetics.Side.forestDist, hN, pdistOpt, pdist, hS,
            kingmanTransition_add_vecMul]
end

end Dist

/-! ### Quartet CFs of the induced network -/

section CF

variable {X : Type u} [DecidableEq X]

/-- **The quartet CFs of four taxa are those of the network induced on them**, when the induced
network has distinct leaves. -/
theorem quartetCF_induced {N : PNet X} {x a b c e : X} (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x)
    (he : e ≠ x) (h : (removeNet x N).isSome) (hnd : (induced x N).leaves.Nodup) :
    N.quartetCF a b c e = (induced x N).quartetCF a b c e := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h
  have hx : ∀ l : Fin 4, (![a, b, c, e] : Fin 4 → X) l ≠ x := by
    intro l
    fin_cases l
    exacts [ha, hb, hc, he]
  simp only [induced, hP] at hnd ⊢
  rw [quartetCF_eq_cfOf, forestDist_removeNet _ hx N, hP, pdistOpt_some, cfOf_pdist _ hnd]

end CF

/-! ### The same network, written otherwise -/

section Eq

variable {X : Type u}

mutual
/-- `NetEq N M`: the terms `N` and `M` describe the same rooted network, up to the order of the
children of the tree nodes, the order of the two sides of a cycle (`γ` becoming `1 - γ`), and the
way their edge lengths are written. -/
def NetEq : PNet X → PNet X → Prop
  | .leaf x, .leaf y => x = y
  | .tree ℓ₁ N₁ ℓ₂ N₂, .tree ℓ₁' M₁ ℓ₂' M₂ =>
      (ℓ₁ = ℓ₁' ∧ NetEq N₁ M₁ ∧ ℓ₂ = ℓ₂' ∧ NetEq N₂ M₂) ∨
        (ℓ₁ = ℓ₂' ∧ NetEq N₁ M₂ ∧ ℓ₂ = ℓ₁' ∧ NetEq N₂ M₁)
  | .cycle γ S₁ S₂ ℓ N, .cycle γ' S₁' S₂' ℓ' M =>
      ℓ = ℓ' ∧ NetEq N M ∧
        ((γ = γ' ∧ SideEq S₁ S₁' ∧ SideEq S₂ S₂') ∨ (γ' = 1 - γ ∧ SideEq S₁ S₂' ∧ SideEq S₂ S₁'))
  | .leaf _, .tree .. | .leaf _, .cycle .. | .tree .., .leaf _ | .tree .., .cycle ..
  | .cycle .., .leaf _ | .cycle .., .tree .. => False

/-- `SideEq S S'`: the sides `S` and `S'` are the same, up to the subnetworks hanging from them
(`NetEq`) and the way their edge lengths are written. -/
def SideEq : PSide X → PSide X → Prop
  | .hyb ℓ, .hyb ℓ' => ℓ = ℓ'
  | .node ℓ b N S, .node ℓ' b' M S' => ℓ = ℓ' ∧ b = b' ∧ NetEq N M ∧ SideEq S S'
  | .hyb _, .node .. | .node .., .hyb _ => False
end

variable [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L] (s : L → X)

/-- The two sides of a cycle exchanged, with `γ` and `1 - γ`: the same forest at the top. -/
theorem forestDist_cycle_flip (γ : ℝ) (S₁ S₂ : PSide X) (ℓ : ℝ) (N : PNet X) :
    (Phylogenetics.Net.cycle (1 - γ) S₂ S₁ ℓ N).forestDist s =
      (Phylogenetics.Net.cycle γ S₁ S₂ ℓ N).forestDist s := by
  funext G
  simp only [Phylogenetics.Net.forestDist]
  refine Finset.sum_congr rfl fun F _ => ?_
  congr 1
  refine Finset.sum_nbij' (fun A => Phylogenetics.roots F \ A)
    (fun A => Phylogenetics.roots F \ A) (fun A _ => by simp) (fun A _ => by simp)
    (fun A hA => Finset.sdiff_sdiff_eq_self (mem_powerset.1 hA))
    (fun A hA => Finset.sdiff_sdiff_eq_self (mem_powerset.1 hA)) fun A hA => ?_
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 hA), sub_sub_cancel, forestUnion_comm]
  ring

mutual
/-- Terms that describe the same network have the same forest at the root. -/
theorem netEq_forestDist :
    ∀ N M : PNet X, NetEq N M → N.forestDist s = M.forestDist s
  | .leaf x, .leaf y, h => by
      simp only [NetEq] at h
      rw [h]
  | .tree ℓ₁ N₁ ℓ₂ N₂, .tree ℓ₁' M₁ ℓ₂' M₂, h => by
      simp only [NetEq] at h
      rcases h with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩
      · simp only [Phylogenetics.Net.forestDist, netEq_forestDist N₁ M₁ h₁,
          netEq_forestDist N₂ M₂ h₂]
      · simp only [Phylogenetics.Net.forestDist, netEq_forestDist N₁ M₂ h₁,
          netEq_forestDist N₂ M₁ h₂]
        exact forestUnion_comm _ _
  | .cycle γ S₁ S₂ ℓ N, .cycle γ' S₁' S₂' ℓ' M, h => by
      simp only [NetEq] at h
      obtain ⟨rfl, hN, (⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩)⟩ := h
      · simp only [Phylogenetics.Net.forestDist, netEq_forestDist N M hN,
          sideEq_forestDist S₁ S₁' h₁, sideEq_forestDist S₂ S₂' h₂]
      · rw [forestDist_cycle_flip]
        simp only [Phylogenetics.Net.forestDist, netEq_forestDist N M hN,
          sideEq_forestDist S₁ S₂' h₁, sideEq_forestDist S₂ S₁' h₂]
  | .leaf _, .tree .., h | .leaf _, .cycle .., h | .tree .., .leaf _, h | .tree .., .cycle .., h
  | .cycle .., .leaf _, h | .cycle .., .tree .., h => by simp only [NetEq] at h

/-- Sides that are the same have the same forest at the top. -/
theorem sideEq_forestDist :
    ∀ S S' : PSide X, SideEq S S' → S.forestDist s = S'.forestDist s
  | .hyb ℓ, .hyb ℓ', h => by
      simp only [SideEq] at h
      rw [h]
  | .node ℓ b N S, .node ℓ' b' M S', h => by
      simp only [SideEq] at h
      obtain ⟨rfl, rfl, hN, hS⟩ := h
      simp only [Phylogenetics.Side.forestDist, netEq_forestDist N M hN,
        sideEq_forestDist S S' hS]
  | .hyb _, .node .., h | .node .., .hyb _, h => by simp only [SideEq] at h
end

/-- Terms that describe the same network have the same quartet CFs. -/
theorem NetEq.quartetCF_eq {N M : PNet X} (h : NetEq N M) (a b c e : X) :
    N.quartetCF a b c e = M.quartetCF a b c e := by
  rw [quartetCF_eq_cfOf, quartetCF_eq_cfOf, netEq_forestDist _ N M h]

end Eq

/-! ### The quartet CFs of every ordering of four taxa -/

section CF3

/-- The quartet CF `CF(ab|ce)` of a 4-taxon network with the CFs `u = CF_{AB|CD}`,
`v = CF_{AC|BD}`, `w = CF_{AD|BC}`, for distinct `a, b, c, e`: it depends only on the pair
`{a, b}`. -/
def cf3 (u v w : ℝ) (a b : Fin 4) : ℝ :=
  if ({a, b} : Finset (Fin 4)) = {0, 1} ∨ ({a, b} : Finset (Fin 4)) = {2, 3} then u
  else if ({a, b} : Finset (Fin 4)) = {0, 2} ∨ ({a, b} : Finset (Fin 4)) = {1, 3} then v else w

/-- **The quartet CFs of every ordering of the taxa** of a 4-taxon network with distinct leaves,
from its CFs `CF_{AB|CD}`, `CF_{AC|BD}`, `CF_{AD|BC}`. -/
theorem quartetCF_eq_cf3 (M : Net (Fin 4)) (hM : M.toPhylo.leaves.Nodup) {u v w : ℝ}
    (h₁ : M.quartetCF 0 1 2 3 = u) (h₂ : M.quartetCF 0 2 1 3 = v) (h₃ : M.quartetCF 0 3 1 2 = w)
    {a b c e : Fin 4} (h : [a, b, c, e].Nodup) : M.quartetCF a b c e = cf3 u v w a b := by
  have sl := fun {a b c e : Fin 4} => @Net.quartetCF_swap_left _ _ _ _ hM a b c e
  have sr := fun {a b c e : Fin 4} => @Net.quartetCF_swap_right _ _ _ _ hM a b c e
  have sp := fun {a b c e : Fin 4} => @Net.quartetCF_swap_pairs _ _ _ _ hM a b c e
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e
  all_goals try exact absurd h (by decide)
  all_goals simp (config := {decide := true}) only [cf3, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.isValue, ite_true, ite_false]
  all_goals first
    | rw [h₁] | rw [h₂] | rw [h₃]
    | (rw [sl]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)
    | (rw [sr]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)
    | (rw [sl, sr]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)
    | (rw [sp]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)
    | (rw [sp, sl]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)
    | (rw [sp, sr]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)
    | (rw [sp, sl, sr]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)

theorem cf3_left {u v w : ℝ} {a b : Fin 4}
    (h : ({a, b} : Finset (Fin 4)) = {0, 1} ∨ ({a, b} : Finset (Fin 4)) = {2, 3}) :
    cf3 u v w a b = u := by
  simp only [cf3, h, ↓reduceIte]

theorem cf3_mid {u v w : ℝ} {a b : Fin 4}
    (h : ¬(({a, b} : Finset (Fin 4)) = {0, 1} ∨ ({a, b} : Finset (Fin 4)) = {2, 3}))
    (h' : ({a, b} : Finset (Fin 4)) = {0, 2} ∨ ({a, b} : Finset (Fin 4)) = {1, 3}) :
    cf3 u v w a b = v := by
  simp only [cf3, h, h', ↓reduceIte]

theorem cf3_right {u v w : ℝ} {a b : Fin 4}
    (h : ¬(({a, b} : Finset (Fin 4)) = {0, 1} ∨ ({a, b} : Finset (Fin 4)) = {2, 3}))
    (h' : ¬(({a, b} : Finset (Fin 4)) = {0, 2} ∨ ({a, b} : Finset (Fin 4)) = {1, 3})) :
    cf3 u v w a b = w := by
  simp only [cf3, h, h', ↓reduceIte]

end CF3

/-! ### The induced network is a network of S1 Text -/

section Induced

variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]

/-- **The quartet CFs of a network from those of an induced network**: if the network induced by
`N` on its taxa other than `x` is the network `M` with its taxa relabelled by the injective `σ`,
whose image avoids `x`, the quartet CFs of `N` at the relabelled taxa are those of `M`. -/
theorem quartetCF_of_induced {N : Net Y} {x : Y} {M : Net X} {σ : X → Y}
    (hσ : Function.Injective σ) (hσx : ∀ i, σ i ≠ x) (h : (removeNet x N.toPhylo).isSome)
    (hnd : (induced x N.toPhylo).leaves.Nodup)
    (heq : NetEq (induced x N.toPhylo) (M.relabel σ).toPhylo) (a b c e : X) :
    N.quartetCF (σ a) (σ b) (σ c) (σ e) = M.quartetCF a b c e := by
  rw [Net.quartetCF_toPhylo, quartetCF_induced (hσx a) (hσx b) (hσx c) (hσx e) h hnd,
    heq.quartetCF_eq, ← Net.quartetCF_toPhylo, Net.quartetCF_relabel σ hσ]

/-- **The quartet CFs of a network from the CFs of an induced 4-taxon network** `M` of S1 Text,
given by its CFs `u = CF_{AB|CD}`, `v = CF_{AC|BD}`, `w = CF_{AD|BC}`: the CF of the relabelled
taxa `σ a, σ b, σ c, σ e` is `cf3 u v w a b`. -/
theorem quartetCF_of_induced_cf3 {N : Net Y} {x : Y} {M : Net (Fin 4)} {σ : Fin 4 → Y}
    {u v w : ℝ} (hcf : M.quartetCF 0 1 2 3 = u ∧ M.quartetCF 0 2 1 3 = v ∧ M.quartetCF 0 3 1 2 = w)
    (hσ : Function.Injective σ) (hσx : ∀ i, σ i ≠ x) (h : (removeNet x N.toPhylo).isSome)
    (hnd : (induced x N.toPhylo).leaves.Nodup)
    (heq : NetEq (induced x N.toPhylo) (M.relabel σ).toPhylo) (hM : M.toPhylo.leaves.Nodup)
    (a b c e : Fin 4) (habce : [a, b, c, e].Nodup) :
    N.quartetCF (σ a) (σ b) (σ c) (σ e) = cf3 u v w a b := by
  rw [quartetCF_of_induced hσ hσx h hnd heq,
    quartetCF_eq_cf3 M hM hcf.1 hcf.2.1 hcf.2.2 habce]

end Induced

/-! ### Tactics for explicit terms -/

/-- The network induced by an explicit network term on its taxa other than a given one, as an
explicit term. -/
macro "induced_eval" : tactic => `(tactic|
  simp (config := {decide := true}) only [Snaq.induced, Snaq.removeNet, Snaq.removeSide,
    Snaq.plantEdge, Snaq.joinOpt, Snaq.sideJoin, Snaq.cycleJoin, Snaq.extendSide, Snaq.prune,
    Snaq.Net.toPhylo, Snaq.Side.toPhylo, Snaq.Net.relabel, Snaq.Side.relabel, ite_true, ite_false,
    Option.isSome_some, zero_add, add_zero, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue])

/-- Search for the matching of two explicit terms that proves `Snaq.NetEq`: the subgoals are
conjunctions and disjunctions of equations of edge lengths, of inheritance probabilities and of
labels. -/
syntax "net_eq_search" : tactic
macro_rules
  | `(tactic| net_eq_search) => `(tactic| first
      | rfl
      | (refine ⟨?_, ?_⟩ <;> net_eq_search)
      | (refine Or.inl ?_; net_eq_search)
      | (refine Or.inr ?_; net_eq_search)
      | ring1)

/-- `Snaq.NetEq` for explicit terms: unfold it, decide the equations of labels, and match the
edge lengths. -/
macro "net_eq" : tactic => `(tactic|
  (simp (config := {decide := true}) only [Snaq.NetEq, Snaq.SideEq, true_and, and_true,
      false_and, and_false, or_false, false_or, eq_self_iff_true]
   all_goals net_eq_search))

end Snaq
