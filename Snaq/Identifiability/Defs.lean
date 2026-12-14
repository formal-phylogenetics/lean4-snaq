module

public import Snaq.Components.Defs

/-! # Detection and identifiability on `n` taxa: the definitions

The main text ("Detecting the presence of a hybridization", "Identifiability of branch lengths and
heritabilities") and S1 Text, §2.2 and §3.2-3.3, study one hybridization of a level-1 network `N`,
whose cycle `Ω` has `k` nodes and components of `n₀, …, n_{k-1}` taxa (Fig. 5). These are the
notions they use, on the networks of `Phylogenetics` (rooted terms; every placement of the root of
the paper's semi-directed network is one of them).

* `Snaq.A1 N`: the paper's assumption **A1**, "`t ∈ (0, ∞)` for all tree branches and
  `γ ∈ (0, 1)`", for every hybridization of `N`; hybrid edges may have length `0` (Discussion).
* `Snaq.SameCFs N N₂`: the two networks have the same taxa and the same quartet CFs on every set of
  four of them.
* `Snaq.A1Without N₂ Ω₂`: `N₂` with the parameters of the network `N'` "obtained from `N` by
  removing a single hybrid edge of interest": the inheritance probability of `Ω₂` is `0` or `1`
  (one of its hybrid edges carries no lineage, as if removed; the main text: "apart from the obvious
  case `γ = 0` for the hybrid edge absent in `N'`"), everything else under A1.
* `Snaq.Detectable N Ω`: "the presence of the hybridization of interest can be detected if the
  quartet CFs from `(N, t, γ)` cannot all be equal to the quartet CFs from `(N', t', γ')`": no
  network with a cycle of the same components, under `A1Without`, has the CFs of `N`.
* `Snaq.OneHybridization N Ω`: `Ω` is the only cycle of `N` (S1 Text, §2.2 and §3.2: "the
  `n`-taxon network with one hybridization"). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

universe u

local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side

variable {X : Type u} [DecidableEq X]

mutual
/-- The edge lengths of A1: tree edges (the child edges of tree nodes, the child edge of every
hybrid node, the edges of the sides of a cycle between tree nodes, and their pendant edges) are
positive; hybrid edges (the last edge of each side) are nonnegative. -/
def Net.EdgesA1 : PNet X → Prop
  | .leaf _ => True
  | .tree ℓ₁ N₁ ℓ₂ N₂ => 0 < ℓ₁ ∧ 0 < ℓ₂ ∧ Net.EdgesA1 N₁ ∧ Net.EdgesA1 N₂
  | .cycle _ S₁ S₂ ℓ N => 0 < ℓ ∧ Side.EdgesA1 S₁ ∧ Side.EdgesA1 S₂ ∧ Net.EdgesA1 N

/-- The edge lengths of A1 along a side. -/
def Side.EdgesA1 : PSide X → Prop
  | .hyb ℓ => 0 ≤ ℓ
  | .node ℓ b N S => 0 < ℓ ∧ 0 < b ∧ Net.EdgesA1 N ∧ Side.EdgesA1 S
end

mutual
/-- All edge lengths are positive (hybrid edges included). -/
def Net.EdgesPos : PNet X → Prop
  | .leaf _ => True
  | .tree ℓ₁ N₁ ℓ₂ N₂ => 0 < ℓ₁ ∧ 0 < ℓ₂ ∧ Net.EdgesPos N₁ ∧ Net.EdgesPos N₂
  | .cycle _ S₁ S₂ ℓ N => 0 < ℓ ∧ Side.EdgesPos S₁ ∧ Side.EdgesPos S₂ ∧ Net.EdgesPos N

/-- All edge lengths of a side are positive. -/
def Side.EdgesPos : PSide X → Prop
  | .hyb ℓ => 0 < ℓ
  | .node ℓ b N S => 0 < ℓ ∧ 0 < b ∧ Net.EdgesPos N ∧ Side.EdgesPos S
end

/-- **A1** (main text, "Detecting the presence of a hybridization"): every tree edge has a positive
length, every hybrid edge a nonnegative one, and every inheritance probability lies in `(0, 1)`;
the leaf labels are distinct. -/
def A1 (N : PNet X) : Prop :=
  N.leaves.Nodup ∧ Net.EdgesA1 N ∧
    ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 < γ ∧ γ < 1

/-- A1 with every edge, hybrid edges included, of positive length: the interior of the parameter
space of A1. -/
def A1Pos (N : PNet X) : Prop :=
  N.leaves.Nodup ∧ Net.EdgesPos N ∧
    ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 < γ ∧ γ < 1

/-- The parameters of the network `N'` obtained by removing a hybrid edge of the cycle `Ω₂`: the
inheritance probability of `Ω₂` is `0` or `1`, the rest satisfies A1. -/
def A1Without (N₂ : PNet X) (Ω₂ : N₂.Cycle) : Prop :=
  N₂.leaves.Nodup ∧ Net.EdgesA1 N₂ ∧ (Ω₂.γ = 0 ∨ Ω₂.γ = 1) ∧
    ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N₂.subnets → Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ≠ Ω₂.top →
      0 < γ ∧ γ < 1

/-- The networks `N` and `N₂` have the same taxa and the same quartet CFs on every set of four
distinct taxa. -/
def SameCFs (N N₂ : PNet X) : Prop :=
  N₂.taxa = N.taxa ∧
    ∀ a ∈ N.taxa, ∀ b ∈ N.taxa, ∀ c ∈ N.taxa, ∀ e ∈ N.taxa, [a, b, c, e].Nodup →
      N.quartetCF a b c e = N₂.quartetCF a b c e

/-- **The hybridization of the cycle `Ω` is detectable** (main text): the quartet CFs of `N` are not
those of any network `N₂` with a cycle `Ω₂` of the same components, in the same cyclic order, whose
parameters are those of `N'` (`Snaq.A1Without`). -/
def Detectable (N : PNet X) (Ω : N.Cycle) : Prop :=
  ∀ (N₂ : PNet X) (Ω₂ : N₂.Cycle), Ω₂.components = Ω.components → A1Without N₂ Ω₂ →
    ¬ SameCFs N N₂

/-- **One hybridization**: `Ω` is the only cycle of `N`. -/
def OneHybridization (N : PNet X) (Ω : N.Cycle) : Prop :=
  ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → Phylogenetics.Net.cycle γ S₁ S₂ ℓ B = Ω.top

end Snaq
