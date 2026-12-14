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
* `Snaq.Undetectable N Ω`, `Snaq.NotIdentifiable N Ω`: a network with the shape of `N` and the
  parameters of `N'` has the CFs of `N`; a network with the shape of `N`, another inheritance
  probability and the CFs of `N` exists (`Snaq.Net.SameShape`: the same term up to its parameters).
* `Snaq.Stochastic N`: any parameters of the model (nonnegative lengths, inheritance probabilities
  in `[0, 1]`), for the paper's sufficient conditions, which replace A1.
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

mutual
/-- All edge lengths are nonnegative. -/
def Net.EdgesNonneg : PNet X → Prop
  | .leaf _ => True
  | .tree ℓ₁ N₁ ℓ₂ N₂ => 0 ≤ ℓ₁ ∧ 0 ≤ ℓ₂ ∧ Net.EdgesNonneg N₁ ∧ Net.EdgesNonneg N₂
  | .cycle _ S₁ S₂ ℓ N => 0 ≤ ℓ ∧ Side.EdgesNonneg S₁ ∧ Side.EdgesNonneg S₂ ∧ Net.EdgesNonneg N

/-- All edge lengths of a side are nonnegative. -/
def Side.EdgesNonneg : PSide X → Prop
  | .hyb ℓ => 0 ≤ ℓ
  | .node ℓ b N S => 0 ≤ ℓ ∧ 0 ≤ b ∧ Net.EdgesNonneg N ∧ Side.EdgesNonneg S
end

/-- The root of `N` is not the top node of a cycle whose two sides are single hybrid edges: such a
root would join the hybrid node by two parallel edges, which suppressing the root leaves as a loop.
A 2-cycle elsewhere (two parallel edges between a tree node and a hybrid node) is allowed. -/
def NoRootTwoCycle (N : PNet X) : Prop :=
  ∀ γ a b ℓ B, N ≠ Phylogenetics.Net.cycle γ (.hyb a) (.hyb b) ℓ B

/-- **A1** (main text, "Detecting the presence of a hybridization"): every tree edge has a positive
length, every hybrid edge a nonnegative one, and every inheritance probability lies in `(0, 1)`;
the leaf labels are distinct, and the root is not on two parallel hybrid edges
(`Snaq.NoRootTwoCycle`). -/
def A1 (N : PNet X) : Prop :=
  N.leaves.Nodup ∧ NoRootTwoCycle N ∧ Net.EdgesA1 N ∧
    ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 < γ ∧ γ < 1

/-- A1 with every edge, hybrid edges included, of positive length: the interior of the parameter
space of A1. -/
def A1Pos (N : PNet X) : Prop :=
  N.leaves.Nodup ∧ NoRootTwoCycle N ∧ Net.EdgesPos N ∧
    ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 < γ ∧ γ < 1

/-- The parameters of the network `N'` obtained by removing a hybrid edge of the cycle `Ω₂`: the
inheritance probability of `Ω₂` is `0` or `1`, the rest satisfies A1. -/
def A1Without (N₂ : PNet X) (Ω₂ : N₂.Cycle) : Prop :=
  N₂.leaves.Nodup ∧ NoRootTwoCycle N₂ ∧ Net.EdgesA1 N₂ ∧ (Ω₂.γ = 0 ∨ Ω₂.γ = 1) ∧
    ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N₂.subnets → Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ≠ Ω₂.top →
      0 < γ ∧ γ < 1

/-- A network in the paper's sense, with any parameters of the model: distinct leaf labels, the root
not on two parallel hybrid edges, nonnegative edge lengths and inheritance probabilities in
`[0, 1]`. -/
def Stochastic (N : PNet X) : Prop :=
  N.leaves.Nodup ∧ NoRootTwoCycle N ∧ Net.EdgesNonneg N ∧
    ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 ≤ γ ∧ γ ≤ 1

mutual
/-- **Two networks with the same shape**: the same term up to the edge lengths and the inheritance
probabilities. A network with the parameters `(t', γ')` of the paper's network `N`, in the same
rooting, is a network with the shape of `N`. -/
inductive Net.SameShape : PNet X → PNet X → Prop
  | leaf (x : X) : Net.SameShape (.leaf x) (.leaf x)
  | tree {ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ} {N₁ N₂ N₁' N₂' : PNet X} :
      Net.SameShape N₁ N₁' → Net.SameShape N₂ N₂' →
        Net.SameShape (.tree ℓ₁ N₁ ℓ₂ N₂) (.tree ℓ₁' N₁' ℓ₂' N₂')
  | cycle {γ γ' ℓ ℓ' : ℝ} {S₁ S₂ S₁' S₂' : PSide X} {N N' : PNet X} :
      Side.SameShape S₁ S₁' → Side.SameShape S₂ S₂' → Net.SameShape N N' →
        Net.SameShape (.cycle γ S₁ S₂ ℓ N) (.cycle γ' S₁' S₂' ℓ' N')

/-- Two sides with the same shape. -/
inductive Side.SameShape : PSide X → PSide X → Prop
  | hyb (ℓ ℓ' : ℝ) : Side.SameShape (.hyb ℓ) (.hyb ℓ')
  | node {ℓ b ℓ' b' : ℝ} {N N' : PNet X} {S S' : PSide X} :
      Net.SameShape N N' → Side.SameShape S S' → Side.SameShape (.node ℓ b N S) (.node ℓ' b' N' S')
end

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

/-- **The hybridization of the cycle `Ω` is not detectable** (main text): a network `N₂` with the
shape of `N`, whose cycle `Ω₂` has the same components and the parameters of `N'` (the hybrid edge
removed, `Snaq.A1Without`), has the quartet CFs of `N`. It implies `¬ Detectable N Ω`. -/
def Undetectable (N : PNet X) (Ω : N.Cycle) : Prop :=
  ∃ (N₂ : PNet X) (Ω₂ : N₂.Cycle), Net.SameShape N N₂ ∧ Ω₂.components = Ω.components ∧
    A1Without N₂ Ω₂ ∧ SameCFs N N₂

/-- **The parameters of the cycle `Ω` are not identifiable** (main text): a network `N₂` with the
shape of `N` under A1, whose cycle `Ω₂` has the same components and another inheritance
probability, has the quartet CFs of `N`. -/
def NotIdentifiable (N : PNet X) (Ω : N.Cycle) : Prop :=
  ∃ (N₂ : PNet X) (Ω₂ : N₂.Cycle), Net.SameShape N N₂ ∧ A1 N₂ ∧ Ω₂.components = Ω.components ∧
    SameCFs N N₂ ∧ Ω₂.γ ≠ Ω.γ

/-- **One hybridization**: `Ω` is the only cycle of `N`. -/
def OneHybridization (N : PNet X) (Ω : N.Cycle) : Prop :=
  ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → Phylogenetics.Net.cycle γ S₁ S₂ ℓ B = Ω.top

end Snaq
