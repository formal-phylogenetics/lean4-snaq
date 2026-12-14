module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.Matrix

/-! # SNaQ (Solís-Lemus, Ané 2016): the statements of record

C. Solís-Lemus, C. Ané, *Inferring Phylogenetic Networks with Maximum Pseudolikelihood under
Incomplete Lineage Sorting*, PLoS Genet. 12(3) (2016) e1005896,
<https://doi.org/10.1371/journal.pgen.1005896> (arXiv:1509.06075v3, with its S1 Text). E3, E5, E6,
E9, E11, E12 and E13 are findings of the formalization's report.

## Conventions

`Snaq.Net X` is a rooted binary level-1 network on the taxa `X`, described from the root: a leaf, a
tree node with two child edges, or the top node of a cycle with its two sides, the last edge of
each being a hybrid edge (inheritance probabilities `γ` and `1 - γ`). Edge lengths are in
coalescent units. `Snaq.Net.forestDist` is the network multispecies coalescent with independent
inheritance: Kingman's coalescent along each edge (the matrix exponential of its generator on
forests of gene lineages), independent forests united at tree nodes, each lineage taking the hybrid
edge of `γ` with probability `γ` at a hybrid node, and an infinite population above the root.
`N.quartetCF a b c e`, the paper's quartet concordance factor `CF_{ab|ce}`, is the probability that
the unrooted gene tree of one lineage from each of `a, b, c, e` has the split `ab|ce`.

The paper's networks are semi-directed: the root's position is unknown. A 4-taxon network is the
family of its rooted networks, one for each edge that can hold the root and each point `s` of that
edge, on the taxa `A, B, C, D = 0, 1, 2, 3` of `Fin 4`, with real parameters. The statements on `n`
taxa hold for every rooted network.

A cycle `Ω : N.Cycle` is given by its top node, a subnetwork `.cycle γ S₁ S₂ ℓ B` of `N`. Its
components `Ω.components` (sets of taxa) go around the cycle of the semi-directed network from the
hybrid component, below the hybrid node, at position `0`, through the hybrid edge of `γ`; their
number `Ω.size` is the paper's `k`. `Ω.edgeLen m` is the length of the edge between the positions
`m` and `m + 1`: index `0` is the hybrid edge of `γ`, index `k - 1` that of `1 - γ`. The paper's
`n₀, …, n_{k-2}` (Fig. 5) are the components at positions `1, …, k - 1`, `n_{k-1}` is the hybrid
component, and its tree edges `t₀, …, t_{k-3}` are `Ω.edgeLen 1, …, Ω.edgeLen (k - 2)`. The
separation `Ω.pairSep i a b` of two taxa of the component at position `i` is the probability that
their lineages reach the cycle apart, except for the component of the root, where it is read from a
quartet CF of the context of the cycle (`Net.rootPairSep`) and can exceed `1` (E12).

`N.A1` is the paper's assumption A1: tree edges positive, hybrid edges nonnegative, every `γ` in
`(0, 1)`, distinct leaf labels, and the root not on two parallel hybrid edges; `N.A1Pos` asks also
for positive hybrid edges, `N.Stochastic` allows any parameters of the model. `N.SameCFs N₂`: the
same taxa and the same quartet CFs on every four distinct taxa. `N.Detectable Ω`: no network with a
cycle of the same components and the parameters of the paper's `N'` (a hybrid edge of `Ω` removed:
`γ ∈ {0, 1}`, the rest under A1) has the CFs of `N`; `N.Undetectable Ω`: one with the topology of
`N` (`Net.SameTopology`) has them. `N.NotIdentifiable Ω`: a network with the topology of `N`, under
A1, with a cycle of the same components and another `γ`, has the CFs of `N`.

## The statements

* Four taxa: the quartet CFs of the quartet tree `AB|CD` (`quartetTree_quartetCF_all`), of
  Network 1, a 3-cycle above the cherry `AB` (`network1_quartetCF`), and of Network 3, a 4-cycle
  above `C` (`network3_quartetCF`, two CFs of S1 Text exchanged, E9). Network 1 has the CFs of a
  quartet tree exactly when `e^{-t₁} e^{-t̃₁} ≤ 1` (`network1_treelike_iff`), which fails under A1
  for some parameters (`network1_not_treelike`, E3, against the main text).
* Detection: never for a 2-cycle (`twoCycle_not_detectable`), nor for a 3-cycle whose hybrid node is
  above one taxon next to another component of one taxon (`threeCycle_hybridSingle_not_detectable`,
  E11); for a 3-cycle whose hybrid node is above the large component when `π Y > 1`
  (`threeCycle_hybridLarge_detectable`, E5, against the main text), which holds on an open set
  (`threeCycle_hybridLarge_instance`); under the conditions of S1 Text for `k = 3` once two
  components have two taxa or more (`threeCycle_detectable`, E13); always for `k ≥ 4`
  (`cycle_detectable`).
* Identifiability: `γ`, the edges of the cycle and the separations are identifiable for `k ≥ 5` and
  for `k = 4` with two taxa or more next to a hybrid edge (`cycle_identifiable`,
  `fourCycle_identifiable`), and for `k = 4` with large hybrid and opposite components off the null
  zero set of `Net.diamondD` (`fourCycle_identifiable_of_opposite`, `diamondD_null`). `γ` is not,
  for `k = 3` and the bad diamonds I and II (`threeCycle_not_identifiable`,
  `badDiamond1_not_identifiable`, `badDiamond2_not_identifiable`), but `γ(1-e^{-t₀})` and
  `(1-γ)(1-e^{-t₁})` of a bad diamond I are (`badDiamond1_identifiable`); nor are the parameters of
  the good triangle with `t₁₂ = 0` (`goodTriangle_not_identifiable`, E6, against the main text).
* Compared theorems: the cycles of Networks 1 and 3 and of the good triangle, with their components,
  `γ` and edges (`network1_cycle`, `network3_cycle`, `goodTriangle6_cycle`); A1 for Network 3
  (`network3_A1_iff`); the separation of two taxa below a tree node, `e^{-b}` (`pairSep_tree`), and
  of the two taxa of a cherry at the root, `e^{-(b + c)}` (`rootPairSep_cherry`). -/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Snaq

open Finset

/-! ### Kingman's coalescent on forests

A forest of gene lineages `L` is the set of its clusters; its roots are its maximal clusters. -/

section Kingman

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The roots of a forest `F`: its maximal clusters. -/
def roots (F : Finset (Finset L)) : Finset (Finset L) :=
  F.filter fun A => ∀ B ∈ F, A ⊆ B → B = A

/-- The generator of Kingman's coalescent on forests: each pair of distinct roots `A, B` merges
at rate `1`, adding the cluster `A ∪ B`. -/
def kingmanGenerator : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  fun F G =>
    if G = F then -((#(roots F)).choose 2 : ℝ)
    else if ∃ A ∈ roots F, ∃ B ∈ roots F, A ≠ B ∧ G = insert (A ∪ B) F then 1 else 0

/-- The transition probabilities of Kingman's coalescent over a time `t`, in coalescent units:
the matrix exponential `exp (t • Q)`. -/
def kingmanTransition (t : ℝ) : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  NormedSpace.exp (t • kingmanGenerator)

/-- The transition probabilities over an infinite time (the population above the root): the
entrywise limits as `t → ∞`. -/
def kingmanAbsorption : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  fun F G => Filter.limUnder Filter.atTop fun t : ℝ => kingmanTransition t F G

/-- The part of the forest `F` below its roots in `A`. -/
def forestBelow (F A : Finset (Finset L)) : Finset (Finset L) :=
  F.filter fun B => ∃ C ∈ A, B ⊆ C

/-- The distribution of the union of two independent random forests. -/
def forestUnion (μ ν : Finset (Finset L) → ℝ) (G : Finset (Finset L)) : ℝ :=
  ∑ F, ∑ F', if F ∪ F' = G then μ F * ν F' else 0

/-- The unrooted tree of a rooted tree `G`: the sides of the splits of its non-root clusters. -/
def unroot (G : Finset (Finset L)) : Finset (Finset L) :=
  G.erase univ ∪ (G.erase univ).image compl

end Kingman

/-! ### Rooted binary level-1 networks -/

universe u

mutual
/-- A rooted binary metric level-1 network on the taxa `X`, described from its root (edge lengths
in coalescent units):
* `leaf x`: a leaf labelled `x`;
* `tree ℓ₁ N₁ ℓ₂ N₂`: a tree node with child edges of lengths `ℓ₁`, `ℓ₂` to `N₁`, `N₂`;
* `cycle γ S₁ S₂ ℓ N`: the top node of a cycle, whose two sides `S₁`, `S₂` lead to its hybrid
  node; the last edge of `S₁` is the hybrid edge of inheritance probability `γ`, that of `S₂` the
  one of `1 - γ`; the hybrid node has a child edge of length `ℓ` to `N`. -/
inductive Net (X : Type u) where
  | leaf (x : X)
  | tree (ℓ₁ : ℝ) (N₁ : Net X) (ℓ₂ : ℝ) (N₂ : Net X)
  | cycle (γ : ℝ) (S₁ S₂ : Side X) (ℓ : ℝ) (N : Net X)

/-- A side of a cycle, from its top node down to the hybrid node:
* `hyb ℓ`: a single hybrid edge of length `ℓ`;
* `node ℓ b N S`: an edge of length `ℓ` to a node with a pendant edge of length `b` to `N`, the
  side continuing along `S`. -/
inductive Side (X : Type u) where
  | hyb (ℓ : ℝ)
  | node (ℓ b : ℝ) (N : Net X) (S : Side X)
end

section Coalescent

variable {X : Type u} [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-- The singleton clusters of the gene lineages sampled from the taxon `x` (lineage `l` is
sampled from `s l`). -/
def sampledAt (s : L → X) (x : X) : Finset (Finset L) :=
  (univ.filter fun l => s l = x).image fun l => {l}

open Matrix in
mutual
/-- The network multispecies coalescent with independent inheritance: `N.forestDist s G` is the
probability that `G` is the forest of gene lineages at the root of `N`. Along an edge the lineages
coalesce by Kingman's coalescent; at a tree node the forests of the two child edges, independent,
form one forest; at a hybrid node each root of the arriving forest independently takes the hybrid
edge of `γ` with probability `γ`. -/
def Net.forestDist (s : L → X) : Net X → Finset (Finset L) → ℝ
  | .leaf x => fun G => if G = sampledAt s x then 1 else 0
  | .tree ℓ₁ N₁ ℓ₂ N₂ =>
      forestUnion (N₁.forestDist s ᵥ* kingmanTransition ℓ₁)
        (N₂.forestDist s ᵥ* kingmanTransition ℓ₂)
  | .cycle γ S₁ S₂ ℓ N => fun G =>
      ∑ F, (N.forestDist s ᵥ* kingmanTransition ℓ) F *
        ∑ A ∈ (roots F).powerset, γ ^ #A * (1 - γ) ^ #(roots F \ A) *
          forestUnion (S₁.forestDist s (forestBelow F A))
            (S₂.forestDist s (forestBelow F (roots F \ A))) G

/-- The coalescent along a side: `S.forestDist s F G` is the probability that `G` arrives at the
top node of the cycle along `S` when the forest `F` takes the hybrid edge at the bottom of `S`. -/
def Side.forestDist (s : L → X) : Side X → Finset (Finset L) → Finset (Finset L) → ℝ
  | .hyb ℓ => fun F => kingmanTransition ℓ F
  | .node ℓ b N S => fun F =>
      forestUnion (S.forestDist s F) (N.forestDist s ᵥ* kingmanTransition b) ᵥ* kingmanTransition ℓ
end

open Matrix in
/-- The distribution of rooted gene trees: the forest at the root enters the population above the
root, of infinite length. -/
def Net.geneTreeDist (N : Net X) (s : L → X) : Finset (Finset L) → ℝ :=
  N.forestDist s ᵥ* kingmanAbsorption

/-- The quartet concordance factor `CF(ab|ce)`: one gene lineage is sampled from each of the taxa
`a, b, c, e`, and `CF(ab|ce)` is the probability that the unrooted gene tree has the split
`ab|ce`. -/
def Net.quartetCF (N : Net X) (a b c e : X) : ℝ :=
  ∑ G, if ({0, 1} : Finset (Fin 4)) ∈ unroot G then N.geneTreeDist ![a, b, c, e] G else 0

end Coalescent

/-! ### The 4-taxon networks of the paper

The taxa are `Fin 4`: `A = 0`, `B = 1`, `C = 2`, `D = 3`. Each network is a semi-directed network
(the root suppressed, tree edges undirected, hybrid edges directed); the paper's quartet CFs do
not depend on where the root is. It is given by the family of its rooted networks: the root may be
placed at any point of any edge that is not below the hybrid node. A root position names the edge,
and `s` is the distance of the root from the named end of that edge. `p x` is the length of the
pendant edge of the taxon `x`. -/

/-- The edges of Network 1 that can hold the root. -/
inductive Root1
  /-- the major hybrid edge (length `t₂`), at distance `s` from the hybrid node -/
  | major
  /-- the minor hybrid edge (length `t₄`), at distance `s` from the hybrid node -/
  | minor
  /-- the tree edge of the cycle (length `t₃`), at distance `s` from the node of `C` -/
  | cycleEdge
  /-- the pendant edge of `C`, at distance `s` from `C` -/
  | pendantC
  /-- the pendant edge of `D`, at distance `s` from `D` -/
  | pendantD

/-- **Network 1** (S1 Text, §1.1): a 3-cycle whose hybrid node is the parent of the cherry `AB`
(child edge `t₁`). Its major parent is the node `w` of `C` (hybrid edge `t₂`, inheritance
`1 - γ`), its minor parent the node `x` of `D` (hybrid edge `t₄`, inheritance `γ`); `w` and `x` are
joined by the edge `t₃`. -/
def network1 (r : Root1) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  let AB : Net (Fin 4) := .tree (p 0) (.leaf 0) (p 1) (.leaf 1)
  match r with
  | .major => .cycle γ (.node (t₂ - s) (p 2) (.leaf 2) (.node t₃ (p 3) (.leaf 3) (.hyb t₄)))
      (.hyb s) t₁ AB
  | .minor => .cycle γ (.hyb s) (.node (t₄ - s) (p 3) (.leaf 3) (.node t₃ (p 2) (.leaf 2) (.hyb t₂)))
      t₁ AB
  | .cycleEdge => .cycle γ (.node (t₃ - s) (p 3) (.leaf 3) (.hyb t₄))
      (.node s (p 2) (.leaf 2) (.hyb t₂)) t₁ AB
  | .pendantC => .tree s (.leaf 2) (p 2 - s)
      (.cycle γ (.node t₃ (p 3) (.leaf 3) (.hyb t₄)) (.hyb t₂) t₁ AB)
  | .pendantD => .tree s (.leaf 3) (p 3 - s)
      (.cycle γ (.hyb t₄) (.node t₃ (p 2) (.leaf 2) (.hyb t₂)) t₁ AB)

/-- The edges of Network 3 that can hold the root. -/
inductive Root3
  /-- the pendant edge of `A`, at distance `s` from `A` -/
  | pendantA
  /-- the pendant edge of `B` below the node `x`, at distance `s` from `B` -/
  | pendantB
  /-- the edge `t₂` from the node `u` to the node `x` on the path to `B`, at distance `s` from `u` -/
  | edgeB
  /-- the internal edge `t₁`, at distance `s` from `u` -/
  | internal
  /-- the pendant edge of `D`, at distance `s` from `D` -/
  | pendantD
  /-- the major hybrid edge (length `ℓ₁`), at distance `s` from the hybrid node -/
  | major
  /-- the minor hybrid edge (length `ℓ₂`), at distance `s` from the hybrid node -/
  | minor

/-- **Network 3** (S1 Text, §1.1): a 4-cycle whose hybrid node is the parent of `C`. `A` hangs
from the node `u`; `u` is joined by `t₂` to the node `x` of `B` and by the internal edge `t₁` to
the node `v` of `D`. The major parent of the hybrid node is `v` (hybrid edge `ℓ₁`, inheritance
`1 - γ`), the minor parent is `x` (hybrid edge `ℓ₂`, inheritance `γ`). -/
def network3 (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  match r with
  | .pendantA => .tree s (.leaf 0) (p 0 - s)
      (.cycle γ (.node t₂ (p 1) (.leaf 1) (.hyb ℓ₂)) (.node t₁ (p 3) (.leaf 3) (.hyb ℓ₁))
        (p 2) (.leaf 2))
  | .pendantB => .tree s (.leaf 1) (p 1 - s)
      (.cycle γ (.hyb ℓ₂) (.node t₂ (p 0) (.leaf 0) (.node t₁ (p 3) (.leaf 3) (.hyb ℓ₁)))
        (p 2) (.leaf 2))
  | .edgeB => .cycle γ (.node (t₂ - s) (p 1) (.leaf 1) (.hyb ℓ₂))
      (.node s (p 0) (.leaf 0) (.node t₁ (p 3) (.leaf 3) (.hyb ℓ₁))) (p 2) (.leaf 2)
  | .internal => .cycle γ (.node s (p 0) (.leaf 0) (.node t₂ (p 1) (.leaf 1) (.hyb ℓ₂)))
      (.node (t₁ - s) (p 3) (.leaf 3) (.hyb ℓ₁)) (p 2) (.leaf 2)
  | .pendantD => .tree s (.leaf 3) (p 3 - s)
      (.cycle γ (.node t₁ (p 0) (.leaf 0) (.node t₂ (p 1) (.leaf 1) (.hyb ℓ₂))) (.hyb ℓ₁)
        (p 2) (.leaf 2))
  | .major => .cycle γ
      (.node (ℓ₁ - s) (p 3) (.leaf 3) (.node t₁ (p 0) (.leaf 0) (.node t₂ (p 1) (.leaf 1)
        (.hyb ℓ₂)))) (.hyb s) (p 2) (.leaf 2)
  | .minor => .cycle γ (.hyb s)
      (.node (ℓ₂ - s) (p 1) (.leaf 1) (.node t₂ (p 0) (.leaf 0) (.node t₁ (p 3) (.leaf 3)
        (.hyb ℓ₁)))) (p 2) (.leaf 2)

/-- The edges of the quartet tree `AB|CD`. -/
inductive RootTree
  /-- the pendant edge of `A`, at distance `s` from `A` -/
  | pendantA
  /-- the pendant edge of `B`, at distance `s` from `B` -/
  | pendantB
  /-- the pendant edge of `C`, at distance `s` from `C` -/
  | pendantC
  /-- the pendant edge of `D`, at distance `s` from `D` -/
  | pendantD
  /-- the internal edge, at distance `s` from the node of `AB` -/
  | internal

/-- **The quartet tree** `AB|CD` with internal edge `t`. -/
def quartetTree (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  let AB : Net (Fin 4) := .tree (p 0) (.leaf 0) (p 1) (.leaf 1)
  let CD : Net (Fin 4) := .tree (p 2) (.leaf 2) (p 3) (.leaf 3)
  match r with
  | .pendantA => .tree s (.leaf 0) (p 0 - s) (.tree (p 1) (.leaf 1) t CD)
  | .pendantB => .tree s (.leaf 1) (p 1 - s) (.tree (p 0) (.leaf 0) t CD)
  | .pendantC => .tree s (.leaf 2) (p 2 - s) (.tree (p 3) (.leaf 3) t AB)
  | .pendantD => .tree s (.leaf 3) (p 3 - s) (.tree (p 2) (.leaf 2) t AB)
  | .internal => .tree s AB (t - s) CD

/-! ### Relabelling and the other quartet trees -/

universe v

section Relabel

variable {X : Type u} {Y : Type v}

mutual
/-- Relabel the leaves of a network. -/
def Net.relabel (σ : X → Y) : Net X → Net Y
  | .leaf x => .leaf (σ x)
  | .tree ℓ₁ N₁ ℓ₂ N₂ => .tree ℓ₁ (N₁.relabel σ) ℓ₂ (N₂.relabel σ)
  | .cycle γ S₁ S₂ ℓ N => .cycle γ (S₁.relabel σ) (S₂.relabel σ) ℓ (N.relabel σ)

/-- Relabel the leaves of a side. -/
def Side.relabel (σ : X → Y) : Side X → Side Y
  | .hyb ℓ => .hyb ℓ
  | .node ℓ b N S => .node ℓ b (N.relabel σ) (S.relabel σ)
end

end Relabel

/-- The quartet tree `AC|BD`: `quartetTree` with the labels `B` and `C` exchanged. -/
def quartetTreeAC (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  (quartetTree r s t p).relabel ![0, 2, 1, 3]

/-- The quartet tree `AD|BC`: `quartetTree` with the labels `B` and `D` exchanged. -/
def quartetTreeAD (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  (quartetTree r s t p).relabel ![0, 3, 2, 1]

/-- The transformed length of S1 Text for Network 1: `e^{-t̃₁}` of `subnetwork1`. -/
def network1Transform (γ t₂ t₃ t₄ : ℝ) : ℝ :=
  1 + γ * (1 - Real.exp (-t₃)) - γ ^ 2 * (1 - Real.exp (-t₄)) - γ ^ 2 * (1 - Real.exp (-t₃)) -
    (1 - γ) ^ 2 * (1 - Real.exp (-t₂))

/-! ### Leaves, subnetworks and cycles

A cycle of a network is given by its top node: a subnetwork `.cycle γ S₁ S₂ ℓ B`. -/

section Cycles

variable {X : Type u}

mutual
/-- The labels of the leaves of a network. -/
def Net.leaves : Net X → List X
  | .leaf x => [x]
  | .tree _ N₁ _ N₂ => N₁.leaves ++ N₂.leaves
  | .cycle _ S₁ S₂ _ N => S₁.leaves ++ S₂.leaves ++ N.leaves

/-- The labels of the leaves below the nodes of a side. -/
def Side.leaves : Side X → List X
  | .hyb _ => []
  | .node _ _ N S => N.leaves ++ S.leaves
end

mutual
/-- The network and its subnetworks below its cut edges: the child edges of the tree nodes, the
pendant edges of the nodes of the sides of a cycle and the child edge of its hybrid node. -/
def Net.subnets : Net X → List (Net X)
  | .leaf x => [.leaf x]
  | .tree ℓ₁ N₁ ℓ₂ N₂ => .tree ℓ₁ N₁ ℓ₂ N₂ :: (N₁.subnets ++ N₂.subnets)
  | .cycle γ S₁ S₂ ℓ N => .cycle γ S₁ S₂ ℓ N :: (S₁.subnets ++ S₂.subnets ++ N.subnets)

/-- The subnetworks hanging from the nodes of a side, and their subnetworks. -/
def Side.subnets : Side X → List (Net X)
  | .hyb _ => []
  | .node _ _ N S => N.subnets ++ S.subnets
end

/-- The nodes of a side, from the top: for each, the length of the edge above it, the length of its
pendant edge, and the network below the pendant edge. -/
def Side.nodes : Side X → List (ℝ × ℝ × Net X)
  | .hyb _ => []
  | .node ℓ b N S => (ℓ, b, N) :: S.nodes

/-- The length of the hybrid edge at the bottom of a side. -/
def Side.hybLen : Side X → ℝ
  | .hyb ℓ => ℓ
  | .node _ _ _ S => S.hybLen

variable [DecidableEq X]

/-- The taxa of a network: the labels of its leaves. -/
def Net.taxa (N : Net X) : Finset X := N.leaves.toFinset

/-- A cycle `Ω` of the network `N`: `.cycle Ω.γ Ω.side₁ Ω.side₂ Ω.ℓ Ω.below`, the subnetwork below
the top node of the cycle, is a subnetwork of `N`. The side `side₁` ends with the hybrid edge of
inheritance probability `γ`, `side₂` with that of `1 - γ`; `ℓ` is the length of the child edge of
the hybrid node and `below` the network below it. -/
structure Net.Cycle (N : Net X) where
  γ : ℝ
  side₁ : Side X
  side₂ : Side X
  ℓ : ℝ
  below : Net X
  mem : Net.cycle γ side₁ side₂ ℓ below ∈ N.subnets

namespace Net.Cycle

variable {N : Net X} (Ω : N.Cycle)

/-- The subnetwork of `N` below the top node of `Ω`. -/
def top : Net X := .cycle Ω.γ Ω.side₁ Ω.side₂ Ω.ℓ Ω.below

open Classical in
/-- The components `C₀, …, C_{d-1}` of `Ω` (their sets of taxa) in the cyclic order around the cycle
of the semi-directed network: the hybrid component `C₀`, below the hybrid node; the components
hanging from `side₁`, from the hybrid node up; the component of the root of `N`, attached at the top
node, unless the root of `N` is the top node of `Ω` (the root is then suppressed, and is not a node
of the cycle); the components hanging from `side₂`, from the top node down. -/
def components : List (Finset X) :=
  [Ω.below.taxa] ++ Ω.side₁.nodes.reverse.map (fun n => n.2.2.taxa) ++
    (if Ω.top = N then [] else [N.taxa \ Ω.top.taxa]) ++ Ω.side₂.nodes.map (fun n => n.2.2.taxa)

/-- The size `d` of `Ω`: its number of components, which is the number of its nodes in the
semi-directed network. -/
def size : ℕ := Ω.components.length

/-- The component at position `i` (empty if `i ≥ d`). -/
def component (i : ℕ) : Finset X := Ω.components.getD i ∅

open Classical in
/-- The lengths of the edges of `Ω` in the semi-directed network, in the cyclic order: the edge at
index `m` joins the nodes of the components at positions `m` and `m + 1` (mod `d`), so that index
`0` is the hybrid edge of `γ` and index `d - 1` the hybrid edge of `1 - γ`. If the root of `N` is
the top node of `Ω`, its two edges form one edge. -/
def edges : List ℝ :=
  let E := [Ω.side₁.hybLen] ++ Ω.side₁.nodes.reverse.map (fun n => n.1) ++
    Ω.side₂.nodes.map (fun n => n.1) ++ [Ω.side₂.hybLen]
  let p := Ω.side₁.nodes.length
  if Ω.top = N then E.take p ++ [E.getD p 0 + E.getD (p + 1) 0] ++ E.drop (p + 2) else E

/-- The length of the edge of `Ω` at index `m`. -/
def edgeLen (m : ℕ) : ℝ := Ω.edges.getD m 0

end Net.Cycle

end Cycles

/-! ### Detection and identifiability (main text)

The assumption A1 and the notions of detectable and identifiable hybridizations, for a cycle `Ω`
of a network `N`. The network `N'` of the paper is `N` with one hybrid edge of `Ω` removed. -/

section Identifiability

variable {X : Type u}

mutual
/-- The edge lengths of a network satisfy `P` on its tree edges (the child edges of tree nodes and
of hybrid nodes, the edges of the sides of a cycle between tree nodes, and their pendant edges) and
`Q` on its hybrid edges (the last edge of each side). -/
def Net.Lengths (P Q : ℝ → Prop) : Net X → Prop
  | .leaf _ => True
  | .tree ℓ₁ N₁ ℓ₂ N₂ => P ℓ₁ ∧ P ℓ₂ ∧ N₁.Lengths P Q ∧ N₂.Lengths P Q
  | .cycle _ S₁ S₂ ℓ N => P ℓ ∧ S₁.Lengths P Q ∧ S₂.Lengths P Q ∧ N.Lengths P Q

/-- The edge lengths of a side satisfy `P` on its tree edges and `Q` on its hybrid edge. -/
def Side.Lengths (P Q : ℝ → Prop) : Side X → Prop
  | .hyb ℓ => Q ℓ
  | .node ℓ b N S => P ℓ ∧ P b ∧ N.Lengths P Q ∧ S.Lengths P Q
end

/-- The root of `N` is not the top node of a cycle whose two sides are single hybrid edges: such a
root would join the hybrid node by two parallel edges, a loop once the root is suppressed. -/
def Net.NoRootTwoCycle (N : Net X) : Prop :=
  ∀ γ a b ℓ B, N ≠ Net.cycle γ (.hyb a) (.hyb b) ℓ B

/-- **A1** (main text, "Detecting the presence of a hybridization"): every tree edge has a positive
length, every hybrid edge a nonnegative one, and every inheritance probability lies in `(0, 1)`;
the leaf labels are distinct, and the root is not on two parallel hybrid edges. -/
def Net.A1 (N : Net X) : Prop :=
  N.leaves.Nodup ∧ N.NoRootTwoCycle ∧ N.Lengths (0 < ·) (0 ≤ ·) ∧
    ∀ γ S₁ S₂ ℓ B, Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 < γ ∧ γ < 1

/-- A1 with every edge, hybrid edges included, of positive length. -/
def Net.A1Pos (N : Net X) : Prop :=
  N.leaves.Nodup ∧ N.NoRootTwoCycle ∧ N.Lengths (0 < ·) (0 < ·) ∧
    ∀ γ S₁ S₂ ℓ B, Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 < γ ∧ γ < 1

/-- Any parameters of the model: distinct leaf labels, the root not on two parallel hybrid edges,
nonnegative edge lengths and inheritance probabilities in `[0, 1]`. -/
def Net.Stochastic (N : Net X) : Prop :=
  N.leaves.Nodup ∧ N.NoRootTwoCycle ∧ N.Lengths (0 ≤ ·) (0 ≤ ·) ∧
    ∀ γ S₁ S₂ ℓ B, Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 ≤ γ ∧ γ ≤ 1

mutual
/-- Two networks with the same topology, rooted in the same way: the same term up to the edge
lengths and the inheritance probabilities. -/
inductive Net.SameTopology : Net X → Net X → Prop
  | leaf (x : X) : Net.SameTopology (.leaf x) (.leaf x)
  | tree {ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ} {N₁ N₂ N₁' N₂' : Net X} :
      Net.SameTopology N₁ N₁' → Net.SameTopology N₂ N₂' →
        Net.SameTopology (.tree ℓ₁ N₁ ℓ₂ N₂) (.tree ℓ₁' N₁' ℓ₂' N₂')
  | cycle {γ γ' ℓ ℓ' : ℝ} {S₁ S₂ S₁' S₂' : Side X} {N N' : Net X} :
      Side.SameTopology S₁ S₁' → Side.SameTopology S₂ S₂' → Net.SameTopology N N' →
        Net.SameTopology (.cycle γ S₁ S₂ ℓ N) (.cycle γ' S₁' S₂' ℓ' N')

/-- Two sides with the same topology. -/
inductive Side.SameTopology : Side X → Side X → Prop
  | hyb (ℓ ℓ' : ℝ) : Side.SameTopology (.hyb ℓ) (.hyb ℓ')
  | node {ℓ b ℓ' b' : ℝ} {N N' : Net X} {S S' : Side X} :
      Net.SameTopology N N' → Side.SameTopology S S' →
        Side.SameTopology (.node ℓ b N S) (.node ℓ' b' N' S')
end

variable [DecidableEq X]

/-- The parameters of the network `N'` obtained by removing a hybrid edge of the cycle `Ω₂` of
`N₂`: the inheritance probability of `Ω₂` is `0` or `1` (one of its hybrid edges carries no
lineage), and the rest satisfies A1. -/
def Net.A1Without (N₂ : Net X) (Ω₂ : N₂.Cycle) : Prop :=
  N₂.leaves.Nodup ∧ N₂.NoRootTwoCycle ∧ N₂.Lengths (0 < ·) (0 ≤ ·) ∧ (Ω₂.γ = 0 ∨ Ω₂.γ = 1) ∧
    ∀ γ S₁ S₂ ℓ B, Net.cycle γ S₁ S₂ ℓ B ∈ N₂.subnets → Net.cycle γ S₁ S₂ ℓ B ≠ Ω₂.top →
      0 < γ ∧ γ < 1

/-- The networks `N` and `N₂` have the same taxa and the same quartet CFs on every set of four
distinct taxa. -/
def Net.SameCFs (N N₂ : Net X) : Prop :=
  N₂.taxa = N.taxa ∧
    ∀ a ∈ N.taxa, ∀ b ∈ N.taxa, ∀ c ∈ N.taxa, ∀ e ∈ N.taxa, [a, b, c, e].Nodup →
      N.quartetCF a b c e = N₂.quartetCF a b c e

/-- **The hybridization of the cycle `Ω` is detectable** (main text): the quartet CFs of `N` are not
those of any network `N₂` with a cycle `Ω₂` of the same components, in the same cyclic order, whose
parameters are those of `N'` (`Net.A1Without`). -/
def Net.Detectable (N : Net X) (Ω : N.Cycle) : Prop :=
  ∀ (N₂ : Net X) (Ω₂ : N₂.Cycle), Ω₂.components = Ω.components → N₂.A1Without Ω₂ →
    ¬ N.SameCFs N₂

/-- **The hybridization of the cycle `Ω` is not detectable** (main text): a network `N₂` with the
topology of `N`, whose cycle `Ω₂` has the same components and the parameters of `N'`
(`Net.A1Without`), has the quartet CFs of `N`. -/
def Net.Undetectable (N : Net X) (Ω : N.Cycle) : Prop :=
  ∃ (N₂ : Net X) (Ω₂ : N₂.Cycle), N.SameTopology N₂ ∧ Ω₂.components = Ω.components ∧
    N₂.A1Without Ω₂ ∧ N.SameCFs N₂

/-- **The parameters of the cycle `Ω` are not identifiable** (main text): a network `N₂` with the
topology of `N` under A1, whose cycle `Ω₂` has the same components and another inheritance
probability, has the quartet CFs of `N`. -/
def Net.NotIdentifiable (N : Net X) (Ω : N.Cycle) : Prop :=
  ∃ (N₂ : Net X) (Ω₂ : N₂.Cycle), N.SameTopology N₂ ∧ N₂.A1 ∧ Ω₂.components = Ω.components ∧
    N.SameCFs N₂ ∧ Ω₂.γ ≠ Ω.γ

/-- The quantity whose zero set makes the parameters of a 4-cycle with two taxa or more below its
hybrid node degenerate: `(1-γ)((1 - e^{-w₂}) + (1 - e^{-w₃})) - γ((1 - e^{-w₀}) + (1 - e^{-w₁}))`,
the edges of the cycle being `w₀` (hybrid edge of `γ`), `w₁`, `w₂` and `w₃` (hybrid edge of
`1 - γ`). -/
def Net.diamondD (γ w₀ w₁ w₂ w₃ : ℝ) : ℝ :=
  (1 - γ) * ((1 - Real.exp (-w₂)) + (1 - Real.exp (-w₃))) -
    γ * ((1 - Real.exp (-w₀)) + (1 - Real.exp (-w₁)))

end Identifiability

/-! ### The separation of two taxa of a component of a cycle (S1 Text, §2.2, §3.3) -/

section Separation

variable {X : Type u} [DecidableEq X]

open Matrix in
/-- The probability that the gene lineages of the taxa `a` and `b`, one sampled from each, are still
two lineages at the top of an edge of length `ℓ` above the root of the network `M`. -/
def Net.pairSep (M : Net X) (ℓ : ℝ) (a b : X) : ℝ :=
  (M.forestDist ![a, b] ᵥ* kingmanTransition ℓ) {{0}, {1}}

open Classical in
mutual
/-- The context of the subnetwork `C` in a network: the network with every occurrence of `C`
replaced by a leaf `none`, and every other leaf `x` relabelled `some x`. -/
def Net.context (C : Net X) : Net X → Net (Option X)
  | .leaf x => if Net.leaf x = C then .leaf none else .leaf (some x)
  | .tree ℓ₁ N₁ ℓ₂ N₂ =>
      if Net.tree ℓ₁ N₁ ℓ₂ N₂ = C then .leaf none
      else .tree ℓ₁ (Net.context C N₁) ℓ₂ (Net.context C N₂)
  | .cycle γ S₁ S₂ ℓ N =>
      if Net.cycle γ S₁ S₂ ℓ N = C then .leaf none
      else .cycle γ (Side.context C S₁) (Side.context C S₂) ℓ (Net.context C N)

/-- The context of `C` along a side. -/
def Side.context (C : Net X) : Side X → Side (Option X)
  | .hyb ℓ => .hyb ℓ
  | .node ℓ b N S => .node ℓ b (Net.context C N) (Side.context C S)
end

/-- The separation of two taxa `w, w'` of the part of `N` above its subnetwork `C`: in the context
of `C`, with one gene lineage sampled from each of `w` and `w'` and two from the leaf `none` that
replaces `C`, the quartet CF of `w w' | ∙∙` is `1 - (2/3) N.rootPairSep C w w'`. If the part of `N`
above `C` is a tree, it is `e^{-D}`, `D` the length of the path from the top of `C` to the path
between `w` and `w'`; it is not a probability, and exceeds `1` for some networks under A1 whose part
above `C` has a cycle (E12). -/
def Net.rootPairSep (N C : Net X) (w w' : X) : ℝ :=
  3 / 2 * (1 - (Net.context C N).quartetCF (some w) (some w') none none)

namespace Net.Cycle

variable {N : Net X} (Ω : N.Cycle)

open Classical in
/-- The subnetworks attached to the cycle `Ω`, with the lengths of the edges joining them to it, in
the order of `Ω.components`: the network below the hybrid node (with the child edge of the hybrid
node), the networks hanging from `side₁` from the hybrid node up and from `side₂` from the top node
down (with their pendant edges); `none` for the component of the root of `N`. -/
def pendants : List (Option (ℝ × Net X)) :=
  [some (Ω.ℓ, Ω.below)] ++ Ω.side₁.nodes.reverse.map (fun n => some (n.2.1, n.2.2)) ++
    (if Ω.top = N then [] else [none]) ++ Ω.side₂.nodes.map (fun n => some (n.2.1, n.2.2))

/-- The separation `π_i(a, b)` of two taxa `a, b` of the component at position `i` of `Ω`: for a
subnetwork attached to the cycle, the probability that their lineages reach the cycle apart
(`Net.pairSep`); for the component of the root, `Net.rootPairSep`, which can exceed `1`. -/
def pairSep (i : ℕ) (a b : X) : ℝ :=
  match Ω.pendants.getD i none with
  | some (ℓ, M) => M.pairSep ℓ a b
  | none => N.rootPairSep Ω.top a b

end Net.Cycle

end Separation

/-- **A good triangle on six taxa** (Fig. 5, `k = 3`, `n₀ = n₁ = n₂ = 2`): the hybrid node is the
parent of the cherry `{0, 1}` by an edge of length `ℓ` (the paper's `t₁₂`); its parents are the node
of the cherry `{2, 3}` (hybrid edge `θ 3`, the paper's `t₂`, of inheritance probability `γ = θ 0`;
edge to the cherry `θ 4`, `t₁₀`) and the node of the cherry `{4, 5}` (hybrid edge `θ 2`, `t₁`; edge
to the cherry `θ 5`, `t₁₁`), joined by the tree edge `θ 1` (`t₀`), in the middle of which is the
root. The pendant edges of the leaves have length `1`. -/
def Net.goodTriangle6 (θ : Fin 6 → ℝ) (ℓ : ℝ) : Net (Fin 6) :=
  .cycle (θ 0) (.node (θ 1 / 2) (θ 4) (.tree 1 (.leaf 2) 1 (.leaf 3)) (.hyb (θ 3)))
    (.node (θ 1 / 2) (θ 5) (.tree 1 (.leaf 4) 1 (.leaf 5)) (.hyb (θ 2))) ℓ
    (.tree 1 (.leaf 0) 1 (.leaf 1))

end Snaq
-- END SHARED DEFINITIONS

namespace SnaqChallenge

open Snaq Real

/-- **The quartet CFs of a species tree, for all real lengths** (`snaq:treeCF`): for every
placement of the root on the quartet tree `AB|CD` with internal edge `t`,
`CF_{AB|CD} = 1 - (2/3)e^{-t}` and `CF_{AC|BD} = CF_{AD|BC} = (1/3)e^{-t}`, by the computation of
`External.AllmanDegnanRhodes2011.cf_prove`. For positive lengths, `quartetTree_quartetCF` reads the
same formulas off Allman, Degnan, Rhodes 2011. -/
theorem quartetTree_quartetCF_all (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree r s t p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-t) ∧
    (quartetTree r s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) ∧
    (quartetTree r s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) := by
  sorry

/-- **Network 1** (`snaq:net1`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 3-cycle whose hybrid node is the parent of the cherry `AB` are those of S1 Text:
`CF_{AB|CD} = (1-γ)²(1 - ⅔e^{-t₁-t₂}) + 2γ(1-γ)(1 - e^{-t₁} + ⅓e^{-t₁-t₃}) + γ²(1 - ⅔e^{-t₁-t₄})`, and
`CF_{AC|BD} = CF_{AD|BC} = (1-γ)² ⅓e^{-t₁-t₂} + γ(1-γ)e^{-t₁}(1 - ⅓e^{-t₃}) + γ² ⅓e^{-t₁-t₄}`.
The identities hold for all real values of the parameters. -/
theorem network1_quartetCF (r : Root1) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
        (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          2 * γ * (1 - γ) * (1 - Real.exp (-t₁) + 1 / 3 * Real.exp (-t₁ - t₃)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₄)) ∧
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
        (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) ∧
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
        (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) := by
  sorry

/-- **Network 3** (`snaq:net3`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 4-cycle whose hybrid node is the parent of `C`, with major parent the node of `D` and minor
parent the node of `B`, are
`CF_{AB|CD} = (1-γ)(1 - ⅔e^{-t₁}) + γ⅓e^{-t₂}`, `CF_{AC|BD} = (1-γ)⅓e^{-t₁} + γ⅓e^{-t₂}` and
`CF_{AD|BC} = (1-γ)⅓e^{-t₁} + γ(1 - ⅔e^{-t₂})`.

Correction of a misprint (E9): S1 Text gives the formulas of `CF_{AC|BD}` and `CF_{AD|BC}` the other
way round. In its figure, the minor parent of the hybrid node lies on the pendant edge of `B`, so
the displayed tree of the minor hybrid edge has `B` and `C` as sisters, and its split `AD|BC` gets
`γ(1 - ⅔e^{-t₂})`. -/
theorem network3_quartetCF (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) ∧
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) ∧
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) := by
  sorry

/-- **When Network 1 is tree-like** (`snaq:undetect4`, corrected; E3). For `γ ∈ [0, 1]` and
`t₃ ≥ 0`, Network 1 has the quartet CFs of the quartet tree `AB|CD` with some internal edge `t ≥ 0`
if and only if `e^{-t₁} e^{-t̃₁} ≤ 1`, that is, `t₁ + t̃₁ ≥ 0` for the transformed length
`e^{-t̃₁} = network1Transform γ t₂ t₃ t₄` of S1 Text; then `t = t₁ + t̃₁`. Where
`e^{-t₁} e^{-t̃₁} > 1`, an open set of parameters, it has the CFs of no quartet tree `AB|CD`. -/
theorem network1_treelike_iff (r : Root1) (r' : RootTree) (s s' γ t₁ t₂ t₃ t₄ : ℝ)
    (p p' : Fin 4 → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (ht₃ : 0 ≤ t₃) :
    (∃ t, 0 ≤ t ∧
      (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
        (quartetTree r' s' t p').quartetCF 0 1 2 3 ∧
      (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
        (quartetTree r' s' t p').quartetCF 0 2 1 3 ∧
      (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
        (quartetTree r' s' t p').quartetCF 0 3 1 2) ↔
    exp (-t₁) * network1Transform γ t₂ t₃ t₄ ≤ 1 := by
  sorry

/-- **E3: Network 1 is not always tree-like** (`snaq:undetect4`; refutes the main text's "the same
holds true for all 4-taxon networks with `k = 2` or `3`" and the "type 1" equivalence of
Subnetwork 1 in S1 Text). With `γ = 1/2`, `t₁ = log(10/9)`, `t₃ = log 2` and hybrid edges
`t₂ = t₄ = log(100/99)`, Network 1 has the quartet CFs `41/125, 42/125, 42/125`, for every placement
of the root. Every edge is positive, so A1 holds for every placement of the root inside its edge
with positive pendant edges. No quartet tree has these CFs: not `AB|CD` with internal edge `≥ 0`,
whose two equal CFs are at most `1/3`, and not `AC|BD` or `AD|BC`, with any internal edge. The
transformed length of S1 Text has `e^{-t̃₁} = 28/25`, so that `t₁ + t̃₁ < 0`. -/
theorem network1_not_treelike (r : Root1) (s : ℝ) (p : Fin 4 → ℝ) :
    let N := network1 r s (1 / 2) (log (10 / 9)) (log (100 / 99)) (log 2) (log (100 / 99)) p
    N.quartetCF 0 1 2 3 = 41 / 125 ∧ N.quartetCF 0 2 1 3 = 42 / 125 ∧
    N.quartetCF 0 3 1 2 = 42 / 125 ∧
    (∀ (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ), 0 ≤ t →
      (quartetTree r' s' t p').quartetCF 0 2 1 3 ≠ 42 / 125) ∧
    (∀ (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ),
      (quartetTreeAC r' s' t p').quartetCF 0 1 2 3 ≠ 41 / 125 ∨
        (quartetTreeAC r' s' t p').quartetCF 0 3 1 2 ≠ 42 / 125) ∧
    (∀ (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ),
      (quartetTreeAD r' s' t p').quartetCF 0 1 2 3 ≠ 41 / 125 ∨
        (quartetTreeAD r' s' t p').quartetCF 0 2 1 3 ≠ 42 / 125) ∧
    network1Transform (1 / 2) (log (100 / 99)) (log 2) (log (100 / 99)) = 28 / 25 ∧
    log (10 / 9) + -log (network1Transform (1 / 2) (log (100 / 99)) (log 2) (log (100 / 99))) <
      0 := by
  sorry

/-- **A 2-cycle is never detectable** (`snaq:detectN`; main text, "if the cycle only involves
`k = 2` nodes, then `N` is not distinguishable from `N'`, regardless of `n`"): for every network
under A1 whose cycle `Ω` has two nodes, a network with the topology of `N` and the parameters of
`N'` (a hybrid edge of `Ω` removed) has the same quartet CFs. -/
theorem twoCycle_not_detectable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1) (hk : Ω.size = 2) : N.Undetectable Ω := by
  sorry

/-- **A 3-cycle whose hybrid node is above one taxon, next to a component of one taxon, is never
detectable** (`snaq:detectN`; main text, "If any two of the three subtrees defined by the
hybridization cycle have only one taxon, then the hybridization is not detectable", in this case).
On five taxa it refutes S1 Text, §2.1 (E11): such a network is not identifiable from the tree. -/
theorem threeCycle_hybridSingle_not_detectable {X : Type*} [DecidableEq X] (N : Net X)
    (Ω : N.Cycle) (hA : N.A1) (hk : Ω.size = 3) (h0 : (Ω.component 0).card = 1)
    (h12 : (Ω.component 1).card = 1 ∨ (Ω.component 2).card = 1) : N.Undetectable Ω := by
  sorry

/-- **E5: a 3-cycle whose hybrid node is above the large subtree can be detected**
(`snaq:detectN`; refutes the main text's "If any two of the three subtrees defined by the
hybridization cycle have only one taxon, then the hybridization is not detectable" in this case).
If the hybrid component has two taxa `h, h'` whose lineages reach the hybrid node apart with
probability `π = Ω.pairSep 0 h h'`, and `π Y > 1` with
`Y = γ² e^{-w₀} + (1-γ)² e^{-w₂} + γ(1-γ)(3 - e^{-w₁})` (`wₘ = Ω.edgeLen m`), the CF of
`hh'|uw`, with `u` and `w` in the two other components, is below `1/3`, which no network with the
parameters of `N'` gives. -/
theorem threeCycle_hybridLarge_detectable {X : Type*} [DecidableEq X] (N : Net X)
    (Ω : N.Cycle) (hA : N.A1) (hk : Ω.size = 3) (h1 : (Ω.component 1).card = 1)
    (h2 : (Ω.component 2).card = 1) {h h' : X} (hh : h ∈ Ω.component 0)
    (hh' : h' ∈ Ω.component 0) (hne : h ≠ h')
    (hY : 1 < Ω.pairSep 0 h h' * (Ω.γ ^ 2 * Real.exp (-Ω.edgeLen 0) +
      (1 - Ω.γ) ^ 2 * Real.exp (-Ω.edgeLen 2) + Ω.γ * (1 - Ω.γ) * (3 - Real.exp (-Ω.edgeLen 1)))) :
    N.Detectable Ω := by
  sorry

/-- **E5: a 3-cycle above a cherry, next to two taxa, that is detectable** (`snaq:detectN`;
refutes the main text's "If any two of the three subtrees defined by the hybridization cycle have
only one taxon, then the hybridization is not detectable"). The network below satisfies A1, with
every edge positive: `γ = 1/2`, hybrid edges and the edge above the cherry `{0, 1}` of length
`log(100/99)`, tree edge `1`. Its hybridization is detectable (`threeCycle_hybridLarge_detectable`):
`π = 99/100`, `Y = 249/200 - e^{-1}/4`, `π Y ≈ 1.141 > 1` and `CF(01|23) = 1 - (2/3) π Y ≈ 0.239`.
The inequality is strict and continuous in the parameters: it holds on an open set of them. -/
theorem threeCycle_hybridLarge_instance :
    let N : Net (Fin 4) := .cycle (1 / 2) (.node (1 / 2) 1 (.leaf 2) (.hyb (Real.log (100 / 99))))
      (.node (1 / 2) 1 (.leaf 3) (.hyb (Real.log (100 / 99)))) (Real.log (100 / 99))
      (.tree 1 (.leaf 0) 1 (.leaf 1))
    N.A1 ∧ ∃ Ω : N.Cycle, Ω.components = [{0, 1}, {2}, {3}] ∧ N.Detectable Ω := by
  sorry

/-- **The sufficient conditions for `k = 3`** (`snaq:idnK`; S1 Text, §2.2), with the hypothesis that
at least two of the three subtrees have two taxa or more (E13: without it the printed conditions do
not suffice; the main text, "It is, if instead at least two subtrees contain more than one taxon"),
for any parameters of the model that satisfy the paper's conditions in place of A1: `t₀ > 0`,
`γ ∈ (0, 1)`, `(1-γ)(1 - e^{-t₁}) ≠ γ((1 - e^{-t₂}) + (1 - e^{-t₀}))` and
`γ(1 - e^{-t₂}) ≠ (1-γ)((1 - e^{-t₀}) + (1 - e^{-t₁}))`, with `t₀ = Ω.edgeLen 1`, `t₁ = Ω.edgeLen 2`
(hybrid edge of `1 - γ`) and `t₂ = Ω.edgeLen 0` (hybrid edge of `γ`); `t₁₀, t₁₁, t₁₂ < ∞` holds
for real lengths. -/
theorem threeCycle_detectable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hS : N.Stochastic) (hk : Ω.size = 3)
    (hbig : 2 ≤ ((Finset.range 3).filter fun i => 2 ≤ (Ω.component i).card).card)
    (ht₀ : 0 < Ω.edgeLen 1) (hγ₀ : 0 < Ω.γ) (hγ₁ : Ω.γ < 1)
    (hc₁ : (1 - Ω.γ) * (1 - Real.exp (-Ω.edgeLen 2)) ≠
      Ω.γ * ((1 - Real.exp (-Ω.edgeLen 0)) + (1 - Real.exp (-Ω.edgeLen 1))))
    (hc₂ : Ω.γ * (1 - Real.exp (-Ω.edgeLen 0)) ≠
      (1 - Ω.γ) * ((1 - Real.exp (-Ω.edgeLen 1)) + (1 - Real.exp (-Ω.edgeLen 2)))) :
    N.Detectable Ω := by
  sorry

/-- **Hybridizations with `k ≥ 4` are detectable** (`snaq:detectN`; main text, "In general,
hybridizations with `k ≥ 4` can be detected if `n ≥ 5`"): under A1, for every parameter. -/
theorem cycle_detectable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle) (hA : N.A1)
    (hk : 4 ≤ Ω.size) : N.Detectable Ω := by
  sorry

/-- **For `k ≥ 5` all the parameters are identifiable** (`snaq:parK`, `snaq:paramsN`; main text,
"If `k ≥ 5`, all the parameters are identifiable"; S1 Text, §3.2-3.3): two networks under A1 with
cycles of the same components and the same quartet CFs have the same inheritance probability, the
same lengths of the tree edges of the cycle, the same lengths of the hybrid edges if the hybrid
component has two taxa or more, and the same separation of every pair of taxa of a component. -/
theorem cycle_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle) (hA : N.A1)
    (hk : 5 ≤ Ω.size) (N₂ : Net X) (Ω₂ : N₂.Cycle) (hA₂ : N₂.A1)
    (hc : Ω₂.components = Ω.components) (h : N.SameCFs N₂) :
    Ω₂.γ = Ω.γ ∧ (∀ m, 1 ≤ m → m ≤ Ω.size - 2 → Ω₂.edgeLen m = Ω.edgeLen m) ∧
      (2 ≤ (Ω.component 0).card →
        Ω₂.edgeLen 0 = Ω.edgeLen 0 ∧ Ω₂.edgeLen (Ω.size - 1) = Ω.edgeLen (Ω.size - 1)) ∧
      ∀ i < Ω.size, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        Ω₂.pairSep i a b = Ω.pairSep i a b := by
  sorry

/-- **A good diamond with a large component next to a hybrid edge is identifiable**
(`snaq:parK`, `snaq:paramsN`; main text, "If `k = 4`, parameters are identifiable if either
`n₀ ≥ 2` (or `n₂`, symmetrically)"; S1 Text, §3.2): for `k = 4`, if the component at position `1`
or `3`, next to a hybrid edge, has two taxa or more, the parameters are identifiable as for
`k ≥ 5`, for every parameter under A1. -/
theorem fourCycle_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1) (hk : Ω.size = 4)
    (hgood : 2 ≤ (Ω.component 1).card ∨ 2 ≤ (Ω.component 3).card)
    (N₂ : Net X) (Ω₂ : N₂.Cycle) (hA₂ : N₂.A1) (hc : Ω₂.components = Ω.components)
    (h : N.SameCFs N₂) :
    Ω₂.γ = Ω.γ ∧ Ω₂.edgeLen 1 = Ω.edgeLen 1 ∧ Ω₂.edgeLen 2 = Ω.edgeLen 2 ∧
      (2 ≤ (Ω.component 0).card → Ω₂.edgeLen 0 = Ω.edgeLen 0 ∧ Ω₂.edgeLen 3 = Ω.edgeLen 3) ∧
      ∀ i < 4, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        Ω₂.pairSep i a b = Ω.pairSep i a b := by
  sorry

/-- **A good diamond with large opposite components is identifiable off a null set**
(`snaq:parK`, `snaq:paramsN`; main text, "If `k = 4`, parameters are identifiable if ... or if both
`n₁` and `n₃ ≥ 2`"; S1 Text, §3.2): for `k = 4`, if the hybrid component and the component
opposite the hybrid node (positions `0` and `2`, the paper's `n₃` and `n₁`) have two taxa or more,
the inheritance probability, the edges of the cycle and the separations are identifiable wherever
`Net.diamondD ≠ 0`. The paper's claim holds in this case in its generic sense, off the zero set of
`Net.diamondD`, which is null (`diamondD_null`). -/
theorem fourCycle_identifiable_of_opposite {X : Type*} [DecidableEq X] (N : Net X)
    (Ω : N.Cycle) (hA : N.A1) (hk : Ω.size = 4) (h0 : 2 ≤ (Ω.component 0).card)
    (h2 : 2 ≤ (Ω.component 2).card)
    (hD : Net.diamondD Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) (Ω.edgeLen 3) ≠ 0)
    (N₂ : Net X) (Ω₂ : N₂.Cycle) (hA₂ : N₂.A1) (hc : Ω₂.components = Ω.components)
    (h : N.SameCFs N₂) :
    Ω₂.γ = Ω.γ ∧ (∀ m < 4, Ω₂.edgeLen m = Ω.edgeLen m) ∧
      ∀ i < 4, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        Ω₂.pairSep i a b = Ω.pairSep i a b := by
  sorry

/-- **The zero set of `Net.diamondD` is null** (`snaq:paramsN`; the paper's generic sense, "all
these conditions are met except on a subset of measure zero"): its set of zeros in the coordinates
`(γ, w₀, w₁, w₂, w₃)` has Lebesgue measure `0`. -/
theorem diamondD_null :
    MeasureTheory.volume {v : Fin 5 → ℝ | Net.diamondD (v 0) (v 1) (v 2) (v 3) (v 4) = 0} = 0 := by
  sorry

/-- **On the zero set of `Net.diamondD` a diamond with one taxon next to each hybrid edge is not
identifiable** (`snaq:parK`): the paper's claim for large opposite components holds off it only. -/
theorem fourCycle_not_identifiable_of_diamondD {X : Type*} [DecidableEq X] (N : Net X)
    (Ω : N.Cycle) (hA : N.A1Pos) (hk : Ω.size = 4) (h1 : (Ω.component 1).card = 1)
    (h3 : (Ω.component 3).card = 1)
    (hD : Net.diamondD Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) (Ω.edgeLen 3) = 0) :
    N.NotIdentifiable Ω := by
  sorry

/-- **For `k = 3` the parameters are not identifiable** (`snaq:parK`, `snaq:paramsN`; main text,
"If `k ≤ 3`, parameters are not identifiable"; S1 Text, §3.2), whatever the sizes of the
components: for every network under A1 with edges of positive length, a network with the same
topology under A1, whose cycle has the same components and another inheritance probability, has
the same quartet CFs. `A1Pos` asks also for positive hybrid edges: the other network lies on the
curve of parameters with the same quartet CFs, near `γ`, along which the two hybrid edges change in
opposite directions (numerically), so that with both of length `0` and two taxa or more below the
hybrid node the curve leaves A1 on both sides of `γ`. -/
theorem threeCycle_not_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1Pos) (hk : Ω.size = 3) : N.NotIdentifiable Ω := by
  sorry

/-- **Bad diamond I: `γ(1 - e^{-t₀})`, `(1-γ)(1 - e^{-t₁})` and the separations of the large
component are identifiable** (`snaq:practical`; main text, "we reparametrized the 3
non-identifable values `(γ,t₁,t₀)` into 2 identifiable ones `(γ(1-e^{-t₀}),(1-γ)(1-e^{-t₁}))`";
S1 Text, §3.1), with `t₀ = Ω.edgeLen 1` and `t₁ = Ω.edgeLen 2`. -/
theorem badDiamond1_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1) (hk : Ω.size = 4) (h0 : (Ω.component 0).card = 1)
    (h1 : (Ω.component 1).card = 1) (h3 : (Ω.component 3).card = 1)
    (h2 : 2 ≤ (Ω.component 2).card) (N₂ : Net X) (Ω₂ : N₂.Cycle) (hA₂ : N₂.A1)
    (hc : Ω₂.components = Ω.components) (h : N.SameCFs N₂) :
    Ω₂.γ * (1 - Real.exp (-Ω₂.edgeLen 1)) = Ω.γ * (1 - Real.exp (-Ω.edgeLen 1)) ∧
      (1 - Ω₂.γ) * (1 - Real.exp (-Ω₂.edgeLen 2)) = (1 - Ω.γ) * (1 - Real.exp (-Ω.edgeLen 2)) ∧
      ∀ a ∈ Ω.component 2, ∀ b ∈ Ω.component 2, a ≠ b → Ω₂.pairSep 2 a b = Ω.pairSep 2 a b := by
  sorry

/-- **Bad diamond I: `(γ, t₀, t₁)` is not identifiable** (`snaq:parK`, `snaq:paramsN`; main text,
"Parameters are not all identifiable in the remaining 2 cases, which we call bad diamonds I and
II"): for `k = 4`, with two taxa or more in the component opposite the hybrid node (position `2`)
and one taxon in each other component, every network under A1 has the quartet CFs of a network of
the same topology under A1 with another inheritance probability. -/
theorem badDiamond1_not_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1) (hk : Ω.size = 4) (h0 : (Ω.component 0).card = 1)
    (h1 : (Ω.component 1).card = 1) (h3 : (Ω.component 3).card = 1)
    (h2 : 2 ≤ (Ω.component 2).card) : N.NotIdentifiable Ω := by
  sorry

/-- **Bad diamond II: not identifiable** (`snaq:parK`, `snaq:paramsN`; S1 Text, §3.2: "6
parameters are needed around the hybridization and we found only 5 algebraically independent
equations"): for `k = 4`, with two taxa or more in the hybrid component and one taxon in each other
component, every network under A1 with edges of positive length has the quartet CFs of a network
of the same topology under A1 with another inheritance probability. `A1Pos` asks also for positive
hybrid edges: the other network lies on the curve of parameters with the same quartet CFs, near
`γ`, and continuity keeps its edges positive. Along that curve the two hybrid edges change in the
same direction (numerically), so the statement is expected under A1 alone. -/
theorem badDiamond2_not_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1Pos) (hk : Ω.size = 4) (h0 : 2 ≤ (Ω.component 0).card)
    (h1 : (Ω.component 1).card = 1) (h2 : (Ω.component 2).card = 1)
    (h3 : (Ω.component 3).card = 1) : N.NotIdentifiable Ω := by
  sorry

/-- **E6: with `t₁₂ = 0` the six other parameters of a good triangle are not identifiable**
(`snaq:practical`; refutes the main text's "we enforced `t₁₂ = 0` to make the other 6 parameters
identifiable", in its sense of generic identifiability, uniqueness off a set of measure zero): on a
nonempty open set of parameters `θ` (`γ = θ 0 ∈ (0, 1)` and positive lengths), another parameter
vector gives `Net.goodTriangle6` with `t₁₂ = 0` the same quartet CFs. -/
theorem goodTriangle_not_identifiable :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ θ ∈ U, (θ 0 < 1 ∧ ∀ i, 0 < θ i) ∧
      ∃ θ', θ' ≠ θ ∧ (θ' 0 < 1 ∧ ∀ i, 0 < θ' i) ∧
        (Net.goodTriangle6 θ 0).SameCFs (Net.goodTriangle6 θ' 0) := by
  sorry

/-- **The cycle of Network 1** (S1 Text, §1.1): for every placement of the root, Network 1 has a
cycle of three components, the cherry `AB` below the hybrid node, then `D` and `C`, with
inheritance probability `γ` and edges `t₄` (the hybrid edge of `γ`), `t₃` and `t₂`. -/
theorem network1_cycle (r : Root1) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    ∃ Ω : (network1 r s γ t₁ t₂ t₃ t₄ p).Cycle, Ω.components = [{0, 1}, {3}, {2}] ∧ Ω.γ = γ ∧
      Ω.edges = [t₄, t₃, t₂] := by
  sorry

/-- **The cycle of Network 3** (S1 Text, §1.1): for every placement of the root, Network 3 has a
cycle of four components, `C` below the hybrid node, then `B`, `A` and `D`, with inheritance
probability `γ` and edges `ℓ₂` (the hybrid edge of `γ`), `t₂`, `t₁` and `ℓ₁`. -/
theorem network3_cycle (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    ∃ Ω : (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).Cycle, Ω.components = [{2}, {1}, {0}, {3}] ∧ Ω.γ = γ ∧
      Ω.edges = [ℓ₂, t₂, t₁, ℓ₁] := by
  sorry

/-- **The cycle of the good triangle**: `Net.goodTriangle6 θ ℓ` has a cycle whose components are
the three cherries, `{0, 1}` below the hybrid node, then `{2, 3}` and `{4, 5}`, with inheritance
probability `θ 0` and edges `θ 3` (the hybrid edge of `θ 0`), `θ 1` and `θ 2`. -/
theorem goodTriangle6_cycle (θ : Fin 6 → ℝ) (ℓ : ℝ) :
    ∃ Ω : (Net.goodTriangle6 θ ℓ).Cycle, Ω.components = [{0, 1}, {2, 3}, {4, 5}] ∧ Ω.γ = θ 0 ∧
      Ω.edges = [θ 3, θ 1, θ 2] := by
  sorry

/-- **A1 for Network 3** (main text, A1, "`t ∈ (0, ∞)` for all tree branches and `γ ∈ (0, 1)`"):
with the root on the internal edge `t₁`, at distance `s` from the node of `A`, Network 3 satisfies
A1 exactly when `γ ∈ (0, 1)`, the tree edges `s`, `t₁ - s`, `t₂` and the pendant edges are
positive, and the hybrid edges `ℓ₁`, `ℓ₂` are nonnegative. -/
theorem network3_A1_iff (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).A1 ↔
      0 < γ ∧ γ < 1 ∧ 0 < s ∧ s < t₁ ∧ 0 < t₂ ∧ 0 ≤ ℓ₁ ∧ 0 ≤ ℓ₂ ∧ ∀ i, 0 < p i := by
  sorry

/-- **The separation of two taxa below a tree node** (S1 Text, §3.2-3.3): for a network
`.tree ℓ₁ M₁ ℓ₂ M₂` with distinct leaf labels and taxa `a` in `M₁` and `a'` in `M₂`, the probability
that their lineages are still apart at the top of an edge of length `b` above its root is `e^{-b}`,
the probability that two lineages do not coalesce along that edge. -/
theorem pairSep_tree {X : Type*} [DecidableEq X] (ℓ₁ ℓ₂ b : ℝ) (M₁ M₂ : Net X)
    (hM : (Net.tree ℓ₁ M₁ ℓ₂ M₂).leaves.Nodup) {a a' : X} (ha : a ∈ M₁.taxa)
    (ha' : a' ∈ M₂.taxa) : (Net.tree ℓ₁ M₁ ℓ₂ M₂).pairSep b a a' = Real.exp (-b) := by
  sorry

/-- **The separation of two taxa of the component of the root** (S1 Text, §3.3): for a network
whose root has a cherry on `a, a'` at the end of an edge `b` and the subnetwork `C` at the end of an
edge `c`, the separation of `a` and `a'` above `C` is `e^{-(b + c)}`, the probability that two
lineages do not coalesce along the path of length `b + c` from the top of `C` to the cherry. -/
theorem rootPairSep_cherry {X : Type*} [DecidableEq X] (p p' b c : ℝ) (C : Net X) {a a' : X}
    (hN : (Net.tree b (.tree p (.leaf a) p' (.leaf a')) c C).leaves.Nodup) :
    (Net.tree b (.tree p (.leaf a) p' (.leaf a')) c C).rootPairSep C a a' =
      Real.exp (-(b + c)) := by
  sorry

end SnaqChallenge
