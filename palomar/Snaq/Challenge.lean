module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Topology.Instances.Matrix

/-! # SNaQ (Solís-Lemus, Ané 2016): the statements of record

C. Solís-Lemus, C. Ané, *Inferring Phylogenetic Networks with Maximum Pseudolikelihood under
Incomplete Lineage Sorting*, PLoS Genet. 12(3) (2016) e1005896,
<https://doi.org/10.1371/journal.pgen.1005896> (arXiv:1509.06075v3, with its S1 Text).

## The model

`Snaq.Net X` is a rooted binary level-1 network on the taxa `X`, described recursively from the
root: a leaf, a tree node with two child edges, or the top node of a cycle with its two sides, the
last edge of each being a hybrid edge (inheritance probabilities `γ` and `1 - γ`). Edge lengths are
in coalescent units. `Snaq.Net.forestDist` is the network multispecies coalescent with independent
inheritance (Meng, Kubatko 2009; Yu, Degnan, Nakhleh 2012): Kingman's coalescent along each edge
(the matrix exponential of its generator on forests of gene lineages), independent forests united at
tree nodes, each lineage taking the hybrid edge of `γ` independently with probability `γ` at a
hybrid node, and an infinite population above the root. `N.quartetCF a b c e` is the probability
that the unrooted gene tree of one lineage from each of `a, b, c, e` has the split `ab|ce`: the
paper's quartet concordance factor `CF_{ab|ce}`.

The paper's networks are semi-directed: the root's position is unknown, and the paper's quartet CFs
do not depend on it. Each network is therefore the family of its rooted networks, one for each edge
that can hold the root (an edge not below a hybrid node) and each point `s` of that edge; all its
other parameters are reals, and the identities hold for all real values. The taxa are `Fin 4`
(`A, B, C, D = 0, 1, 2, 3`) or `Fin 5` (`A, …, E = 0, …, 4`).

## The statements

* `quartetTree_quartetCF_all` (main text, from Allman, Degnan, Rhodes 2011): the quartet CFs of
  the quartet tree `AB|CD` with internal edge `t` are `1 - (2/3)e^{-t}`, `(1/3)e^{-t}`,
  `(1/3)e^{-t}`, wherever the root is.
* `network1_quartetCF`, …, `network5_quartetCF` (S1 Text, §1.1): the quartet CFs of the five
  4-taxon networks with one hybridization, for every placement of the root. Network 3 is stated
  with the labels of `AC|BD` and `AD|BC` exchanged with respect to S1 Text, which has them the wrong
  way round for its figure.
* `subnetwork1`, …, `subnetwork4` (S1 Text, §1.2): each cycle is equivalent, for quartet CFs, to an
  edge of transformed length (Subnetworks 1, 2, 4), or has the CFs of S1 Text written in
  `zᵢ = 1 - e^{-tᵢ}` (Subnetwork 3, with the sign of `2(1-γ)z₁` corrected).
* Detecting a hybridization from four taxa (main text): Networks 2, 4, 5 have the CFs of a quartet
  tree (`network2_treelike`, `network4_treelike`, `network5_treelike`); Network 1 has them exactly
  when its transformed internal length is `≥ 0` (`network1_treelike_iff`), which fails for some
  parameters (`network1_not_treelike`: the main text's claim that every 4-taxon network with a
  cycle of 2 or 3 nodes has the CFs of a tree is false); the 4-cycle is detectable
  (`network3_detectable`); the diamonds of Fig. 4 on four taxa are indistinguishable, and only
  `γᵢ(1 - e^{-tᵢ})` are identifiable (`diamond4_indistinguishable`, `diamond4_x_identifiable`,
  `diamond4_not_identifiable`).
* Five taxa (S1 Text, §2.1, §3.1; main text): the network of S1 Text (a bad diamond I) is
  identifiable from the tree (`badDiamond5_ne_fiveTaxonTree`); its CFs determine
  `x = γ(1 - e^{-t₀})`, `y = (1-γ)(1 - e^{-t₁})` and `t₁₁` but not `(γ, t₀, t₁, t₁₁)`
  (`badDiamond5_reparam_identifiable`, `badDiamond5_not_identifiable`); the good diamond and the bad
  diamond I of Fig. 4 have different quartet CFs on five taxa (`goodDiamond5_ne_badDiamond5`).
  S1 Text concludes that every 5-taxon network with one hybridization and a cycle of `k ≥ 3` nodes
  is generically identifiable from the tree when `tᵢ > 0` and `γ ∈ (0, 1)`; this is false:
  `threeCycle5`, a 3-cycle two of whose subtrees have one taxon, has the quartet CFs of a tree
  with positive lengths for all such parameters (`threeCycle5_not_identifiable`).

`Net.cfTriple N` is `(CF_{AB|CD}, CF_{AC|BD}, CF_{AD|BC})`, and `Net.cf15 N` the 15 quartet CFs of
five taxa in the order `c₁, …, c₁₅` of S1 Text, §3.1. -/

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

/-- The quartet CFs of the three splits of the taxa `0, 1, 2, 3` (`A, B, C, D`):
`(CF_{AB|CD}, CF_{AC|BD}, CF_{AD|BC})`. -/
def Net.cfTriple (N : Net (Fin 4)) : ℝ × ℝ × ℝ :=
  (N.quartetCF 0 1 2 3, N.quartetCF 0 2 1 3, N.quartetCF 0 3 1 2)

/-- The quartets of the taxa `0, …, 4` (`A, …, E`) in the order of S1 Text, §3.1:
`ABCD: AB|CD, AD|BC, AC|BD`; `ABCE: AB|CE, AE|BC, AC|BE`; `ACDE: AC|DE, AD|CE, AE|CD`;
`BCDE: BC|DE, BD|CE, BE|CD`; `ABDE: AB|DE, AD|BE, AE|BD`. The quartet `(a, b, c, e)` is `ab|ce`. -/
def quartets15 : Fin 15 → Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  ![(0, 1, 2, 3), (0, 3, 1, 2), (0, 2, 1, 3), (0, 1, 2, 4), (0, 4, 1, 2), (0, 2, 1, 4),
    (0, 2, 3, 4), (0, 3, 2, 4), (0, 4, 2, 3), (1, 2, 3, 4), (1, 3, 2, 4), (1, 4, 2, 3),
    (0, 1, 3, 4), (0, 3, 1, 4), (0, 4, 1, 3)]

/-- The quartet CFs `c₁, …, c₁₅` of the taxa `0, …, 4`, in the order of `quartets15`. -/
def Net.cf15 (N : Net (Fin 5)) (i : Fin 15) : ℝ :=
  N.quartetCF (quartets15 i).1 (quartets15 i).2.1 (quartets15 i).2.2.1 (quartets15 i).2.2.2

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

/-- The edges of Network 2 that can hold the root. -/
inductive Root2
  /-- the pendant edge of `A`, at distance `s` from `A` -/
  | pendantA
  /-- the pendant edge of `B`, at distance `s` from `B` -/
  | pendantB
  /-- the internal edge `t₁`, at distance `s` from the node of the cherry `AB` -/
  | internal
  /-- the tree edge `t₂` of the cycle, at distance `s` from the node `v` -/
  | cycleEdge
  /-- the pendant edge of `C`, at distance `s` from `C` -/
  | pendantC
  /-- the major hybrid edge (length `ℓ₁`), at distance `s` from the hybrid node -/
  | major
  /-- the minor hybrid edge (length `ℓ₂`), at distance `s` from the hybrid node -/
  | minor

/-- **Network 2** (S1 Text, §1.1): a 3-cycle whose hybrid node is the parent of `D`. The cherry
`AB` hangs from the node `v` (internal edge `t₁`); `v` is the major parent of the hybrid node
(hybrid edge `ℓ₁`, inheritance `1 - γ`) and is joined by the edge `t₂` to the node `w` of `C`, the
minor parent (hybrid edge `ℓ₂`, inheritance `γ`). -/
def network2 (r : Root2) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  let AB : Net (Fin 4) := .tree (p 0) (.leaf 0) (p 1) (.leaf 1)
  let C₀ : Net (Fin 4) := .cycle γ (.node t₂ (p 2) (.leaf 2) (.hyb ℓ₂)) (.hyb ℓ₁) (p 3) (.leaf 3)
  match r with
  | .pendantA => .tree s (.leaf 0) (p 0 - s) (.tree (p 1) (.leaf 1) t₁ C₀)
  | .pendantB => .tree s (.leaf 1) (p 1 - s) (.tree (p 0) (.leaf 0) t₁ C₀)
  | .internal => .tree s AB (t₁ - s) C₀
  | .cycleEdge => .cycle γ (.node (t₂ - s) (p 2) (.leaf 2) (.hyb ℓ₂)) (.node s t₁ AB (.hyb ℓ₁))
      (p 3) (.leaf 3)
  | .pendantC => .tree s (.leaf 2) (p 2 - s)
      (.cycle γ (.hyb ℓ₂) (.node t₂ t₁ AB (.hyb ℓ₁)) (p 3) (.leaf 3))
  | .major => .cycle γ (.node (ℓ₁ - s) t₁ AB (.node t₂ (p 2) (.leaf 2) (.hyb ℓ₂))) (.hyb s)
      (p 3) (.leaf 3)
  | .minor => .cycle γ (.hyb s) (.node (ℓ₂ - s) (p 2) (.leaf 2) (.node t₂ t₁ AB (.hyb ℓ₁)))
      (p 3) (.leaf 3)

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

/-- The edges of Network 4 that can hold the root. -/
inductive Root4
  /-- the pendant edge of `A`, at distance `s` from `A` -/
  | pendantA
  /-- the pendant edge of `B`, at distance `s` from `B` -/
  | pendantB
  /-- the edge `t₁` from the node of the cherry `AB` to the cycle, at distance `s` from the
  node of `AB` -/
  | internal
  /-- the major hybrid edge (length `t₃`), at distance `s` from the hybrid node -/
  | major
  /-- the minor hybrid edge (length `t₄`), at distance `s` from the hybrid node -/
  | minor

/-- **Network 4** (S1 Text, §1.1): a 2-cycle on the internal edge. The cherry `AB` hangs by the edge
`t₁` from the node `x`, which is joined to the hybrid node by two hybrid edges, `t₃` (inheritance
`1 - γ`) and `t₄` (inheritance `γ`); the hybrid node is the parent of the cherry `CD` (edge
`t₂`). -/
def network4 (r : Root4) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  let AB : Net (Fin 4) := .tree (p 0) (.leaf 0) (p 1) (.leaf 1)
  let CD : Net (Fin 4) := .tree (p 2) (.leaf 2) (p 3) (.leaf 3)
  let X₀ : Net (Fin 4) := .cycle γ (.hyb t₄) (.hyb t₃) t₂ CD
  match r with
  | .pendantA => .tree s (.leaf 0) (p 0 - s) (.tree (p 1) (.leaf 1) t₁ X₀)
  | .pendantB => .tree s (.leaf 1) (p 1 - s) (.tree (p 0) (.leaf 0) t₁ X₀)
  | .internal => .tree s AB (t₁ - s) X₀
  | .major => .cycle γ (.node (t₃ - s) t₁ AB (.hyb t₄)) (.hyb s) t₂ CD
  | .minor => .cycle γ (.hyb s) (.node (t₄ - s) t₁ AB (.hyb t₃)) t₂ CD

/-- The edges of Network 5 that can hold the root. -/
inductive Root5
  /-- the pendant edge of `A`, at distance `s` from `A` -/
  | pendantA
  /-- the pendant edge of `B`, at distance `s` from `B` -/
  | pendantB
  /-- the internal edge `t₁`, at distance `s` from the node of `AB` -/
  | internal
  /-- the pendant edge of `D`, at distance `s` from `D` -/
  | pendantD
  /-- the edge of length `a` from the node `v` of `D` to the cycle, at distance `s` from `v` -/
  | edgeC
  /-- the hybrid edge `e₁` (inheritance `γ`), at distance `s` from the hybrid node -/
  | hyb₁
  /-- the hybrid edge `e₂` (inheritance `1 - γ`), at distance `s` from the hybrid node -/
  | hyb₂

/-- **Network 5** (S1 Text, §1.1): a 2-cycle on the pendant edge of `C`. The cherry `AB` hangs by the
internal edge `t₁` from the node `v` of `D`; `v` is joined by an edge of length `a` to the node
`y`, which is joined to the hybrid node by two hybrid edges, `e₁` (inheritance `γ`) and `e₂`
(inheritance `1 - γ`); the hybrid node is the parent of `C` (edge `b`). -/
def network5 (r : Root5) (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  let AB : Net (Fin 4) := .tree (p 0) (.leaf 0) (p 1) (.leaf 1)
  let Y : Net (Fin 4) := .cycle γ (.hyb e₁) (.hyb e₂) b (.leaf 2)
  let V : Net (Fin 4) := .tree (p 3) (.leaf 3) a Y
  match r with
  | .pendantA => .tree s (.leaf 0) (p 0 - s) (.tree (p 1) (.leaf 1) t₁ V)
  | .pendantB => .tree s (.leaf 1) (p 1 - s) (.tree (p 0) (.leaf 0) t₁ V)
  | .internal => .tree s AB (t₁ - s) V
  | .pendantD => .tree s (.leaf 3) (p 3 - s) (.tree t₁ AB a Y)
  | .edgeC => .tree s (.tree t₁ AB (p 3) (.leaf 3)) (a - s) Y
  | .hyb₁ => .cycle γ (.hyb s) (.node (e₁ - s) a (.tree t₁ AB (p 3) (.leaf 3)) (.hyb e₂)) b
      (.leaf 2)
  | .hyb₂ => .cycle γ (.node (e₂ - s) a (.tree t₁ AB (p 3) (.leaf 3)) (.hyb e₁)) (.hyb s) b
      (.leaf 2)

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


/-! ### Relabelling, the other quartet trees, the diamonds of Fig. 4 on four taxa -/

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


/-- **The good diamond of Fig. 4** on `A, B, C, D₁` (taxa `0, 1, 2, 3`, `D₁ = 3`): the 4-cycle
whose hybrid node is the parent of `A`, with parents the node of `B` (hybrid edge of inheritance
`γ₁`) and the node of `D₁` (inheritance `1 - γ₁`), the node of `C` joined to the node of `B` by
`t₁` and to the node of `D₁` by `t₂`. It is Network 3 relabelled. -/
def goodDiamond4 (r : Root3) (s γ₁ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  (network3 r s γ₁ t₂ t₁ ℓ₁ ℓ₂ p).relabel ![2, 1, 0, 3]

/-- **The bad diamond I of Fig. 4** on `A, B, C, D₁`: the 4-cycle whose hybrid node is the parent of
`B`, with parents the node of `A` (inheritance `γ₁`) and the node of `C` (inheritance `1 - γ₁`),
the node of `D₁` joined to the node of `A` by `t₁` and to the node of `C` by `t₂`. -/
def badDiamond4 (r : Root3) (s γ₁ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  (network3 r s γ₁ t₂ t₁ ℓ₁ ℓ₂ p).relabel ![3, 0, 1, 2]


/-- The transformed length of S1 Text for Network 1: `e^{-t̃₁}` of `subnetwork1`. -/
def network1Transform (γ t₂ t₃ t₄ : ℝ) : ℝ :=
  1 + γ * (1 - Real.exp (-t₃)) - γ ^ 2 * (1 - Real.exp (-t₄)) - γ ^ 2 * (1 - Real.exp (-t₃)) -
    (1 - γ) ^ 2 * (1 - Real.exp (-t₂))


/-! ### The 5-taxon networks of the paper

The taxa are `Fin 5`: `A = 0`, `B = 1`, `C = 2`, `D = 3` (`D₁` in Fig. 4), `E = 4` (`D₂`). -/

/-- The edges of the bad diamond I that can hold the root. -/
inductive RootBad5
  /-- the pendant edge of `A`, at distance `s` from `A` -/
  | pendantA
  /-- the edge `t₁` of the cycle, at distance `s` from the node `u` of `A` -/
  | edgeT₁
  /-- the edge `t₀` of the cycle, at distance `s` from the node `w` -/
  | edgeT₀
  /-- the pendant edge of `C`, at distance `s` from `C` -/
  | pendantC
  /-- the edge `t₁₁` from `w` to the cherry `DE`, at distance `s` from `w` -/
  | edgeT₁₁
  /-- the pendant edge of `D`, at distance `s` from `D` -/
  | pendantD
  /-- the pendant edge of `E`, at distance `s` from `E` -/
  | pendantE
  /-- the major hybrid edge (length `ℓ₁`), at distance `s` from the hybrid node -/
  | major
  /-- the minor hybrid edge (length `ℓ₂`), at distance `s` from the hybrid node -/
  | minor

/-- **The 5-taxon network of S1 Text, §2.1** (Fig. S2, left; Table S1), a bad diamond I (Fig. 4,
right, with `D₁ = D`, `D₂ = E`): a 4-cycle whose hybrid node is the parent of `B`. Its major parent
is the node `u` of `A` (hybrid edge `ℓ₁`, inheritance `1 - γ`), its minor parent the node `p` of
`C` (hybrid edge `ℓ₂`, inheritance `γ`); the node `w`, opposite the hybrid node, is joined to `u`
by `t₁`, to `p` by `t₀`, and to the cherry `DE` by `t₁₁`. -/
def badDiamond5 (r : RootBad5) (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) : Net (Fin 5) :=
  let Z : Net (Fin 5) := .tree (p 3) (.leaf 3) (p 4) (.leaf 4)
  let W : Net (Fin 5) := .cycle γ (.node t₀ (p 2) (.leaf 2) (.hyb ℓ₂))
    (.node t₁ (p 0) (.leaf 0) (.hyb ℓ₁)) (p 1) (.leaf 1)
  match r with
  | .pendantA => .tree s (.leaf 0) (p 0 - s)
      (.cycle γ (.node t₁ t₁₁ Z (.node t₀ (p 2) (.leaf 2) (.hyb ℓ₂))) (.hyb ℓ₁) (p 1) (.leaf 1))
  | .edgeT₁ => .cycle γ (.node (t₁ - s) t₁₁ Z (.node t₀ (p 2) (.leaf 2) (.hyb ℓ₂)))
      (.node s (p 0) (.leaf 0) (.hyb ℓ₁)) (p 1) (.leaf 1)
  | .edgeT₀ => .cycle γ (.node (t₀ - s) (p 2) (.leaf 2) (.hyb ℓ₂))
      (.node s t₁₁ Z (.node t₁ (p 0) (.leaf 0) (.hyb ℓ₁))) (p 1) (.leaf 1)
  | .pendantC => .tree s (.leaf 2) (p 2 - s)
      (.cycle γ (.hyb ℓ₂) (.node t₀ t₁₁ Z (.node t₁ (p 0) (.leaf 0) (.hyb ℓ₁))) (p 1) (.leaf 1))
  | .edgeT₁₁ => .tree s W (t₁₁ - s) Z
  | .pendantD => .tree s (.leaf 3) (p 3 - s) (.tree (p 4) (.leaf 4) t₁₁ W)
  | .pendantE => .tree s (.leaf 4) (p 4 - s) (.tree (p 3) (.leaf 3) t₁₁ W)
  | .major => .cycle γ
      (.node (ℓ₁ - s) (p 0) (.leaf 0) (.node t₁ t₁₁ Z (.node t₀ (p 2) (.leaf 2) (.hyb ℓ₂))))
      (.hyb s) (p 1) (.leaf 1)
  | .minor => .cycle γ (.hyb s)
      (.node (ℓ₂ - s) (p 2) (.leaf 2) (.node t₀ t₁₁ Z (.node t₁ (p 0) (.leaf 0) (.hyb ℓ₁))))
      (p 1) (.leaf 1)

/-- The edges of the 5-taxon tree that can hold the root. -/
inductive RootTree5
  /-- the pendant edge of `A`, at distance `s` from `A` -/
  | pendantA
  /-- the pendant edge of `B`, at distance `s` from `B` -/
  | pendantB
  /-- the internal edge `u₁`, at distance `s` from the node of `AB` -/
  | edgeU₁
  /-- the pendant edge of `C`, at distance `s` from `C` -/
  | pendantC
  /-- the internal edge `u₂`, at distance `s` from the node of `C` -/
  | edgeU₂
  /-- the pendant edge of `D`, at distance `s` from `D` -/
  | pendantD
  /-- the pendant edge of `E`, at distance `s` from `E` -/
  | pendantE

/-- **The 5-taxon tree of S1 Text, §2.1** (Fig. S2, right; Table S2): the cherry `AB` joined by `u₁`
to the node of `C`, joined by `u₂` to the cherry `DE`. -/
def fiveTaxonTree (r : RootTree5) (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) : Net (Fin 5) :=
  let AB : Net (Fin 5) := .tree (p 0) (.leaf 0) (p 1) (.leaf 1)
  let DE : Net (Fin 5) := .tree (p 3) (.leaf 3) (p 4) (.leaf 4)
  match r with
  | .pendantA => .tree s (.leaf 0) (p 0 - s) (.tree (p 1) (.leaf 1) u₁ (.tree (p 2) (.leaf 2) u₂ DE))
  | .pendantB => .tree s (.leaf 1) (p 1 - s) (.tree (p 0) (.leaf 0) u₁ (.tree (p 2) (.leaf 2) u₂ DE))
  | .edgeU₁ => .tree s AB (u₁ - s) (.tree (p 2) (.leaf 2) u₂ DE)
  | .pendantC => .tree s (.leaf 2) (p 2 - s) (.tree u₁ AB u₂ DE)
  | .edgeU₂ => .tree s (.tree u₁ AB (p 2) (.leaf 2)) (u₂ - s) DE
  | .pendantD => .tree s (.leaf 3) (p 3 - s) (.tree (p 4) (.leaf 4) u₂ (.tree u₁ AB (p 2) (.leaf 2)))
  | .pendantE => .tree s (.leaf 4) (p 4 - s) (.tree (p 3) (.leaf 3) u₂ (.tree u₁ AB (p 2) (.leaf 2)))

/-- The edges of the good diamond on five taxa that can hold the root. -/
inductive RootGood5
  /-- the pendant edge of `B`, at distance `s` from `B` -/
  | pendantB
  /-- the edge `t₁` of the cycle, at distance `s` from the node `b` of `B` -/
  | edgeT₁
  /-- the pendant edge of `C`, at distance `s` from `C` -/
  | pendantC
  /-- the edge `t₂` of the cycle, at distance `s` from the node `c` of `C` -/
  | edgeT₂
  /-- the edge `t₃` from the node `d` to the cherry `DE`, at distance `s` from `d` -/
  | edgeT₃
  /-- the pendant edge of `D`, at distance `s` from `D` -/
  | pendantD
  /-- the pendant edge of `E`, at distance `s` from `E` -/
  | pendantE
  /-- the hybrid edge from `b` (length `ℓ₁`, inheritance `γ`), at distance `s` from the hybrid
  node -/
  | hyb₁
  /-- the hybrid edge from `d` (length `ℓ₂`, inheritance `1 - γ`), at distance `s` from the
  hybrid node -/
  | hyb₂

/-- **The good diamond of Fig. 4** (left), on `A, B, C, D₁ = D, D₂ = E`: a 4-cycle whose hybrid node is
the parent of `A`. Its parents are the node `b` of `B` (hybrid edge `ℓ₁`, inheritance `γ`) and the
node `d` (hybrid edge `ℓ₂`, inheritance `1 - γ`), which is joined to the cherry `DE` by `t₃`; the node
`c` of `C`, opposite the hybrid node, is joined to `b` by `t₁` and to `d` by `t₂`. -/
def goodDiamond5 (r : RootGood5) (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) : Net (Fin 5) :=
  let DE : Net (Fin 5) := .tree (p 3) (.leaf 3) (p 4) (.leaf 4)
  let D₀ : Net (Fin 5) := .cycle γ (.node t₂ (p 2) (.leaf 2) (.node t₁ (p 1) (.leaf 1) (.hyb ℓ₁)))
    (.hyb ℓ₂) (p 0) (.leaf 0)
  match r with
  | .pendantB => .tree s (.leaf 1) (p 1 - s)
      (.cycle γ (.hyb ℓ₁) (.node t₁ (p 2) (.leaf 2) (.node t₂ t₃ DE (.hyb ℓ₂))) (p 0) (.leaf 0))
  | .edgeT₁ => .cycle γ (.node s (p 1) (.leaf 1) (.hyb ℓ₁))
      (.node (t₁ - s) (p 2) (.leaf 2) (.node t₂ t₃ DE (.hyb ℓ₂))) (p 0) (.leaf 0)
  | .pendantC => .tree s (.leaf 2) (p 2 - s)
      (.cycle γ (.node t₁ (p 1) (.leaf 1) (.hyb ℓ₁)) (.node t₂ t₃ DE (.hyb ℓ₂)) (p 0) (.leaf 0))
  | .edgeT₂ => .cycle γ (.node s (p 2) (.leaf 2) (.node t₁ (p 1) (.leaf 1) (.hyb ℓ₁)))
      (.node (t₂ - s) t₃ DE (.hyb ℓ₂)) (p 0) (.leaf 0)
  | .edgeT₃ => .tree s D₀ (t₃ - s) DE
  | .pendantD => .tree s (.leaf 3) (p 3 - s) (.tree (p 4) (.leaf 4) t₃ D₀)
  | .pendantE => .tree s (.leaf 4) (p 4 - s) (.tree (p 3) (.leaf 3) t₃ D₀)
  | .hyb₁ => .cycle γ (.hyb s)
      (.node (ℓ₁ - s) (p 1) (.leaf 1) (.node t₁ (p 2) (.leaf 2) (.node t₂ t₃ DE (.hyb ℓ₂))))
      (p 0) (.leaf 0)
  | .hyb₂ => .cycle γ
      (.node (ℓ₂ - s) t₃ DE (.node t₂ (p 2) (.leaf 2) (.node t₁ (p 1) (.leaf 1) (.hyb ℓ₁))))
      (.hyb s) (p 0) (.leaf 0)

/-- The edges of the 5-taxon network `threeCycle5` that can hold the root. -/
inductive RootCycle5
  /-- the edge `t₀` of the cycle, at distance `s` from the node `b` of `B` -/
  | edgeT₀
  /-- the pendant edge of `B`, at distance `s` from `B` -/
  | pendantB
  /-- the edge `t₁` from the node `v` to the node `w` of `C`, at distance `s` from `v` -/
  | edgeT₁
  /-- the pendant edge of `C`, at distance `s` from `C` -/
  | pendantC
  /-- the edge `t₂` from `w` to the cherry `DE`, at distance `s` from `w` -/
  | edgeT₂
  /-- the pendant edge of `D`, at distance `s` from `D` -/
  | pendantD
  /-- the pendant edge of `E`, at distance `s` from `E` -/
  | pendantE
  /-- the major hybrid edge (length `ℓ₁`), at distance `s` from the hybrid node -/
  | major
  /-- the minor hybrid edge (length `ℓ₂`), at distance `s` from the hybrid node -/
  | minor

/-- **A 5-taxon network with a 3-cycle** whose three subtrees have `1`, `1` and `3` taxa: the
hybrid node is the parent of `A`; its major parent is the node `v` (hybrid edge `ℓ₁`, inheritance
`1 - γ`), its minor parent the node `b` of `B` (hybrid edge `ℓ₂`, inheritance `γ`), and `v` is
joined to `b` by `t₀` and to the node `w` of `C` by `t₁`; `w` is joined to the cherry `DE` by `t₂`.
Removing either hybrid edge leaves the topology of `fiveTaxonTree`. -/
def threeCycle5 (r : RootCycle5) (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) : Net (Fin 5) :=
  let DE : Net (Fin 5) := .tree (p 3) (.leaf 3) (p 4) (.leaf 4)
  let W : Net (Fin 5) := .tree (p 2) (.leaf 2) t₂ DE
  let V : Net (Fin 5) := .cycle γ (.node t₀ (p 1) (.leaf 1) (.hyb ℓ₂)) (.hyb ℓ₁) (p 0) (.leaf 0)
  match r with
  | .edgeT₀ => .cycle γ (.node s (p 1) (.leaf 1) (.hyb ℓ₂)) (.node (t₀ - s) t₁ W (.hyb ℓ₁))
      (p 0) (.leaf 0)
  | .pendantB => .tree s (.leaf 1) (p 1 - s)
      (.cycle γ (.hyb ℓ₂) (.node t₀ t₁ W (.hyb ℓ₁)) (p 0) (.leaf 0))
  | .edgeT₁ => .tree s V (t₁ - s) W
  | .pendantC => .tree s (.leaf 2) (p 2 - s) (.tree t₂ DE t₁ V)
  | .edgeT₂ => .tree s (.tree (p 2) (.leaf 2) t₁ V) (t₂ - s) DE
  | .pendantD => .tree s (.leaf 3) (p 3 - s) (.tree (p 4) (.leaf 4) t₂ (.tree (p 2) (.leaf 2) t₁ V))
  | .pendantE => .tree s (.leaf 4) (p 4 - s) (.tree (p 3) (.leaf 3) t₂ (.tree (p 2) (.leaf 2) t₁ V))
  | .major => .cycle γ (.node (ℓ₁ - s) t₁ W (.node t₀ (p 1) (.leaf 1) (.hyb ℓ₂))) (.hyb s)
      (p 0) (.leaf 0)
  | .minor => .cycle γ (.hyb s) (.node (ℓ₂ - s) (p 1) (.leaf 1) (.node t₀ t₁ W (.hyb ℓ₁)))
      (p 0) (.leaf 0)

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

/-- **Network 2** (`snaq:net2`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 3-cycle whose hybrid node is the parent of `D` are
`CF_{AB|CD} = (1-γ)(1 - ⅔e^{-t₁}) + γ(1 - ⅔e^{-t₁-t₂})` and
`CF_{AC|BD} = CF_{AD|BC} = (1-γ)⅓e^{-t₁} + γ⅓e^{-t₁-t₂}`. -/
theorem network2_quartetCF (r : Root2) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) ∧
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) ∧
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  sorry

/-- **Network 3** (`snaq:net3`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 4-cycle whose hybrid node is the parent of `C`, with major parent the node of `D` and minor
parent the node of `B`, are
`CF_{AB|CD} = (1-γ)(1 - ⅔e^{-t₁}) + γ⅓e^{-t₂}`, `CF_{AC|BD} = (1-γ)⅓e^{-t₁} + γ⅓e^{-t₂}` and
`CF_{AD|BC} = (1-γ)⅓e^{-t₁} + γ(1 - ⅔e^{-t₂})`.

Correction of a misprint: S1 Text gives the formulas of `CF_{AC|BD}` and `CF_{AD|BC}` the other way
round. In its figure, the minor parent of the hybrid node lies on the pendant edge of `B`, so the
displayed tree of the minor hybrid edge has `B` and `C` as sisters, and its split `AD|BC` gets
`γ(1 - ⅔e^{-t₂})`. -/
theorem network3_quartetCF (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) ∧
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) ∧
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) := by
  sorry

/-- **Network 4** (`snaq:net4`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 2-cycle on the internal edge, whose hybrid node is the parent of the cherry `CD`, are
`CF_{AB|CD} = (1-γ)²(1 - ⅔e^{-t₁-t₂-t₃}) + 2γ(1-γ)(1 - ⅔e^{-t₁-t₂}) + γ²(1 - ⅔e^{-t₁-t₂-t₄})` and
`CF_{AC|BD} = CF_{AD|BC} = (1-γ)²⅓e^{-t₁-t₂-t₃} + 2γ(1-γ)⅓e^{-t₁-t₂} + γ²⅓e^{-t₁-t₂-t₄}`. -/
theorem network4_quartetCF (r : Root4) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
        (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₄)) ∧
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
        (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) ∧
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
        (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  sorry

/-- **Network 5** (`snaq:net5`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 2-cycle on the pendant edge of `C` are those of the quartet tree `AB|CD` with internal edge
`t₁`: `CF_{AB|CD} = 1 - ⅔e^{-t₁}`, `CF_{AC|BD} = CF_{AD|BC} = ⅓e^{-t₁}`. -/
theorem network5_quartetCF (r : Root5) (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
        1 - 2 / 3 * Real.exp (-t₁) ∧
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
        1 / 3 * Real.exp (-t₁) ∧
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
        1 / 3 * Real.exp (-t₁) := by
  sorry

/-- **Subnetwork 1** (`snaq:sub1`; S1 Text, §1.2). If
`e^{-t̃₁} = 1 + γz₃ - γ²z₄ - γ²z₃ - (1-γ)²z₂` (`zᵢ = 1 - e^{-tᵢ}`), Network 1 and the quartet tree
`AB|CD` with internal edge `t₁ + t̃₁` have the same quartet CFs, for every placement of the root on
either. -/
theorem subnetwork1 (r : Root1) (r' : RootTree) (s s' γ t₁ t₂ t₃ t₄ τ : ℝ) (p p' : Fin 4 → ℝ)
    (ht : exp (-τ) = 1 + γ * (1 - exp (-t₃)) - γ ^ 2 * (1 - exp (-t₄)) -
      γ ^ 2 * (1 - exp (-t₃)) - (1 - γ) ^ 2 * (1 - exp (-t₂))) :
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 1 2 3 ∧
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 2 1 3 ∧
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 := by
  sorry

/-- **Subnetwork 2** (`snaq:sub2`; S1 Text, §1.2). If `e^{-t̃₁} = 1 - γz₂`, Network 2 and the quartet
tree `AB|CD` with internal edge `t₁ + t̃₁` have the same quartet CFs. -/
theorem subnetwork2 (r : Root2) (r' : RootTree) (s s' γ t₁ t₂ ℓ₁ ℓ₂ τ : ℝ) (p p' : Fin 4 → ℝ)
    (ht : exp (-τ) = 1 - γ * (1 - exp (-t₂))) :
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 1 2 3 ∧
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 2 1 3 ∧
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 := by
  sorry

/-- **Subnetwork 3** (`snaq:sub3`; S1 Text, §1.2), with the misprints corrected: with
`zᵢ = 1 - e^{-tᵢ}`, the quartet CFs of Network 3 are `3CF_{AB|CD} = 1 + 2(1-γ)z₁ - γz₂`,
`3CF_{AC|BD} = 1 - (1-γ)z₁ - γz₂` and `3CF_{AD|BC} = 1 + 2γz₂ - (1-γ)z₁`. -/
theorem subnetwork3 (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    3 * (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 + 2 * (1 - γ) * (1 - exp (-t₁)) - γ * (1 - exp (-t₂)) ∧
    3 * (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 - (1 - γ) * (1 - exp (-t₁)) - γ * (1 - exp (-t₂)) ∧
    3 * (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 + 2 * γ * (1 - exp (-t₂)) - (1 - γ) * (1 - exp (-t₁)) := by
  sorry

/-- **Subnetwork 4** (`snaq:sub4`; S1 Text, §1.2). If `e^{-t̃₁} = e^{-t₂}[1 - γ²z₄ - (1-γ)²z₃]`,
Network 4 and the quartet tree `AB|CD` with internal edge `t₁ + t̃₁` have the same quartet CFs. -/
theorem subnetwork4 (r : Root4) (r' : RootTree) (s s' γ t₁ t₂ t₃ t₄ τ : ℝ) (p p' : Fin 4 → ℝ)
    (ht : exp (-τ) = exp (-t₂) * (1 - γ ^ 2 * (1 - exp (-t₄)) - (1 - γ) ^ 2 * (1 - exp (-t₃)))) :
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 1 2 3 ∧
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 2 1 3 ∧
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 := by
  sorry

/-- **Network 2 has the quartet CFs of a tree** (`snaq:undetect4`): for `γ ∈ [0, 1]` and lengths
`t₁, t₂ ≥ 0`, there is `τ` with `t₁ + τ ≥ 0` (`τ = t̃₁` of `subnetwork2`) such that Network 2 and
the quartet tree `AB|CD` with internal edge `t₁ + τ` have the same quartet CFs. -/
theorem network2_treelike (r : Root2) (r' : RootTree) (s s' γ t₁ t₂ ℓ₁ ℓ₂ : ℝ)
    (p p' : Fin 4 → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    ∃ τ, 0 ≤ t₁ + τ ∧
      (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 1 2 3 ∧
      (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 2 1 3 ∧
      (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 := by
  sorry

/-- **Network 4 has the quartet CFs of a tree** (`snaq:undetect4`): for `γ ∈ [0, 1]` and lengths
`≥ 0`, there is `τ` with `t₁ + τ ≥ 0` such that Network 4 and the quartet tree with internal edge
`t₁ + τ` have the same quartet CFs. -/
theorem network4_treelike (r : Root4) (r' : RootTree) (s s' γ t₁ t₂ t₃ t₄ : ℝ)
    (p p' : Fin 4 → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (ht₄ : 0 ≤ t₄) :
    ∃ τ, 0 ≤ t₁ + τ ∧
      (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 1 2 3 ∧
      (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 2 1 3 ∧
      (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 := by
  sorry

/-- **Network 5 has the quartet CFs of a tree** (`snaq:undetect4`): those of the quartet tree with
internal edge `t₁`. -/
theorem network5_treelike (r : Root5) (r' : RootTree) (s s' γ t₁ a b e₁ e₂ : ℝ)
    (p p' : Fin 4 → ℝ) :
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
        (quartetTree r' s' t₁ p').quartetCF 0 1 2 3 ∧
      (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
        (quartetTree r' s' t₁ p').quartetCF 0 2 1 3 ∧
      (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
        (quartetTree r' s' t₁ p').quartetCF 0 3 1 2 := by
  sorry

/-- **When Network 1 is tree-like** (`snaq:undetect4`, corrected). For `γ ∈ [0, 1]` and `t₃ ≥ 0`, Network 1 has the quartet CFs of
the quartet tree `AB|CD` with some internal edge `t ≥ 0` if and only if
`e^{-t₁} e^{-t̃₁} ≤ 1`, that is, `t₁ + t̃₁ ≥ 0` for the transformed length of S1 Text; then
`t = t₁ + t̃₁`. -/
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

/-- **Network 1 is not always tree-like** (`snaq:undetect4`, a finding: the main text's "the same holds true for all
4-taxon networks with `k = 2` or `3`" and the "type 1" equivalence of Subnetwork 1 in S1 Text
fail). With `γ = 1/2`, `t₁ = log(10/9)`, `t₃ = log 2` and hybrid edges of length `0` (A1 holds:
the tree edges `t₁, t₃` are positive), Network 1 has the quartet CFs `13/40, 27/80, 27/80`, for
every placement of the root. No quartet tree has them: not `AB|CD` with internal edge `≥ 0`, whose
two equal CFs are at most `1/3`, and not `AC|BD` or `AD|BC`, with any internal edge. The
transformed length of S1 Text has `e^{-t̃₁} = 9/8`, so that `t₁ + t̃₁ < 0`. -/
theorem network1_not_treelike (r : Root1) (s : ℝ) (p : Fin 4 → ℝ) :
    (network1 r s (1 / 2) (log (10 / 9)) 0 (log 2) 0 p).quartetCF 0 1 2 3 = 13 / 40 ∧
    (network1 r s (1 / 2) (log (10 / 9)) 0 (log 2) 0 p).quartetCF 0 2 1 3 = 27 / 80 ∧
    (network1 r s (1 / 2) (log (10 / 9)) 0 (log 2) 0 p).quartetCF 0 3 1 2 = 27 / 80 ∧
    (∀ (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ), 0 ≤ t →
      (quartetTree r' s' t p').quartetCF 0 2 1 3 ≠ 27 / 80) ∧
    (∀ (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ),
      (quartetTreeAC r' s' t p').quartetCF 0 1 2 3 ≠ 13 / 40 ∨
        (quartetTreeAC r' s' t p').quartetCF 0 3 1 2 ≠ 27 / 80) ∧
    (∀ (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ),
      (quartetTreeAD r' s' t p').quartetCF 0 1 2 3 ≠ 13 / 40 ∨
        (quartetTreeAD r' s' t p').quartetCF 0 2 1 3 ≠ 27 / 80) ∧
    network1Transform (1 / 2) 0 (log 2) 0 = 9 / 8 ∧
    log (10 / 9) + -log (network1Transform (1 / 2) 0 (log 2) 0) < 0 := by
  sorry

/-- **The 4-cycle is detectable from four taxa** (`snaq:detect4`). Under A1 (`γ ∈ (0, 1)`,
`t₁, t₂ > 0`), no quartet tree with internal edge `t ≥ 0`, of any of the three topologies, has the
quartet CFs of Network 3: `CF_{AC|BD}` is below `1/3` and below the two other CFs, while the tree
`AB|CD` has `CF_{AC|BD} = CF_{AD|BC}`, the tree `AC|BD` has `CF_{AC|BD} ≥ 1/3`, and the tree
`AD|BC` has `CF_{AB|CD} = CF_{AC|BD}`. -/
theorem network3_detectable (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ)
    (ht : 0 ≤ t) :
    (quartetTree r' s' t p').cfTriple ≠ (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).cfTriple ∧
    (quartetTreeAC r' s' t p').cfTriple ≠ (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).cfTriple ∧
    (quartetTreeAD r' s' t p').cfTriple ≠ (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).cfTriple := by
  sorry

/-- **The diamonds of Fig. 4 are indistinguishable from four taxa** (`snaq:diamond4`): with the same
parameters, the good diamond and the bad diamond I have the same quartet CFs. -/
theorem diamond4_indistinguishable (r r' : Root3) (s s' γ₁ t₁ t₂ ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ)
    (p p' : Fin 4 → ℝ) :
    (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (badDiamond4 r' s' γ₁ t₁ t₂ ℓ₁' ℓ₂' p').quartetCF 0 1 2 3 ∧
      (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (badDiamond4 r' s' γ₁ t₁ t₂ ℓ₁' ℓ₂' p').quartetCF 0 2 1 3 ∧
      (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (badDiamond4 r' s' γ₁ t₁ t₂ ℓ₁' ℓ₂' p').quartetCF 0 3 1 2 := by
  sorry

/-- **`γᵢ(1 - e^{-tᵢ})` are identifiable from four taxa** (`snaq:diamond4`): the quartet CFs of the
good diamond (or of the bad diamond I) determine `x₁ = γ₁(1 - e^{-t₁})` and
`x₂ = (1 - γ₁)(1 - e^{-t₂})`. -/
theorem diamond4_x_identifiable (r : Root3) (s γ₁ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    let N := goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p
    γ₁ * (1 - exp (-t₁)) = N.quartetCF 0 1 2 3 - N.quartetCF 0 2 1 3 ∧
      (1 - γ₁) * (1 - exp (-t₂)) = N.quartetCF 0 3 1 2 - N.quartetCF 0 2 1 3 := by
  sorry

/-- **`(γ₁, t₁, t₂)` is not identifiable from four taxa** (`snaq:diamond4`): for every parameter
`(γ₁, t₁, t₂)` satisfying A1 there is another one satisfying A1, with a different `γ₁`, that gives
the good diamond (and the bad diamond I) the same quartet CFs. -/
theorem diamond4_not_identifiable (γ₁ t₁ t₂ : ℝ) (hγ₀ : 0 < γ₁) (hγ₁ : γ₁ < 1) (ht₁ : 0 < t₁)
    (ht₂ : 0 < t₂) :
    ∃ γ₁' t₁' t₂', γ₁' ≠ γ₁ ∧ 0 < γ₁' ∧ γ₁' < 1 ∧ 0 < t₁' ∧ 0 < t₂' ∧
      ∀ (r r' : Root3) (s s' ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ) (p p' : Fin 4 → ℝ),
        (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
            (goodDiamond4 r' s' γ₁' t₁' t₂' ℓ₁' ℓ₂' p').quartetCF 0 1 2 3 ∧
          (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
            (goodDiamond4 r' s' γ₁' t₁' t₂' ℓ₁' ℓ₂' p').quartetCF 0 2 1 3 ∧
          (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
            (goodDiamond4 r' s' γ₁' t₁' t₂' ℓ₁' ℓ₂' p').quartetCF 0 3 1 2 := by
  sorry

/-- **The 5-taxon network is identifiable from the tree** (`snaq:id5`; S1 Text, §2.1). For `γ > 0`
and `t₀ > 0`, the 5-taxon network and the 5-taxon tree, with any lengths and any placements of the
roots, do not have the same quartet CFs: on `ABCD`, the tree has `CF_{AC|BD} = CF_{AD|BC}`, and
the network has `CF_{AD|BC} - CF_{AC|BD} = γ(1 - e^{-t₀})`. -/
theorem badDiamond5_ne_fiveTaxonTree (r : RootBad5) (r' : RootTree5) (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ s' u₁ u₂ : ℝ)
    (p p' : Fin 5 → ℝ) (hγ : 0 < γ) (ht₀ : 0 < t₀) :
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).cf15 ≠ (fiveTaxonTree r' s' u₁ u₂ p').cf15 := by
  sorry

/-- **`x`, `y` and `t₁₁` are identifiable** (`snaq:par5`): the quartet CFs of the 5-taxon network
determine `x = γ(1 - e^{-t₀})`, `y = (1 - γ)(1 - e^{-t₁})` and `e^{-t₁₁}`. -/
theorem badDiamond5_reparam_identifiable (r : RootBad5) (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ)
    (p : Fin 5 → ℝ) :
    let c := (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF
    γ * (1 - exp (-t₀)) = c 0 3 1 2 - c 0 2 1 3 ∧
      (1 - γ) * (1 - exp (-t₁)) = c 0 1 2 3 - c 0 2 1 3 ∧ exp (-t₁₁) = 3 * c 0 3 2 4 := by
  sorry

/-- **`(γ, t₀, t₁, t₁₁)` is not identifiable** (`snaq:par5`; S1 Text, §3.1): for every parameter
satisfying A1 there is another one satisfying A1, with a different `γ`, that gives the 5-taxon
network the same quartet CFs. -/
theorem badDiamond5_not_identifiable (γ t₀ t₁ t₁₁ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (ht₀ : 0 < t₀)
    (ht₁ : 0 < t₁) :
    ∃ γ' t₀' t₁', γ' ≠ γ ∧ 0 < γ' ∧ γ' < 1 ∧ 0 < t₀' ∧ 0 < t₁' ∧
      ∀ (r r' : RootBad5) (s s' ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ) (p p' : Fin 5 → ℝ),
        (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).cf15 =
          (badDiamond5 r' s' γ' t₀' t₁' t₁₁ ℓ₁' ℓ₂' p').cf15 := by
  sorry

/-- **The direction of the hybridization is identifiable from five taxa** (`snaq:direction`; main
text). With `D₂` sampled, the good diamond and the bad diamond I of Fig. 4 do not have the same
quartet CFs, for any parameters of the bad diamond and all parameters of the good diamond with
`γ ∈ (0, 1)` and `t₂ > 0`. The quartet CFs of `ABCD`, `ACDE` and `BCDE` would force
`γ(1 - γ)(1 - e^{-t₂})² = 0`. -/
theorem goodDiamond5_ne_badDiamond5 (r : RootGood5) (r' : RootBad5) (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ)
    (s' γ' t₀' t₁' t₁₁' ℓ₁' ℓ₂' : ℝ) (p p' : Fin 5 → ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ht₂ : 0 < t₂) :
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).cf15 ≠
      (badDiamond5 r' s' γ' t₀' t₁' t₁₁' ℓ₁' ℓ₂' p').cf15 := by
  sorry

/-- **A 5-taxon network with a 3-cycle that is not identifiable from the tree** (finding on
`snaq:id5all`; S1 Text, §2.1). For all parameters of `threeCycle5` with `γ ∈ (0, 1)` and positive
tree edges `t₀`, `t₁`, `t₂`, there are positive lengths `u₁`, `u₂` for which `fiveTaxonTree`, the tree
obtained by removing either hybrid edge, has the same quartet CFs, whatever the placements of the
roots. S1 Text concludes that every 5-taxon network with one hybridization and `k ≥ 3` is
generically identifiable from the tree under these conditions. -/
theorem threeCycle5_not_identifiable (γ t₀ t₁ t₂ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (ht₀ : 0 < t₀)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ 0 < u₂ ∧ ∀ (r : RootCycle5) (r' : RootTree5) (s ℓ₁ ℓ₂ s' : ℝ)
      (p p' : Fin 5 → ℝ),
      (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).cf15 = (fiveTaxonTree r' s' u₁ u₂ p').cf15 := by
  sorry

end SnaqChallenge
