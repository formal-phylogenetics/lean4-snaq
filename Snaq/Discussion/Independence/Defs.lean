module

public import Phylogenetics.NMSC.Marginal
public import Phylogenetics.Network.Induced

/-! # Quartets from two 4-taxon sets: definitions

The 4-taxon subnetwork of `N` on a set `s` of taxa is the network induced on `s`. Its arcs are the
arcs of `N` ancestral to `s` below the least stable ancestor of `s` (`subnetworkArcs`), and the
edges of the induced network `Phylogenetics.RootedNetwork.inducedNetwork` are chains of these arcs.

* `ShareNoInternalArc`: two subnetworks share no internal edge of the network.
* `IsPendantEdge`, `IsQuarnetInternalArc`: the internal edges of the induced semidirected 4-taxon
  networks, as arcs of `N`.
* `nmscJointCF`: the probability that the gene tree displays two given quartet trees.
-/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

section Subnetworks

variable {V E X : Type*}

/-- The arcs of the subnetwork of `N` on the taxa `Y` (the 4-taxon subnetwork when `Y` has four
taxa): the arcs ancestral to a taxon of `Y` that leave a vertex below the least stable ancestor of
`Y`. They are the arcs of `RootedNetwork.lsaNetwork`, and the edges of the induced network
`RootedNetwork.inducedNetwork` are chains of them. -/
def subnetworkArcs (N : RootedNetwork V E X) (Y : Set X) : Set E :=
  {e | ∃ l, N.IsLeastStableAncestor Y l ∧ e ∈ N.belowArcs l Y}

/-- The subnetworks of `N` on `Y₁` and on `Y₂` share no internal edge of `N`: every arc on both
enters a taxon. This is the rooted form: when the root of `N` has a taxon `x` as a child and `x`
is common to `Y₁` and `Y₂`, the other arc leaving the root lies on both subnetworks and on the
pendant edge of `x` in the semidirected network, and this definition does not allow it, although
numerically the quartets are independent in that case too. -/
def ShareNoInternalArc (N : RootedNetwork V E X) (Y₁ Y₂ : Set X) : Prop :=
  ∀ e ∈ subnetworkArcs N Y₁, e ∈ subnetworkArcs N Y₂ → ∃ x, N.graph.target e = N.leaf x

/-- The arc `g` of a rooted network lies on a pendant edge of its semidirected network: `g` enters
a taxon, or `g` leaves the root, the root has outdegree two (it is suppressed and its two arcs form
one edge), and the other arc leaving the root enters a taxon. -/
def IsPendantEdge {V' E' Y : Type*} (M : RootedNetwork V' E' Y) (g : E') : Prop :=
  (∃ x, M.graph.target g = M.leaf x) ∨
    (M.graph.source g = M.root ∧ M.graph.outdegree M.root = 2 ∧
      ∃ g', g' ≠ g ∧ M.graph.source g' = M.root ∧ ∃ x, M.graph.target g' = M.leaf x)

/-- The arc `e` of `N` lies on an internal edge of the semidirected network induced on `Y`: on the
chain of arcs (`RootedNetwork.IsOnChain`) of an edge `g` of the induced network
`RootedNetwork.inducedNetwork` that is not pendant (`IsPendantEdge`). -/
def IsQuarnetInternalArc (N : RootedNetwork V E X) (hN : N.IsPhylogenetic) (Y : Set X)
    (hY : Y.Nontrivial) (e : E) : Prop :=
  ∃ he : e ∈ N.belowArcs (RootedNetwork.lsa hN Y hY.nonempty) Y,
    ∃ g, ¬ IsPendantEdge (RootedNetwork.inducedNetwork hN Y hY) g ∧
      (RootedNetwork.lsaNetwork hN Y hY.nonempty).IsOnChain g.1 ⟨e, he⟩

end Subnetworks

section Joint

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

open scoped Classical in
/-- The probability that the gene tree displays both the quartet tree `q₁` and the quartet tree
`q₂`, under the network multispecies coalescent with inheritance correlation `ρ`. -/
def nmscJointCF (N : RootedNetwork V E X) (θ : RootedNetwork.MetricData E) (ρ : ℝ)
    (q₁ q₂ : QuartetTree X) : ℝ :=
  ∑ G : Finset (Finset X),
    if Displays (unroot G) q₁ ∧ Displays (unroot G) q₂ then geneTreeDist N θ ρ G else 0

end Joint

end Snaq
