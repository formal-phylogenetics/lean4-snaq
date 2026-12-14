module

public import Phylogenetics.NMSC.Marginal
public import Phylogenetics.NMSC.Level1.General
public import Phylogenetics.Network.Induced

/-! # Quartets from two 4-taxon sets (Discussion)

The Discussion: "Theory is missing to compare the pseudolikelihoods of different networks, because
of the possible correlation between quartets from different 4-taxon sets. It can be shown, however,
that quartets from two 4-taxon sets `s₁` and `s₂` are independent if `s₁` and `s₂` overlap by at
most one taxon and if the true 4-taxon subnetworks share no internal edges." The paper gives no
proof.

The gene tree of one locus, with one lineage per taxon under the network multispecies coalescent
with independent inheritance (`Phylogenetics.geneTreeDist` at inheritance correlation `0`), displays
one quartet tree on `s₁` and one on `s₂`. Their independence is the statement that the probability
that the gene tree displays both `q₁` (on `s₁`) and `q₂` (on `s₂`), `nmscJointCF`, is the product of
the concordance factors `Phylogenetics.nmscCF`, for all quartet trees `q₁` on `s₁` and `q₂` on `s₂`.

The 4-taxon subnetwork on `s` is the network induced on `s`. Its arcs are the arcs of `N` ancestral
to `s` below the least stable ancestor of `s` (`subnetworkArcs`), and the edges of the induced network
`Phylogenetics.RootedNetwork.inducedNetwork` are chains of these arcs. "Share no internal edges" can
be read in two ways.

* **Internal edges of the network** (`ShareNoInternalArc`): every arc of `N` that lies on both
  subnetworks enters a taxon, so that the two subnetworks share at most the pendant edge of a common
  taxon. With this reading the quartets are independent: `quartets_independent` on binary networks,
  and `net_quartets_independent` on the level-1 network terms.
* **Internal edges of the 4-taxon networks** (`IsQuarnetInternalArc`): no arc of `N` lies on an
  internal edge of both induced semidirected 4-taxon networks, an internal edge being one that is not
  pendant (`IsPendantEdge`). With this reading the statement is false (`quarnet_reading_fails`). On
  the tree `indepCxNetwork`, `s₁ = {a, b, c, d}` and `s₂ = {e, f, g, i}` are disjoint and the
  internal edges of their induced quartet trees lie on different arcs. The lineages of `a` and `e`
  can coalesce on an arc that is pendant in both 4-taxon networks, those of `d` and `f` on another,
  and a single coalescence of the two merged lineages then decides both `ad|bc` and `ef|gi`.

## Main statements

* `quartets_independent`, `net_quartets_independent`: the independence.
* `quarnet_reading_fails`: the counterexample to the other reading.
-/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

universe u

/- The names of the Challenge's definitions in the namespace `Snaq` hide those of `Phylogenetics`. -/
local notation "PNet" => Phylogenetics.Net

/-! ### The 4-taxon subnetworks and their internal edges -/

section Subnetworks

variable {V E X : Type*}

/-- The arcs of the subnetwork of `N` on the taxa `Y` (the 4-taxon subnetwork when `Y` has four
taxa): the arcs ancestral to a taxon of `Y` that leave a vertex below the least stable ancestor of
`Y`. They are the arcs of `RootedNetwork.lsaNetwork`, and the edges of the induced network
`RootedNetwork.inducedNetwork` are chains of them. -/
def subnetworkArcs (N : RootedNetwork V E X) (Y : Set X) : Set E :=
  {e | ∃ l, N.IsLeastStableAncestor Y l ∧ e ∈ N.belowArcs l Y}

/-- The subnetworks of `N` on `Y₁` and on `Y₂` share no internal edge of `N`: every arc on both
enters a taxon. -/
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

/-! ### The independence -/

section Independence

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

open scoped Classical in
/-- The probability that the gene tree displays both the quartet tree `q₁` and the quartet tree
`q₂`, under the network multispecies coalescent with inheritance correlation `ρ`. -/
def nmscJointCF (N : RootedNetwork V E X) (θ : RootedNetwork.MetricData E) (ρ : ℝ)
    (q₁ q₂ : QuartetTree X) : ℝ :=
  ∑ G : Finset (Finset X),
    if Displays (unroot G) q₁ ∧ Displays (unroot G) q₂ then geneTreeDist N θ ρ G else 0

/-- **Quartets from two 4-taxon sets are independent** (`snaq:indep`; Discussion): under the network
multispecies coalescent with independent inheritance on a binary network, if the taxa of `q₁` and
`q₂` overlap in at most one taxon and their 4-taxon subnetworks share no internal edge of the
network, then the gene tree displays `q₁` independently of whether it displays `q₂`. -/
theorem quartets_independent (N : RootedNetwork V E X) (θ : RootedNetwork.MetricData E)
    (hN : N.IsPhylogenetic) (hB : N.IsBinary) (hθ : N.IsMetric θ) (q₁ q₂ : QuartetTree X)
    (hov : (q₁.taxa ∩ q₂.taxa).card ≤ 1)
    (hsh : ShareNoInternalArc N (q₁.taxa : Set X) (q₂.taxa : Set X)) :
    nmscJointCF N θ 0 q₁ q₂ = nmscCF N θ 0 q₁ * nmscCF N θ 0 q₂ := by
  sorry

end Independence

section Level1

variable {X : Type u} [DecidableEq X] {N : PNet X}

/-- **Quartets from two 4-taxon sets are independent, on the level-1 network terms**
(`snaq:indep`; Discussion): for distinct taxa `a, b, c, d` and distinct taxa `a', b', c', d'` of a
well-formed network term, overlapping in at most one taxon, whose 4-taxon subnetworks in the rooted
network of the term share no internal edge of it, the probability that the gene tree displays both
`ab|cd` and `a'b'|c'd'` is `CF(ab|cd) · CF(a'b'|c'd')`. -/
theorem net_quartets_independent [Fintype N.toGraph.Arc] [Fintype N.toGraph.Taxon]
    [DecidableEq N.toGraph.Taxon] (hN : N.WellFormed) (h2 : 2 ≤ N.leaves.length)
    {a b c d a' b' c' d' : N.toGraph.Taxon}
    (h : ({a, b, c, d} : Finset N.toGraph.Taxon).card = 4)
    (h' : ({a', b', c', d'} : Finset N.toGraph.Taxon).card = 4)
    (hov : (({a, b, c, d} : Finset N.toGraph.Taxon) ∩ {a', b', c', d'}).card ≤ 1)
    (hsh : ShareNoInternalArc (Phylogenetics.Net.toRootedNetwork hN h2)
      ({a, b, c, d} : Set N.toGraph.Taxon) {a', b', c', d'}) :
    (∑ G, if geneTreeDisplays G a b c d = true ∧ geneTreeDisplays G a' b' c' d' = true then
        N.geneTreeDist (Subtype.val : N.toGraph.Taxon → X) G else 0) =
      N.quartetCF a.1 b.1 c.1 d.1 * N.quartetCF a'.1 b'.1 c'.1 d'.1 := by
  sorry

end Level1

/-! ### The reading with the internal edges of the 4-taxon networks -/

section Counterexample

/-- The tree of the counterexample, on the taxa `a, b, c, d, e, f, g, i` (`0, …, 7`): the root has
the children `L = ((a, e), (b, c))` and `R = ((d, f), (g, i))`. The vertices are the taxa `0, …, 7`,
the cherries `(a, e) = 8`, `(b, c) = 9`, `(d, f) = 10`, `(g, i) = 11`, then `L = 12`, `R = 13` and
the root `14`. The arcs are, in order: `14 → 12`, `14 → 13`, `12 → 8`, `12 → 9`, `13 → 10`,
`13 → 11`, and the arcs into the taxa `a, e, b, c, d, f, g, i`. -/
def indepCxNetwork : RootedNetwork (Fin 15) (Fin 14) (Fin 8) where
  graph :=
    { source := ![14, 14, 12, 12, 13, 13, 8, 8, 9, 9, 10, 10, 11, 11]
      target := ![12, 13, 8, 9, 10, 11, 0, 4, 1, 2, 3, 5, 6, 7] }
  root := 14
  leaf x := Fin.castLE (by norm_num) x

/-- The parameters of the counterexample: the arcs `L → (a, e)` and `R → (d, f)` above two cherries
have length `5`, the arcs into the taxa length `1`, and the other arcs length `1/100`. All arcs are
tree arcs. -/
def indepCxMetric : RootedNetwork.MetricData (Fin 14) where
  length := ![1 / 100, 1 / 100, 5, 1 / 100, 5, 1 / 100, 1, 1, 1, 1, 1, 1, 1, 1]
  inheritance _ := 1

/-- The quartet tree `ad|bc` of the counterexample. -/
def indepCxQ₁ : QuartetTree (Fin 8) := quartetTree 0 3 1 2 (by decide)

/-- The quartet tree `ef|gi` of the counterexample. -/
def indepCxQ₂ : QuartetTree (Fin 8) := quartetTree 4 5 6 7 (by decide)

/-- **The reading of `snaq:indep` with the internal edges of the 4-taxon networks fails**: on the
binary tree `indepCxNetwork` with the parameters `indepCxMetric`, the taxa of `ad|bc` and of
`ef|gi` are disjoint and no arc lies on an internal edge of both induced 4-taxon networks (the
internal edge of the first is the arc `L → (b, c)`, that of the second the arc `R → (g, i)`), but the
gene tree does not display `ad|bc` independently of `ef|gi`. Numerically, the probability of both is
about `0.164`, and each concordance factor is about `0.340`. -/
theorem quarnet_reading_fails :
    ∃ (hN : indepCxNetwork.IsPhylogenetic) (h₁ : (indepCxQ₁.taxa : Set (Fin 8)).Nontrivial)
      (h₂ : (indepCxQ₂.taxa : Set (Fin 8)).Nontrivial),
      indepCxNetwork.IsBinary ∧ indepCxNetwork.IsLevelOne ∧
      indepCxNetwork.IsMetric indepCxMetric ∧ indepCxQ₁.taxa ∩ indepCxQ₂.taxa = ∅ ∧
      (∀ e, ¬ (IsQuarnetInternalArc indepCxNetwork hN _ h₁ e ∧
        IsQuarnetInternalArc indepCxNetwork hN _ h₂ e)) ∧
      nmscJointCF indepCxNetwork indepCxMetric 0 indepCxQ₁ indepCxQ₂ ≠
        nmscCF indepCxNetwork indepCxMetric 0 indepCxQ₁ *
          nmscCF indepCxNetwork indepCxMetric 0 indepCxQ₂ := by
  sorry

end Counterexample

end Snaq
