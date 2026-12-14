module

public import Snaq.Discussion.Independence.Graph
public import Snaq.Discussion.Independence.Process
public import Snaq.Discussion.Independence.Counterexample
public import Phylogenetics.NMSC.Level1.General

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
  and `net_quartets_independent` on the level-1 network terms. The condition is stated on the rooted
  network. It leaves out one case of the semidirected reading: a root whose child is a taxon common
  to both sets, where the other arc leaving the root lies on both subnetworks and on the pendant edge
  of that taxon in the semidirected network; numerically, the quartets are independent there too.
* **Internal edges of the 4-taxon networks** (`IsQuarnetInternalArc`): no arc of `N` lies on an
  internal edge of both induced semidirected 4-taxon networks, an internal edge being one that is not
  pendant (`IsPendantEdge`). With this reading the statement is false (`quarnet_reading_fails`). On
  the tree `indepCxNetwork`, `s₁ = {a, b, c, d}` and `s₂ = {e, f, g, i}` are disjoint and the
  internal edges of their induced quartet trees lie on different arcs. The lineages of `a` and `e`
  can coalesce on an arc that is pendant in both 4-taxon networks, those of `d` and `f` on another,
  and a single coalescence of the two merged lineages then decides both `ad|bc` and `ef|gi`.

The proof (`Snaq.Discussion.Independence.Graph`, `Snaq.Discussion.Independence.Process`): for one
of the two sets, say `s₁`, the least stable ancestor of `s₁` is not the root and no taxon of
`s₂ \ s₁` is below it, so that the arc entering it dominates `s₁` and has nothing else of `s₁ ∪ s₂`
below it. Splitting the process at that arc, the forest at its top either decides the quartet on
`s₁` or is the forest of singletons of `s₁`, and then the three quartet trees on `s₁` are equally
likely, jointly with any outcome on `s₂`; and the law of the quartet on `s₂` does not depend on that
forest.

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

section Independence

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

/-- **Quartets from two 4-taxon sets are independent** (`snaq:indep`; Discussion): under the network
multispecies coalescent with independent inheritance on a binary network, if the taxa of `q₁` and
`q₂` overlap in at most one taxon and their 4-taxon subnetworks share no internal edge of the
network, then the gene tree displays `q₁` independently of whether it displays `q₂`. -/
theorem quartets_independent (N : RootedNetwork V E X) (θ : RootedNetwork.MetricData E)
    (hN : N.IsPhylogenetic) (hB : N.IsBinary) (hθ : N.IsMetric θ) (q₁ q₂ : QuartetTree X)
    (hov : (q₁.taxa ∩ q₂.taxa).card ≤ 1)
    (hsh : ShareNoInternalArc N (q₁.taxa : Set X) (q₂.taxa : Set X)) :
    nmscJointCF N θ 0 q₁ q₂ = nmscCF N θ 0 q₁ * nmscCF N θ 0 q₂ := by
  have hρ : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := ⟨le_rfl, zero_le_one⟩
  rw [Indep.nmscJointCF_eq_eventMass hN hθ hρ q₁ q₂ subset_union_left subset_union_right,
    Indep.nmscCF_eq_eventMass hN hθ hρ q₁ (subset_union_left : q₁.taxa ⊆ q₁.taxa ∪ q₂.taxa),
    Indep.nmscCF_eq_eventMass hN hθ hρ q₂ (subset_union_right : q₂.taxa ⊆ q₁.taxa ∪ q₂.taxa)]
  have h₁ : (q₁.taxa : Set X).Nontrivial :=
    one_lt_card_iff_nontrivial.1 (by rw [q₁.card_taxa]; omega)
  have h₂ : (q₂.taxa : Set X).Nontrivial :=
    one_lt_card_iff_nontrivial.1 (by rw [q₂.card_taxa]; omega)
  have hd₁ : (q₁.taxa \ q₂.taxa).Nonempty := by
    have := card_sdiff_add_card_inter q₁.taxa q₂.taxa
    rw [q₁.card_taxa] at this
    exact card_pos.1 (by omega)
  have hd₂ : (q₂.taxa \ q₁.taxa).Nonempty := by
    have := card_sdiff_add_card_inter q₂.taxa q₁.taxa
    rw [q₂.card_taxa, inter_comm] at this
    exact card_pos.1 (by omega)
  rcases Indep.exists_separating_arc hN hB h₁ h₂ hd₁ hd₂ hsh with ⟨e, hd, hn⟩ | ⟨e, hd, hn⟩
  · exact Indep.eventMass_shows_and hN hθ hρ q₁ q₂ hov hd hn
  · have h := Indep.eventMass_shows_and hN hθ hρ q₂ q₁ (by rwa [inter_comm]) hd hn
    rw [union_comm q₂.taxa q₁.taxa] at h
    rw [mul_comm, ← h]
    exact congrArg _ (funext fun H => propext and_comm)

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
  have key := quartets_independent _ _ (Phylogenetics.Net.toRootedNetwork_isPhylogenetic hN h2)
    (Phylogenetics.Net.toRootedNetwork_isBinary hN h2)
    (Phylogenetics.Net.toRootedNetwork_isMetric hN h2) (quartetTree a b c d h)
    (quartetTree a' b' c' d' h') (by simpa only [quartetTree_taxa] using hov)
    (by simpa only [quartetTree_taxa, coe_insert, coe_singleton] using hsh)
  rw [Phylogenetics.Net.nmscCF_toRootedNetwork hN h2 h,
    Phylogenetics.Net.nmscCF_toRootedNetwork hN h2 h'] at key
  rw [← key]
  unfold nmscJointCF
  refine sum_congr rfl fun G _ => ?_
  rw [Phylogenetics.Net.geneTreeDist_toRootedNetwork hN h2 G]
  exact Indep.ite_congr_iff (and_congr (displays_unroot_quartetTree_iff h).symm
    (displays_unroot_quartetTree_iff h').symm) _ _

end Level1

end Snaq
