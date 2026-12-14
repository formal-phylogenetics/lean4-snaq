module

public import Snaq.Discussion.Independence.Defs
public import Phylogenetics.Network.Semidirected

/-! # Quartets from two 4-taxon sets: pendant edges of an induced network

Criteria for an arc of `N` not to lie on an internal edge of the semidirected network induced on a
set of taxa (`IsQuarnetInternalArc`): its chain in the induced subgraph ends at a taxon
(`not_isQuarnetInternalArc_of_chainReach`), or it leaves the least stable ancestor, whose other arc
has a chain ending at a taxon (`not_isQuarnetInternalArc_of_root`); and a criterion for a vertex of
the induced subgraph to be a chain vertex (`isChainVertex_lsaNetwork`). -/

@[expose] public noncomputable section

namespace Snaq

namespace Indep

open Phylogenetics Finset RootedNetwork

variable {V E X : Type*} {N : RootedNetwork V E X}

/-- A vertex of the induced subgraph with one arc of the subgraph entering it and one leaving it is a
chain vertex. -/
theorem isChainVertex_lsaNetwork (hN : N.IsPhylogenetic) {Y : Set X} (hY : Y.Nontrivial) {v : V}
    (hv : v ∈ N.belowVertices (lsa hN Y hY.nonempty) Y) {p c : E}
    (hpb : p ∈ N.belowArcs (lsa hN Y hY.nonempty) Y)
    (hp : ∀ f ∈ N.belowArcs (lsa hN Y hY.nonempty) Y, N.graph.target f = v ↔ f = p)
    (hcb : c ∈ N.belowArcs (lsa hN Y hY.nonempty) Y)
    (hc : ∀ f ∈ N.belowArcs (lsa hN Y hY.nonempty) Y, N.graph.source f = v ↔ f = c) :
    (lsaNetwork hN Y hY.nonempty).IsChainVertex ⟨v, hv⟩ := by
  constructor
  · rw [DirectedMultigraph.indegree_eq_one_iff]
    refine ⟨⟨p, hpb⟩, fun f => ⟨fun hf => Subtype.ext ((hp f.1 f.2).1 ?_), ?_⟩⟩
    · exact congrArg Subtype.val hf
    · rintro rfl
      exact Subtype.ext ((hp p hpb).2 rfl)
  · rw [DirectedMultigraph.outdegree_eq_one_iff]
    refine ⟨⟨c, hcb⟩, fun f => ⟨fun hf => Subtype.ext ((hc f.1 f.2).1 ?_), ?_⟩⟩
    · exact congrArg Subtype.val hf
    · rintro rfl
      exact Subtype.ext ((hc c hcb).2 rfl)

/-- The target, in the induced network, of an edge whose chain contains the arc `e`. -/
theorem chainEnd_of_isOnChain (hN : N.IsPhylogenetic) {Y : Set X} (hY : Y.Nontrivial)
    {e : N.belowArcs (lsa hN Y hY.nonempty) Y} {g : N.belowArcs (lsa hN Y hY.nonempty) Y}
    (h : (lsaNetwork hN Y hY.nonempty).IsOnChain g e) :
    chainEnd (lsaNetwork_isPhylogenetic hN hY) ((lsaNetwork hN Y hY.nonempty).graph.target g) =
      chainEnd (lsaNetwork_isPhylogenetic hN hY) ((lsaNetwork hN Y hY.nonempty).graph.target e) := by
  rcases h with h | ⟨hcv, hcr⟩
  · rw [h]
  · exact chainEnd_eq_of_chainReach_left _ (hcr.tail ⟨hcv, e, rfl, rfl⟩)

/-- **An arc whose chain ends at a taxon** lies on a pendant edge of the induced network. -/
theorem not_isQuarnetInternalArc_of_chainReach (hN : N.IsPhylogenetic) {Y : Set X}
    (hY : Y.Nontrivial) {e : E} (he : e ∈ N.belowArcs (lsa hN Y hY.nonempty) Y) (x : Y)
    (hx : (lsaNetwork hN Y hY.nonempty).ChainReach
      ((lsaNetwork hN Y hY.nonempty).graph.target ⟨e, he⟩) ((lsaNetwork hN Y hY.nonempty).leaf x)) :
    ¬ IsQuarnetInternalArc N hN Y hY e := by
  rintro ⟨he', g, hnp, hch⟩
  have hM := lsaNetwork_isPhylogenetic hN hY
  refine hnp (Or.inl ⟨x, Subtype.ext ?_⟩)
  change chainEnd hM ((lsaNetwork hN Y hY.nonempty).graph.target g.1) =
    (lsaNetwork hN Y hY.nonempty).leaf x
  rw [chainEnd_of_isOnChain hN hY hch]
  exact chainEnd_eq_of_chainReach hM hx (not_isChainVertex_leaf hM x)

/-- **An arc leaving the least stable ancestor**, of outdegree two in a binary network, lies on a
pendant edge of the induced semidirected network when the chain of the other arc leaving it ends at a
taxon. -/
theorem not_isQuarnetInternalArc_of_root (hN : N.IsPhylogenetic) (hB : N.IsBinary) {Y : Set X}
    (hY : Y.Nontrivial) {e e' : E} (hs : N.graph.source e = lsa hN Y hY.nonempty)
    (he' : e' ∈ N.belowArcs (lsa hN Y hY.nonempty) Y)
    (hs' : N.graph.source e' = lsa hN Y hY.nonempty) (hne : e' ≠ e) (x : Y)
    (hx : (lsaNetwork hN Y hY.nonempty).ChainReach
      ((lsaNetwork hN Y hY.nonempty).graph.target ⟨e', he'⟩)
      ((lsaNetwork hN Y hY.nonempty).leaf x)) :
    ¬ IsQuarnetInternalArc N hN Y hY e := by
  rintro ⟨he₀, g, hnp, hch⟩
  have hM := lsaNetwork_isPhylogenetic hN hY
  have hroot : (lsaNetwork hN Y hY.nonempty).graph.source ⟨e, he₀⟩ =
      (lsaNetwork hN Y hY.nonempty).root := Subtype.ext hs
  have hroot' : (lsaNetwork hN Y hY.nonempty).graph.source ⟨e', he'⟩ =
      (lsaNetwork hN Y hY.nonempty).root := Subtype.ext hs'
  have hg : g.1 = ⟨e, he₀⟩ := by
    rcases hch with h | ⟨hcv, -⟩
    · exact h.symm
    · exact absurd (hroot ▸ hcv) (not_isChainVertex_root hM)
  have hnc' : ¬ (lsaNetwork hN Y hY.nonempty).IsChainVertex
      ((lsaNetwork hN Y hY.nonempty).graph.source ⟨e', he'⟩) := by
    rw [hroot']
    exact not_isChainVertex_root hM
  refine hnp (Or.inr ⟨Subtype.ext ?_, ?_, ⟨⟨e', he'⟩, hnc'⟩, fun h => hne ?_, Subtype.ext ?_,
    x, Subtype.ext ?_⟩)
  · change (lsaNetwork hN Y hY.nonempty).graph.source g.1 = (lsaNetwork hN Y hY.nonempty).root
    rw [hg, hroot]
  · exact (suppress_outdegree hM _).trans (lsaNetwork_outdegree_root hN hB hY)
  · have h' := congrArg (fun z => z.1.1) h
    simp only at h'
    rw [h', hg]
  · exact hroot'
  · change chainEnd hM ((lsaNetwork hN Y hY.nonempty).graph.target ⟨e', he'⟩) =
      (lsaNetwork hN Y hY.nonempty).leaf x
    exact chainEnd_eq_of_chainReach hM hx (not_isChainVertex_leaf hM x)

end Indep

end Snaq
