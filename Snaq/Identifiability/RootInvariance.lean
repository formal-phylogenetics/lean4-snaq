module

public import Banos2019.Quartet.Reduction
public import Banos2019.Bridge.Quartet
public import Banos2019.Network.SuppressMetric
public import Phylogenetics.NMSC.Level1.General
public import Phylogenetics.Network.Level1.Digraph.Basic
public import Snaq.Model

/-! # Quartet CFs do not depend on the root (main text, "Detecting the presence of a
hybridization")

The main text: "We already know that quartet CFs do not depend on the root placement, so the
rooted network is not identifiable and we only consider semi-directed networks"
(`snaq:rootinv`). For trees this is Allman, Degnan, Rhodes 2011; for the 4-taxon networks of S1
Text the formulas (`Snaq.network3_quartetCF` and the others of `Snaq/Quartets/`) hold for every
placement of the root. On `n` taxa the paper gives no argument. `Snaq.quartetCF_root_invariant`
proves it by the argument of Baños 2019: two networks whose metric semidirected networks `N⁻`
(Baños 2019, Definitions 5 and 6) are isomorphic have the same quartet CFs.

* `nmscCF_eq_of_sdMetricIso`: for binary level-1 metric networks of `Phylogenetics.RootedNetwork`.
  The CFs of four taxa `s` are those of the induced LSA network `Q⊕_s` (Theorem 2 of Baños 2019),
  and they depend only on the metric unrooted network `Q⁻_s = (N⊕_s)⁻` (Proposition 5). The
  networks `Q⁻_s` of the two networks are isomorphic: `(N⊕_s)⁻ ≅ (N⁺_s)⁻`
  (`nonempty_sdMetricIso_unrooted_inducedRooted`, the metric form of
  `Banos2019.nonempty_sdIso_unrooted_inducedRooted`), `(N⁺_s)⁻ ≅ (N⁻)_s` (Proposition 1, with
  the metrics), and an isomorphism of `N₁⁻` with `N₂⁻` gives one of `(N₁⁻)_s` with `(N₂⁻)_s`
  (`sdMetricIso_inducedUnrooted`).
* `isLevelOne_toMultigraph`: the multigraph of a binary level-1 digraph, such as the graph of a
  network term, is level-1 in the sense of Baños 2019 (Definition 12, no two cycles of the
  multigraph share an edge); the digraph's level-1 property
  (`Phylogenetics.MetricDigraph.IsLevel1`) is on the cycles of its undirected graph.
* `quartetCF_root_invariant`: the statement on network terms (`Phylogenetics.Net`), whose quartet
  CFs are those of the general coalescent on their rooted networks
  (`Phylogenetics.Net.nmscCF_toRootedNetwork`).
* `network3_internal_quartetCF`: the hypothesis of `quartetCF_root_invariant` holds for Network 3
  of S1 Text with the root at two different points of its internal edge
  (`network3_internal_sdMetricIso`), so the statement applies to rooted networks that differ. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Phylogenetics.RootedNetwork Banos2019

/-! ### Metric induced unrooted networks -/

section Induced

variable {V E V' E' X : Type*}

/-- An isomorphism of metric semidirected networks gives isomorphic metric induced unrooted
networks (Definition 10 of Baños 2019). -/
def sdMetricIso_inducedUnrooted [Finite E] {G : SemidirectedNetwork V E X} {θ : MetricData E}
    {G' : SemidirectedNetwork V' E' X} {θ' : MetricData E'} (ι : SDMetricIso G θ G' θ')
    (Z : Set X) :
    SDMetricIso (inducedUnrooted G Z) (inducedUnrootedMetric G Z θ) (inducedUnrooted G' Z)
      (inducedUnrootedMetric G' Z θ') :=
  SDMetricIso.suppress (G := restrict G (trekEdges G Z) Z) (θ := restrictMetric θ _)
    (G' := restrict G' (trekEdges G' Z) Z) (θ' := restrictMetric θ' _)
    { toSDIso := ι.toSDIso.restrict (ι.mem_trekEdges_iff Z) Z
      length := fun f => ι.length f.1
      inheritance := fun f hf => ι.inheritance f.1 hf }

end Induced

/-! ### The chains below the LSA of a set of taxa -/

section Chains

variable {V E X : Type*} {N : RootedNetwork V E X} (hN : IsBinaryRootedNetwork N) {Z : Set X}
  (hZ : Z.Nontrivial)

/-- A chain of the network below `LSA(Z)` is a chain of the ancestral network on `Z`. -/
theorem lsaNetwork_chainReach_ancestral {a b : N.belowVertices (lsa hN.1 Z hZ.nonempty) Z}
    (h : (lsaNetwork hN.1 Z hZ.nonempty).ChainReach a b) :
    (N.ancestralNetwork Z hZ.nonempty hN.1.root_reaches).ChainReach ⟨a.1, a.2.2⟩ ⟨b.1, b.2.2⟩ := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    refine ih.tail ⟨?_, ?_⟩
    · obtain ⟨_, h⟩ := (lsaNetwork_isChainVertex_iff hN hZ b).mp hbc.1
      exact h
    · exact (N.ancestralGraph_adj_iff Z _ _).mpr ((belowNetwork_adj_iff).mp hbc.2)

/-- A chain of the ancestral network on `Z` from a node below `LSA(Z)` stays below `LSA(Z)`, and is
a chain of the network below `LSA(Z)`. -/
theorem ancestral_chainReach_lsaNetwork (a : N.belowVertices (lsa hN.1 Z hZ.nonempty) Z)
    {y : N.AncestralVertex Z}
    (h : (N.ancestralNetwork Z hZ.nonempty hN.1.root_reaches).ChainReach ⟨a.1, a.2.2⟩ y) :
    ∃ hy : N.graph.Reaches (lsa hN.1 Z hZ.nonempty) y.1,
      (lsaNetwork hN.1 Z hZ.nonempty).ChainReach a ⟨y.1, hy, y.2⟩ := by
  induction h with
  | refl => exact ⟨a.2.1, .refl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨hy, hr⟩ := ih
    have hadj : N.graph.Adj y.1 z.1 := (N.ancestralGraph_adj_iff Z _ _).mp hyz.2
    refine ⟨hy.tail hadj, hr.tail ⟨?_, (belowNetwork_adj_iff).mpr hadj⟩⟩
    exact (lsaNetwork_isChainVertex_iff hN hZ _).mpr ⟨y.2, hyz.1⟩

/-- **Below `LSA(Z)`, the chains of the network below the LSA are those of the ancestral network
on `Z`**, as sets of arcs of `N`. -/
theorem lsaNetwork_isOnChain_iff (f : N.belowArcs (lsa hN.1 Z hZ.nonempty) Z) (g : E) :
    (∃ hg : g ∈ N.belowArcs (lsa hN.1 Z hZ.nonempty) Z,
        (lsaNetwork hN.1 Z hZ.nonempty).IsOnChain f ⟨g, hg⟩) ↔
      g ∈ chainArcs hN.1 hZ.nonempty f.1 := by
  constructor
  · rintro ⟨hg, h | ⟨hc, hr⟩⟩
    · obtain rfl : g = f.1 := congrArg Subtype.val h
      exact ⟨f.2.2, f.2.2, Or.inl rfl⟩
    · obtain ⟨_, hc'⟩ := (lsaNetwork_isChainVertex_iff hN hZ _).mp hc
      exact ⟨f.2.2, hg.2, Or.inr ⟨hc', lsaNetwork_chainReach_ancestral hN hZ hr⟩⟩
  · rintro ⟨hf, hg, h | ⟨hc, hr⟩⟩
    · obtain rfl : g = f.1 := congrArg Subtype.val h
      exact ⟨f.2, Or.inl rfl⟩
    · obtain ⟨hy, hr'⟩ := ancestral_chainReach_lsaNetwork hN hZ
        ((lsaNetwork hN.1 Z hZ.nonempty).graph.target f) hr
      exact ⟨⟨hy, hg⟩, Or.inr ⟨(lsaNetwork_isChainVertex_iff hN hZ _).mpr ⟨_, hc⟩, hr'⟩⟩

/-- **The lengths of `N⊕_Z`** are the sums along the chains of the ancestral network on `Z`. -/
theorem lsaNetwork_suppressMetric_length [hfin : Fintype (N.belowArcs (lsa hN.1 Z hZ.nonempty) Z)]
    (θ : MetricData E)
    (a : {e : N.belowArcs (lsa hN.1 Z hZ.nonempty) Z //
      ¬ (lsaNetwork hN.1 Z hZ.nonempty).IsChainVertex
        ((lsaNetwork hN.1 Z hZ.nonempty).graph.source e)}) :
    ((lsaNetwork hN.1 Z hZ.nonempty).suppressMetric
      (belowMetric (lsa hN.1 Z hZ.nonempty) Z θ)).length a =
      ∑ᶠ b ∈ chainArcs hN.1 hZ.nonempty a.1.1, θ.length b := by
  classical
  unfold RootedNetwork.suppressMetric belowMetric
  simp only
  rw [← finsum_mem_coe_finset, Finset.coe_filter]
  simp only [Finset.mem_univ, true_and]
  rw [← finsum_mem_image (g := Subtype.val) Subtype.val_injective.injOn]
  refine finsum_mem_congr (Set.ext fun b => ?_) fun _ _ => rfl
  rw [← lsaNetwork_isOnChain_iff hN hZ]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.2, hc⟩
  · rintro ⟨hb, h⟩
    exact ⟨⟨b, hb⟩, h, rfl⟩

/-- **The inheritance probabilities of `N⊕_Z`** are the products along the chains of the ancestral
network on `Z`. -/
theorem lsaNetwork_suppressMetric_inheritance
    [hfin : Fintype (N.belowArcs (lsa hN.1 Z hZ.nonempty) Z)]
    (θ : MetricData E)
    (a : {e : N.belowArcs (lsa hN.1 Z hZ.nonempty) Z //
      ¬ (lsaNetwork hN.1 Z hZ.nonempty).IsChainVertex
        ((lsaNetwork hN.1 Z hZ.nonempty).graph.source e)}) :
    ((lsaNetwork hN.1 Z hZ.nonempty).suppressMetric
      (belowMetric (lsa hN.1 Z hZ.nonempty) Z θ)).inheritance a =
      ∏ᶠ b ∈ chainArcs hN.1 hZ.nonempty a.1.1, θ.inheritance b := by
  classical
  unfold RootedNetwork.suppressMetric belowMetric
  simp only
  rw [← finprod_mem_coe_finset, Finset.coe_filter]
  simp only [Finset.mem_univ, true_and]
  rw [← finprod_mem_image (g := Subtype.val) Subtype.val_injective.injOn]
  refine finprod_mem_congr (Set.ext fun b => ?_) fun _ _ => rfl
  rw [← lsaNetwork_isOnChain_iff hN hZ]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.2, hc⟩
  · rintro ⟨hb, h⟩
    exact ⟨⟨b, hb⟩, h, rfl⟩

/-- The isomorphism `belowLSA_inducedRooted_sdIso` maps an arc of `N⁺_Z` to the arc of `N⊕_Z` with
the same arc of `N`. -/
theorem belowLSA_inducedRooted_sdIso_edge_val (e) :
    ((belowLSA_inducedRooted_sdIso hN hZ).edge e).1.1.1 = e.1.1.1.1 := by
  unfold belowLSA_inducedRooted_sdIso SDIso.ofValues
  dsimp only
  exact Equiv.ofInjectiveSubtype_trans_symm_apply
    (fun e' : type_of% e => valCE hN hZ Subtype.val e'.1) _
    (fun d : type_of% ((belowLSA_inducedRooted_sdIso hN hZ).edge e) => d.1.1.1) _ _ _ _ e

/-- **`N⊕_Z` is the part of `N⁺_Z` below its LSA, with the metrics**: `belowLSA_inducedRooted_sdIso`
keeps the lengths and the inheritance probabilities, both being those of the same chains of the
ancestral network on `Z`. -/
def belowLSA_inducedRooted_sdMetricIso [Fintype E] (θ : MetricData E) :
    SDMetricIso (Model.ofRooted (inducedRooted N hN.1 Z hZ.nonempty)).belowLSA.toSD
      (Model.Params.toMetric
        ⟨fun e => (inducedRootedMetric N hN.1 Z hZ.nonempty θ).length e.1,
          fun e => (inducedRootedMetric N hN.1 Z hZ.nonempty θ).inheritance e.1⟩)
      (Model.ofRooted (inducedNetwork hN.1 Z hZ)).belowLSA.toSD
      (Model.Params.toMetric
        ⟨fun e => (inducedMetric hN.1 Z hZ.nonempty θ).length e.1,
          fun e => (inducedMetric hN.1 Z hZ.nonempty θ).inheritance e.1⟩) where
  toSDIso := belowLSA_inducedRooted_sdIso hN hZ
  length e := by
    let _ : Fintype (N.AncestralArc Z) := Fintype.ofFinite _
    change (inducedMetric hN.1 Z hZ.nonempty θ).length
        ((belowLSA_inducedRooted_sdIso hN hZ).edge e).1 =
      (inducedRootedMetric N hN.1 Z hZ.nonempty θ).length e.1
    unfold inducedMetric
    rw [lsaNetwork_suppressMetric_length hN hZ (hfin := Fintype.ofFinite _),
      belowLSA_inducedRooted_sdIso_edge_val hN hZ]
    exact (suppressMetric_length_ancestral hN.1 hZ.nonempty θ e.1.1).symm
  inheritance e _ := by
    let _ : Fintype (N.AncestralArc Z) := Fintype.ofFinite _
    change (inducedMetric hN.1 Z hZ.nonempty θ).inheritance
        ((belowLSA_inducedRooted_sdIso hN hZ).edge e).1 =
      (inducedRootedMetric N hN.1 Z hZ.nonempty θ).inheritance e.1
    unfold inducedMetric
    rw [lsaNetwork_suppressMetric_inheritance hN hZ (hfin := Fintype.ofFinite _),
      belowLSA_inducedRooted_sdIso_edge_val hN hZ]
    exact (suppressMetric_inheritance_ancestral hN.1 hZ.nonempty θ e.1.1).symm

/-- **`(N⁺_Z)⁻` and `(N⊕_Z)⁻` are isomorphic metric networks**: the metric version of
`Banos2019.nonempty_sdIso_unrooted_inducedRooted`. -/
theorem nonempty_sdMetricIso_unrooted_inducedRooted [Fintype E] (θ : MetricData E) :
    Nonempty (SDMetricIso
      (unrooted (inducedRooted N hN.1 Z hZ.nonempty) (inducedRooted_isBinaryRootedNetwork hN hZ)
        hZ.coe_sort)
      (unrootedMetric _ (inducedRooted_isBinaryRootedNetwork hN hZ) hZ.coe_sort
        (inducedRootedMetric N hN.1 Z hZ.nonempty θ))
      (unrooted (inducedNetwork hN.1 Z hZ) (inducedLSA_isBinaryRootedNetwork hN hZ) hZ.coe_sort)
      (unrootedMetric _ (inducedLSA_isBinaryRootedNetwork hN hZ) hZ.coe_sort
        (inducedMetric hN.1 Z hZ.nonempty θ))) := by
  have : Nontrivial Z := hZ.coe_sort
  have hC := inducedRooted_isBinaryRootedNetwork hN hZ
  have hD := inducedLSA_isBinaryRootedNetwork hN hZ
  have := hC.1.finite_arcs
  have := hD.1.finite_arcs
  obtain ⟨uC⟩ := @Model.Network.nonempty_sdMetricIso_unrooted _ _ _
    (Model.ofRooted (inducedRooted N hN.1 Z hZ.nonempty)) hC _ (Fintype.ofFinite _)
    (Model.ofMetric (inducedRootedMetric N hN.1 Z hZ.nonempty θ))
  obtain ⟨uD⟩ := @Model.Network.nonempty_sdMetricIso_unrooted _ _ _
    (Model.ofRooted (inducedNetwork hN.1 Z hZ)) hD _ (Fintype.ofFinite _)
    (Model.ofMetric (inducedMetric hN.1 Z hZ.nonempty θ))
  exact ⟨uC.symm.trans
    ((((Model.ofRooted (inducedRooted N hN.1 Z hZ.nonempty)).belowLSA.suppressMetricIso _).trans
      ((belowLSA_inducedRooted_sdMetricIso hN hZ θ).suppress.trans
        ((Model.ofRooted (inducedNetwork hN.1 Z hZ)).belowLSA.suppressMetricIso _).symm)).trans uD)⟩

end Chains

/-! ### Quartet concordance factors from the unrooted network -/

section Quartets

variable {V₁ E₁ V₂ E₂ T : Type*} [Fintype E₁] [Fintype E₂]

/-- **The induced unrooted quartet networks of two networks with isomorphic metric unrooted networks
are isomorphic**: `Q⁻_s = (N⊕_s)⁻ ≅ (N⁺_s)⁻ ≅ (N⁻)_s` (Proposition 1 of Baños 2019), and an
isomorphism of `N₁⁻` with `N₂⁻` gives one of `(N₁⁻)_s` with `(N₂⁻)_s`. -/
theorem nonempty_sdMetricIso_quartetUnrooted {M₁ : RootedNetwork V₁ E₁ T}
    {M₂ : RootedNetwork V₂ E₂ T} (hb₁ : IsBinaryRootedNetwork M₁) (hb₂ : IsBinaryRootedNetwork M₂)
    {θ₁ : MetricData E₁} {θ₂ : MetricData E₂} (hθ₁ : IsMetricNetwork M₁ θ₁)
    (hθ₂ : IsMetricNetwork M₂ θ₂) (hX : Nontrivial T)
    (hiso : Nonempty (SDMetricIso (unrooted M₁ hb₁ hX) (unrootedMetric M₁ hb₁ hX θ₁)
      (unrooted M₂ hb₂ hX) (unrootedMetric M₂ hb₂ hX θ₂)))
    {s : Finset T} (hs : s.card = 4) :
    Nonempty (SDMetricIso (quartetUnrooted M₁ hb₁ s hs) (quartetUnrootedMetric M₁ hb₁ s hs θ₁)
      (quartetUnrooted M₂ hb₂ s hs) (quartetUnrootedMetric M₂ hb₂ s hs θ₂)) := by
  obtain ⟨ι⟩ := hiso
  have hZ : (s : Set T).Nontrivial := Finset.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p₁⟩ := proposition1_metric hb₁ hX hθ₁ hZ
  obtain ⟨p₂⟩ := proposition1_metric hb₂ hX hθ₂ hZ
  obtain ⟨r₁⟩ := nonempty_sdMetricIso_unrooted_inducedRooted hb₁ hZ θ₁
  obtain ⟨r₂⟩ := nonempty_sdMetricIso_unrooted_inducedRooted hb₂ hZ θ₂
  exact ⟨r₁.symm.trans (p₁.symm.trans ((sdMetricIso_inducedUnrooted ι _).trans (p₂.trans r₂)))⟩

variable [Fintype V₁] [Fintype V₂] [Fintype T] [DecidableEq T]

/-- **The quartet concordance factors depend only on the metric unrooted network** (Theorem 2 and
Propositions 1 and 5 of Baños 2019): two binary level-1 metric networks on the same taxa whose
metric unrooted networks are isomorphic have the same concordance factors. -/
theorem nmscCF_eq_of_sdMetricIso {M₁ : RootedNetwork V₁ E₁ T} {M₂ : RootedNetwork V₂ E₂ T}
    (hb₁ : IsBinaryRootedNetwork M₁) (hb₂ : IsBinaryRootedNetwork M₂) (h1₁ : IsLevelOne M₁.graph)
    (h1₂ : IsLevelOne M₂.graph) {θ₁ : MetricData E₁} {θ₂ : MetricData E₂}
    (hθ₁ : IsMetricNetwork M₁ θ₁) (hθ₂ : IsMetricNetwork M₂ θ₂) (hX : Nontrivial T)
    (hiso : Nonempty (SDMetricIso (unrooted M₁ hb₁ hX) (unrootedMetric M₁ hb₁ hX θ₁)
      (unrooted M₂ hb₂ hX) (unrootedMetric M₂ hb₂ hX θ₂)))
    (q : QuartetTree T) : nmscCF M₁ θ₁ 0 q = nmscCF M₂ θ₂ 0 q := by
  obtain rfl : ‹DecidableEq T› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical
  exact corollary3 hb₁ h1₁ hθ₁ hb₂ h1₂ hθ₂ q.card_taxa
    (nonempty_sdMetricIso_quartetUnrooted hb₁ hb₂ hθ₁ hθ₂ hX hiso q.card_taxa) q rfl

end Quartets

/-! ### Level-1 networks as multigraphs -/

section Walks

variable {W : Type*} {H : SimpleGraph W}

/-- The walk `p a, p (a + 1), …, p (a + n)` of a sequence whose consecutive terms are adjacent. -/
def walkSeq (p : ℕ → W) (hp : ∀ i, H.Adj (p i) (p (i + 1))) :
    (a n : ℕ) → H.Walk (p a) (p (a + n))
  | _, 0 => .nil
  | a, n + 1 => .cons (hp a) ((walkSeq p hp (a + 1) n).copy rfl (congrArg p (by omega)))

/-- The nodes of `walkSeq p hp a n` are `p (a + j)` for `j ≤ n`. -/
theorem mem_support_walkSeq (p : ℕ → W) (hp : ∀ i, H.Adj (p i) (p (i + 1))) (a n : ℕ) (x : W) :
    x ∈ (walkSeq p hp a n).support ↔ ∃ j ≤ n, p (a + j) = x := by
  induction n generalizing a with
  | zero => simp [walkSeq, eq_comm]
  | succ n ih =>
    simp only [walkSeq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨j + 1, by omega, congrArg p (by omega)⟩
    · rintro ⟨j, hj, rfl⟩
      rcases j with _ | j
      · exact Or.inl rfl
      · exact Or.inr ⟨j, by omega, congrArg p (by omega)⟩

/-- The edges of `walkSeq p hp a n` join `p (a + j)` and `p (a + j + 1)` for `j < n`. -/
theorem mem_edges_walkSeq (p : ℕ → W) (hp : ∀ i, H.Adj (p i) (p (i + 1))) (a n : ℕ)
    (x : Sym2 W) :
    x ∈ (walkSeq p hp a n).edges ↔ ∃ j < n, s(p (a + j), p (a + j + 1)) = x := by
  induction n generalizing a with
  | zero => simp [walkSeq]
  | succ n ih =>
    simp only [walkSeq, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy,
      List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨j + 1, by omega, by rw [show a + 1 + j = a + (j + 1) by omega]⟩
    · rintro ⟨j, hj, rfl⟩
      rcases j with _ | j
      · exact Or.inl rfl
      · exact Or.inr ⟨j, by omega, by rw [show a + 1 + j = a + (j + 1) by omega]⟩

/-- `walkSeq p hp a n` is a path when `p (a), …, p (a + n)` are distinct. -/
theorem isPath_walkSeq (p : ℕ → W) (hp : ∀ i, H.Adj (p i) (p (i + 1))) (a n : ℕ)
    (hinj : ∀ i j, i ≤ n → j ≤ n → p (a + i) = p (a + j) → i = j) :
    (walkSeq p hp a n).IsPath := by
  induction n generalizing a with
  | zero => exact SimpleGraph.Walk.IsPath.nil
  | succ n ih =>
    simp only [walkSeq, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_copy]
    refine ⟨ih (a + 1) fun i j hi hj h => ?_, fun hmem => ?_⟩
    · have := hinj (i + 1) (j + 1) (by omega) (by omega)
        (by rw [show a + (i + 1) = a + 1 + i by omega, show a + (j + 1) = a + 1 + j by omega, h])
      omega
    · rw [SimpleGraph.Walk.support_copy] at hmem
      obtain ⟨j, hj, h⟩ := (mem_support_walkSeq p hp _ _ _).mp hmem
      have := hinj 0 (j + 1) (by omega) (by omega)
        (by rw [show a + (j + 1) = a + 1 + j by omega, h]; rfl)
      omega

end Walks

section LevelOne

variable {V X : Type*} {G : MetricDigraph V X}

/-- **A cycle of the multigraph of a binary digraph is a cycle of its undirected graph**, with the
same edges: the multigraph has no loop and no two edges between the same two nodes, so a cycle has
at least three nodes. -/
theorem exists_walk_isCycle (hb : G.IsBinary) {C : Set G.Arc}
    (hC : Banos2019.IsCycle G.toMultigraph C) :
    ∃ (u : V) (c : G.undirected.Walk u u), c.IsCycle ∧
      c.edgeSet = (fun a : G.Arc => s(a.1.1, a.1.2)) '' C := by
  obtain ⟨k, v, e, ⟨hk, hj, hv, he⟩, rfl⟩ := hC
  have hjoin : ∀ i, (e i).1 = (v i, v (finRotate k i)) ∨ (e i).1 = (v (finRotate k i), v i) :=
    fun i => by
      rcases hj i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl (Prod.ext h₁ h₂)
      · exact Or.inr (Prod.ext h₁ h₂)
  have hadj' : ∀ i a b, (e i).1 = (a, b) → G.Adj a b := fun i a b h => by
    have := (e i).2
    rw [h] at this
    exact this
  have hsym : ∀ i, s((e i).1.1, (e i).1.2) = s(v i, v (finRotate k i)) := fun i => by
    rcases hjoin i with h | h <;> rw [h]
    exact Sym2.eq_swap
  have hadj : ∀ i, G.undirected.Adj (v i) (v (finRotate k i)) := fun i => by
    rcases hjoin i with h | h
    · exact hb.undirected_adj_iff.2 (Or.inl (hadj' i _ _ h))
    · exact hb.undirected_adj_iff.2 (Or.inr (hadj' i _ _ h))
  -- the cycle has at least three nodes
  have hk3 : 3 ≤ k := by
    by_contra hlt
    interval_cases k
    · have h0 : finRotate 1 0 = 0 := rfl
      rcases hjoin 0 with h | h <;> rw [h0] at h <;> exact hb.not_adj_self _ (hadj' 0 _ _ h)
    · have h01 : finRotate 2 0 = 1 := rfl
      have h10 : finRotate 2 1 = 0 := rfl
      have hne : e 0 ≠ e 1 := fun h => absurd (he h) (by decide)
      rcases hjoin 0 with h | h <;> rcases hjoin 1 with h' | h' <;> rw [h01] at h <;>
        rw [h10] at h'
      · exact hb.not_adj_of_adj (hadj' 0 _ _ h) (hadj' 1 _ _ h')
      · exact hne (Subtype.ext (h.trans h'.symm))
      · exact hne (Subtype.ext (h.trans h'.symm))
      · exact hb.not_adj_of_adj (hadj' 0 _ _ h) (hadj' 1 _ _ h')
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  -- the nodes of the cycle as a periodic sequence
  let p : ℕ → V := fun i => v ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  have hpv : ∀ i : Fin (n + 1), p i.val = v i := fun i =>
    congrArg v (Fin.ext (Nat.mod_eq_of_lt i.2))
  have hrot : ∀ i : Fin (n + 1), v (finRotate (n + 1) i) = p (i.val + 1) := fun i => by
    refine congrArg v (Fin.ext ?_)
    rw [coe_finRotate]
    split_ifs with h
    · subst h
      simp
    · have : i.val + 1 < n + 1 := by
        have := Fin.val_lt_last h
        omega
      exact (Nat.mod_eq_of_lt this).symm
  have hp : ∀ i, G.undirected.Adj (p i) (p (i + 1)) := fun i => by
    have h := hadj ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
    rw [hrot] at h
    have h₂ : p (i % (n + 1) + 1) = p (i + 1) := congrArg v (Fin.ext (Nat.mod_add_mod _ _ _))
    convert h using 1
    exact h₂.symm
  have hkey : ∀ a b, p a = p b → a % (n + 1) = b % (n + 1) := fun a b h =>
    congrArg Fin.val (hv h)
  have hm : ∀ a, a ≤ n + 1 → a % (n + 1) = if a = n + 1 then 0 else a := fun a ha => by
    split_ifs with h
    · subst h
      exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  have hpk : p (1 + n) = p 0 := congrArg v (Fin.ext (by simp [Nat.add_comm 1 n]))
  refine ⟨p 0, .cons (hp 0) ((walkSeq p hp 1 n).copy rfl hpk), ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_copy,
      SimpleGraph.Walk.edges_copy]
    refine ⟨isPath_walkSeq p hp 1 n fun i j hi hj h => ?_, fun hmem => ?_⟩
    · have := hkey _ _ h
      rw [hm _ (by omega), hm _ (by omega)] at this
      split_ifs at this <;> omega
    · obtain ⟨j, hj, hs⟩ := (mem_edges_walkSeq p hp 1 n _).mp hmem
      rcases Sym2.eq_iff.mp hs with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
      · have := hkey _ _ h₁
        rw [hm _ (by omega), hm _ (by omega)] at this
        split_ifs at this <;> omega
      · have h₁' := hkey _ _ h₁
        have h₂' := hkey _ _ h₂
        rw [hm _ (by omega), hm _ (by omega)] at h₁' h₂'
        split_ifs at h₁' h₂' <;> omega
  · ext x
    rw [SimpleGraph.Walk.mem_edgeSet, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy,
      List.mem_cons, mem_edges_walkSeq]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · refine ⟨e 0, ⟨0, rfl⟩, ?_⟩
        dsimp only
        rw [hsym, hrot, ← hpv]
        rfl
      · refine ⟨e ⟨1 + j, by omega⟩, ⟨_, rfl⟩, ?_⟩
        dsimp only
        rw [hsym, hrot, ← hpv]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      dsimp only
      rw [hsym, hrot, ← hpv i]
      obtain ⟨i, hi⟩ := i
      rcases i with _ | j
      · exact Or.inl rfl
      · exact Or.inr ⟨j, by omega, by rw [show 1 + j = j + 1 by omega]⟩

/-- **The multigraph of a binary level-1 digraph is level-1 in the sense of Baños 2019**
(Definition 12): two cycles of the multigraph with a common edge are cycles of the undirected
graph with a common edge, so they have the same edges. -/
theorem isLevelOne_toMultigraph (hb : G.IsBinary) (h1 : G.IsLevel1) :
    Banos2019.IsLevelOne G.toMultigraph := by
  have hinj : Function.Injective fun a : G.Arc => s(a.1.1, a.1.2) := fun a b h => by
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Subtype.ext (Prod.ext h₁ h₂)
    · have hb' := b.2
      rw [← h₁, ← h₂] at hb'
      exact absurd hb' (hb.not_adj_of_adj a.2)
  intro C C' hC hC' ⟨f, hf, hf'⟩
  obtain ⟨u, c, hc, hcE⟩ := exists_walk_isCycle hb hC
  obtain ⟨u', c', hc', hcE'⟩ := exists_walk_isCycle hb hC'
  have := h1 c c' hc hc' ⟨s(f.1.1, f.1.2), by rw [hcE]; exact ⟨f, hf, rfl⟩,
    by rw [hcE']; exact ⟨f, hf', rfl⟩⟩
  rw [hcE, hcE'] at this
  exact (Set.image_injective.mpr hinj) this

end LevelOne

/-! ### Renaming the taxa -/

section Rename

variable {V E X : Type*} [Fintype V] [Fintype E] [DecidableEq X]

/-- **Renaming the taxa of a network by an equivalence that keeps their values** does not change
its concordance factors: a network on the taxa `{x // Q x}` and the same network on the taxa
`{x // P x}`, for equivalent predicates `P` and `Q`. -/
theorem nmscCF_renameTaxa_subtypeEquivRight {P Q : X → Prop} (h : ∀ x, P x ↔ Q x)
    [hP : Fintype {x // P x}] [hQ : Fintype {x // Q x}] (M : RootedNetwork V E {x // Q x})
    (θ : MetricData E) (ρ : ℝ) {a b c d : X} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (h4 : ({⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩} : Finset {x // P x}).card = 4)
    (h4' : ({⟨a, (h a).1 ha⟩, ⟨b, (h b).1 hb⟩, ⟨c, (h c).1 hc⟩, ⟨d, (h d).1 hd⟩} :
      Finset {x // Q x}).card = 4) :
    nmscCF (M.renameTaxa (Equiv.subtypeEquivRight h)) θ ρ
        (Phylogenetics.quartetTree _ _ _ _ h4) =
      nmscCF M θ ρ (Phylogenetics.quartetTree _ _ _ _ h4') := by
  obtain rfl : P = Q := funext fun x => propext (h x)
  obtain rfl : hP = hQ := Subsingleton.elim _ _
  rfl

end Rename

/-! ### Network terms -/

section Terms

universe u

local notation "PNet" => Phylogenetics.Net

variable {X : Type u}

/-- The graph of the rooted network of a well-formed term is level-1 in the sense of Baños 2019
(Definition 12). -/
theorem isLevelOne_graph_toRootedNetwork {N : PNet X} (hN : N.WellFormed)
    (h2 : 2 ≤ N.leaves.length) : Banos2019.IsLevelOne (Net.toRootedNetwork hN h2).graph :=
  isLevelOne_toMultigraph (Net.isNetwork_toGraph hN h2).binary (Net.isNetwork_toGraph hN h2).level1

/-- The rooted network of a well-formed term is a binary rooted network (Baños 2019,
Definition 1). -/
theorem isBinaryRootedNetwork_toRootedNetwork {N : PNet X} (hN : N.WellFormed)
    (h2 : 2 ≤ N.leaves.length) : IsBinaryRootedNetwork (Net.toRootedNetwork hN h2) :=
  ⟨Net.toRootedNetwork_isPhylogenetic hN h2, Net.toRootedNetwork_isBinary hN h2⟩

/-- The parameters of a well-formed term are a metric (Baños 2019, Definition 2). -/
theorem isMetricNetwork_toRootedNetwork {N : PNet X} [Fintype N.toGraph.Arc] (hN : N.WellFormed)
    (h2 : 2 ≤ N.leaves.length) : IsMetricNetwork (Net.toRootedNetwork hN h2) N.metricData :=
  ⟨Net.toRootedNetwork_isMetric hN h2, fun e =>
    (Net.isNetwork_toGraph hN h2).metric.len_pos _ _ e.2⟩

variable [DecidableEq X]

/-- The taxa of a network term as those of another term with the same taxa: the taxon `x` of
`N₁` is the taxon `x` of `N₂`. -/
def taxonEquiv {N₁ N₂ : PNet X} (h : N₁.taxa = N₂.taxa) :
    N₁.toGraph.Taxon ≃ N₂.toGraph.Taxon :=
  Equiv.subtypeEquivRight fun x => by
    rw [Net.taxon_iff, Net.taxon_iff, ← List.mem_toFinset, ← List.mem_toFinset]
    exact Iff.of_eq (congrArg (x ∈ ·) h)

/-- `snaq:rootinv` (main text, "Detecting the presence of a hybridization"): "We already know that
quartet CFs do not depend on the root placement, so the rooted network is not identifiable and we
only consider semi-directed networks".

Two rooted networks `N₁`, `N₂` (well-formed terms, binary, metric and level-1, with at least two
leaves) on the same taxa that differ only in the placement of the root have the same quartet CF
`CF(ab|ce)` (`Phylogenetics.Net.quartetCF`, the network multispecies coalescent with independent
inheritance) on every four distinct taxa. "Differ only in the root placement" is the hypothesis
`hiso`: their metric semidirected networks `N⁻` are isomorphic. `N⁻` is that of Baños 2019
(Definitions 5 and 6, `Banos2019.Model.Network.unrooted`, `Banos2019.Model.Network.unrootedParams`):
the part of the network below the LSA of its taxa, with the tree edges undirected and the nodes of
degree two suppressed, a suppressed chain having the sum of the lengths of its edges and the
inheritance probability of its hybrid edge, if it has one. The isomorphism
(`Banos2019.Model.SDMetricIso`) keeps the ends of the edges, which edges are hybrid and their
directions, the edge lengths, the inheritance probabilities of the hybrid edges and the leaf of
each taxon, the taxa of `N₂` being identified with those of `N₁` by `taxonEquiv`.

The paper gives no argument on `n` taxa; the proof is that of Baños 2019, through
`nmscCF_eq_of_sdMetricIso`: the CFs of four taxa are those of their induced LSA network (Theorem 2),
which by Proposition 1 has the same metric unrooted network as the induced unrooted network of `N⁻`
on the four taxa, and two LSA quartet networks with isomorphic metric unrooted networks have the
same CFs (Proposition 5).

The terms (`Phylogenetics.Net.WellFormed`) have no cycle of two parallel edges: a cycle has a node
on one of its sides (`Phylogenetics.Net.IsMetric`). Baños 2019 allows such 2-cycles; the statement
here is for the networks of this project. -/
theorem quartetCF_root_invariant (N₁ N₂ : PNet X) (hN₁ : N₁.WellFormed) (hN₂ : N₂.WellFormed)
    (h₁ : 2 ≤ N₁.leaves.length) (h₂ : 2 ≤ N₂.leaves.length) (htaxa : N₁.taxa = N₂.taxa)
    (hiso : Nonempty (Banos2019.Model.SDMetricIso
      (Banos2019.Model.ofRooted (Net.toRootedNetwork hN₁ h₁)).unrooted
      ((Banos2019.Model.ofRooted (Net.toRootedNetwork hN₁ h₁)).unrootedParams
        (Banos2019.Model.ofMetric N₁.metricData))
      (Banos2019.Model.ofRooted
        ((Net.toRootedNetwork hN₂ h₂).renameTaxa (taxonEquiv htaxa))).unrooted
      ((Banos2019.Model.ofRooted
        ((Net.toRootedNetwork hN₂ h₂).renameTaxa (taxonEquiv htaxa))).unrootedParams
        (Banos2019.Model.ofMetric N₂.metricData)))) :
    ∀ a ∈ N₁.taxa, ∀ b ∈ N₁.taxa, ∀ c ∈ N₁.taxa, ∀ e ∈ N₁.taxa, [a, b, c, e].Nodup →
      N₁.quartetCF a b c e = N₂.quartetCF a b c e := by
  intro a ha b hb c hc e he hne
  have hP₁ := Net.toRootedNetwork_isPhylogenetic hN₁ h₁
  have hP₂ := Net.toRootedNetwork_isPhylogenetic hN₂ h₂
  have := hP₁.finite_arcs
  have := hP₂.finite_arcs
  have := hP₁.finite_taxa
  have := hP₂.finite_taxa
  let _ : Fintype N₁.toGraph.Arc := Fintype.ofFinite _
  let _ : Fintype N₂.toGraph.Arc := Fintype.ofFinite _
  let _ : Fintype N₁.toGraph.Taxon := Fintype.ofFinite _
  let _ : Fintype N₂.toGraph.Taxon := Fintype.ofFinite _
  have hm : ∀ {N : PNet X} {x : X}, x ∈ N.taxa → ∃ v, N.toGraph.label v = some x := fun hx =>
    Net.taxon_iff.mpr (List.mem_toFinset.mp hx)
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at hne
  obtain ⟨⟨hab, hac, hae⟩, ⟨hbc, hbe⟩, hce⟩ := hne
  have h4 : ({⟨a, hm ha⟩, ⟨b, hm hb⟩, ⟨c, hm hc⟩, ⟨e, hm he⟩} :
      Finset N₁.toGraph.Taxon).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals simp [Subtype.ext_iff, *]
  rw [htaxa] at ha hb hc he
  have h4' : ({⟨a, hm ha⟩, ⟨b, hm hb⟩, ⟨c, hm hc⟩, ⟨e, hm he⟩} :
      Finset N₂.toGraph.Taxon).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals simp [Subtype.ext_iff, *]
  have hX : Nontrivial N₁.toGraph.Taxon := ⟨⟨_, _, fun h => hab (congrArg Subtype.val h :
    (⟨a, hm (htaxa ▸ ha)⟩ : N₁.toGraph.Taxon).1 = (⟨b, hm (htaxa ▸ hb)⟩ : N₁.toGraph.Taxon).1)⟩⟩
  have hb₁ := isBinaryRootedNetwork_toRootedNetwork hN₁ h₁
  have hb₂ : IsBinaryRootedNetwork ((Net.toRootedNetwork hN₂ h₂).renameTaxa (taxonEquiv htaxa)) :=
    ⟨renameTaxa_isPhylogenetic hP₂ _, Net.toRootedNetwork_isBinary hN₂ h₂⟩
  obtain ⟨φ⟩ := hiso
  obtain ⟨u₁⟩ := Model.Network.nonempty_sdMetricIso_unrooted
    (Model.ofRooted (Net.toRootedNetwork hN₁ h₁)) hb₁ (Model.ofMetric N₁.metricData)
  obtain ⟨u₂⟩ := Model.Network.nonempty_sdMetricIso_unrooted
    (Model.ofRooted ((Net.toRootedNetwork hN₂ h₂).renameTaxa (taxonEquiv htaxa))) hb₂
    (Model.ofMetric N₂.metricData)
  have key := nmscCF_eq_of_sdMetricIso hb₁ hb₂ (isLevelOne_graph_toRootedNetwork hN₁ h₁)
    (isLevelOne_graph_toRootedNetwork hN₂ h₂) (isMetricNetwork_toRootedNetwork hN₁ h₁)
    (isMetricNetwork_toRootedNetwork hN₂ h₂) hX ⟨u₁.symm.trans (φ.toLib.trans u₂)⟩
    (Phylogenetics.quartetTree _ _ _ _ h4)
  rw [← Net.nmscCF_toRootedNetwork hN₁ h₁ h4, ← Net.nmscCF_toRootedNetwork hN₂ h₂ h4', key]
  exact nmscCF_renameTaxa_subtypeEquivRight _ _ _ _ _ _ _ _ h4 h4'

end Terms

/-! ### Two rootings of Network 3 -/

section Example

/-- **Two metrics on one rooted network with the same metric unrooted network**: they agree on
the inheritance probabilities, on the lengths of the edges that do not leave the LSA of the taxa,
and on the sum of the lengths of the two edges that leave it, which `N⁻` merges into one edge. -/
theorem nonempty_sdMetricIso_unrootedMetric {V E X : Type*} {M : RootedNetwork V E X}
    (hb : IsBinaryRootedNetwork M) [hX : Nontrivial X] {θ θ' : MetricData E}
    (hinh : ∀ e, θ'.inheritance e = θ.inheritance e)
    (hlen : ∀ e, M.graph.source e ≠ lsa hb.1 Set.univ Set.univ_nonempty →
      θ'.length e = θ.length e)
    (hroot : ∀ e f, e ≠ f → M.graph.source e = lsa hb.1 Set.univ Set.univ_nonempty →
      M.graph.source f = lsa hb.1 Set.univ Set.univ_nonempty →
      θ'.length e + θ'.length f = θ.length e + θ.length f) :
    Nonempty (SDMetricIso (unrooted M hb hX) (unrootedMetric M hb hX θ) (unrooted M hb hX)
      (unrootedMetric M hb hX θ')) := by
  refine ⟨⟨⟨Equiv.refl _, Equiv.refl _, fun _ => Iff.rfl, fun _ => Or.inl ⟨rfl, rfl⟩,
    fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, fun e => ?_, fun e _ => hinh _⟩⟩
  have hr := (rootTreeArc_spec hb.1 hb.2 hX).1
  change (semidirectedMetric hb.1 hb.2 hX θ').length e =
    (semidirectedMetric hb.1 hb.2 hX θ).length e
  simp only [semidirectedMetric]
  split_ifs with h
  · exact hroot _ _ (fun h' => e.2 (Subtype.ext h')) (congrArg Subtype.val h)
      (congrArg Subtype.val hr)
  · exact hlen _ fun h' => h (Subtype.ext h')

/-- The root of a well-formed term is the LSA of its taxa: two arcs out of the root of its graph
end at different nodes, so `Banos2019.isLSANetwork_of_target_ne` applies. -/
theorem lsa_toRootedNetwork {X : Type*} [DecidableEq X] {N : Phylogenetics.Net X}
    (hN : N.WellFormed) (h2 : 2 ≤ N.leaves.length) [hX : Nontrivial N.toGraph.Taxon] :
    lsa (Net.toRootedNetwork_isPhylogenetic hN h2) Set.univ Set.univ_nonempty = N.root := by
  have hG := Net.isNetwork_toGraph hN h2
  have := (Net.toRootedNetwork_isPhylogenetic hN h2).finite_arcs
  have := hG.binary.finite
  rw [lsa_univ_eq_root _ hX (isLSANetwork_of_target_ne
    (isBinaryRootedNetwork_toRootedNetwork hN h2) (isLevelOne_graph_toRootedNetwork hN h2)
    fun a₁ a₂ hne h₁ h₂ ht => hne (Subtype.ext (Prod.ext (h₁.trans h₂.symm) ht)))]
  exact (MetricDigraph.eq_toRootedNetwork_root hG
    (MetricDigraph.indeg_eq_zero_iff.2 (N.not_adj_root))).symm

variable {s s₁ s₂ γ t₁ t₂ ℓ₁ ℓ₂ : ℝ} {p : Fin 4 → ℝ}

/-- Network 3 of S1 Text with the root on its internal edge `t₁`, at distance `s` from the node of
`A`, is a well-formed term for positive lengths, `s < t₁` and `γ ∈ (0, 1)`. -/
theorem network3_internal_wellFormed (hs : 0 < s) (hst : s < t₁) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ht₂ : 0 < t₂) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (hp : ∀ i, 0 < p i) :
    (network3 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo.WellFormed := by
  refine ⟨?_, ?_⟩
  · simp only [network3, Net.toPhylo, Side.toPhylo, Phylogenetics.Net.IsMetric,
      Phylogenetics.Side.IsMetric, Phylogenetics.Side.nodes]
    refine ⟨hγ₀, hγ₁, hp 2, ⟨hs, hp 0, trivial, ht₂, hp 1, trivial, hℓ₂⟩,
      ⟨by linarith, hp 3, trivial, hℓ₁⟩, trivial, Or.inl (List.cons_ne_nil _ _)⟩
  · simp [network3, Net.toPhylo, Side.toPhylo, Phylogenetics.Net.leaves,
      Phylogenetics.Side.leaves]

/-- Network 3 has at least two leaves. -/
theorem network3_internal_two_le :
    2 ≤ (network3 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo.leaves.length := by
  simp [network3, Net.toPhylo, Side.toPhylo, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves]

/-- **The hypothesis of `quartetCF_root_invariant` for two rootings of Network 3**: with the root
at distance `s₁` or `s₂` from the node of `A` on the internal edge `t₁`, the metric semidirected
networks are isomorphic. The two rooted networks have the same graph, and their edges have the
same lengths except the two edges at the root, of lengths `s₁, t₁ - s₁` and `s₂, t₁ - s₂`, which
`N⁻` merges into one edge of length `t₁`. -/
theorem network3_internal_sdMetricIso (hs₁ : 0 < s₁) (hst₁ : s₁ < t₁) (hs₂ : 0 < s₂)
    (hst₂ : s₂ < t₁) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (ht₂ : 0 < t₂) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (hp : ∀ i, 0 < p i) :
    Nonempty (Banos2019.Model.SDMetricIso
      (Banos2019.Model.ofRooted (Net.toRootedNetwork
        (network3_internal_wellFormed hs₁ hst₁ hγ₀ hγ₁ ht₂ hℓ₁ hℓ₂ hp)
        network3_internal_two_le)).unrooted
      ((Banos2019.Model.ofRooted (Net.toRootedNetwork
        (network3_internal_wellFormed hs₁ hst₁ hγ₀ hγ₁ ht₂ hℓ₁ hℓ₂ hp)
        network3_internal_two_le)).unrootedParams
        (Banos2019.Model.ofMetric (network3 .internal s₁ γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo.metricData))
      (Banos2019.Model.ofRooted ((Net.toRootedNetwork
        (network3_internal_wellFormed hs₂ hst₂ hγ₀ hγ₁ ht₂ hℓ₁ hℓ₂ hp)
        network3_internal_two_le).renameTaxa (taxonEquiv rfl))).unrooted
      ((Banos2019.Model.ofRooted ((Net.toRootedNetwork
        (network3_internal_wellFormed hs₂ hst₂ hγ₀ hγ₁ ht₂ hℓ₁ hℓ₂ hp)
        network3_internal_two_le).renameTaxa (taxonEquiv rfl))).unrootedParams
        (Banos2019.Model.ofMetric
          (network3 .internal s₂ γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo.metricData))) := by
  set N₁ := (network3 .internal s₁ γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo
  set N₂ := (network3 .internal s₂ γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo
  have hN₁ := network3_internal_wellFormed hs₁ hst₁ hγ₀ hγ₁ ht₂ hℓ₁ hℓ₂ hp
  have hN₂ := network3_internal_wellFormed hs₂ hst₂ hγ₀ hγ₁ ht₂ hℓ₁ hℓ₂ hp
  have h₁ : 2 ≤ N₁.leaves.length := network3_internal_two_le
  have h₂ : 2 ≤ N₂.leaves.length := network3_internal_two_le
  have := (Net.toRootedNetwork_isPhylogenetic hN₁ h₁).finite_arcs
  have := (Net.toRootedNetwork_isPhylogenetic hN₂ h₂).finite_arcs
  let _ : Fintype N₁.toGraph.Arc := Fintype.ofFinite _
  let _ : Fintype N₂.toGraph.Arc := Fintype.ofFinite _
  have hmem : ∀ x : Fin 4, ∃ v, N₁.toGraph.label v = some x := fun x =>
    Net.taxon_iff.mpr (by fin_cases x <;> simp [N₁, network3, Net.toPhylo, Side.toPhylo,
      Phylogenetics.Net.leaves, Phylogenetics.Side.leaves])
  have hX : Nontrivial N₁.toGraph.Taxon :=
    ⟨⟨⟨0, hmem 0⟩, ⟨1, hmem 1⟩, fun h =>
      absurd (congrArg Subtype.val h) (show (0 : Fin 4) ≠ 1 by decide)⟩⟩
  have hX₂ : Nontrivial N₂.toGraph.Taxon := hX
  have hb₁ := isBinaryRootedNetwork_toRootedNetwork hN₁ h₁
  have hb₂ : IsBinaryRootedNetwork ((Net.toRootedNetwork hN₂ h₂).renameTaxa (taxonEquiv rfl)) :=
    ⟨renameTaxa_isPhylogenetic (Net.toRootedNetwork_isPhylogenetic hN₂ h₂) _,
      Net.toRootedNetwork_isBinary hN₂ h₂⟩
  obtain ⟨u₁⟩ := Model.Network.nonempty_sdMetricIso_unrooted
    (Model.ofRooted (Net.toRootedNetwork hN₁ h₁)) hb₁ (Model.ofMetric N₁.metricData)
  obtain ⟨u₂⟩ := Model.Network.nonempty_sdMetricIso_unrooted
    (Model.ofRooted ((Net.toRootedNetwork hN₂ h₂).renameTaxa (taxonEquiv rfl))) hb₂
    (Model.ofMetric N₂.metricData)
  have hlsa := lsa_toRootedNetwork hN₁ h₁
  -- the arcs not leaving the root have the same lengths
  have hlen : ∀ e : N₁.toGraph.Arc,
      (Net.toRootedNetwork hN₁ h₁).graph.source e ≠ lsa hb₁.1 Set.univ Set.univ_nonempty →
      N₂.metricData.length e = N₁.metricData.length e := by
    intro e he
    rw [hlsa] at he
    obtain ⟨⟨u, w⟩, huw⟩ := e
    rcases u with _ | a | b | _ | c
    · exact absurd rfl he
    all_goals (rcases w with _ | a' | b' | _ | c' <;> rfl)
  -- the two arcs leaving the root have lengths `s` and `t₁ - s`
  have hroot : ∀ e f : N₁.toGraph.Arc, e ≠ f →
      (Net.toRootedNetwork hN₁ h₁).graph.source e = lsa hb₁.1 Set.univ Set.univ_nonempty →
      (Net.toRootedNetwork hN₁ h₁).graph.source f = lsa hb₁.1 Set.univ Set.univ_nonempty →
      N₂.metricData.length e + N₂.metricData.length f =
        N₁.metricData.length e + N₁.metricData.length f := by
    intro e f hef he hf
    rw [hlsa] at he hf
    obtain ⟨⟨u, w⟩, huw⟩ := e
    obtain ⟨⟨u', w'⟩, huw'⟩ := f
    change u = CycleVert.top at he
    change u' = CycleVert.top at hf
    subst he hf
    have key : ∀ w : N₁.Vert, N₁.toGraph.Adj CycleVert.top w →
        w = CycleVert.side₁ .node ∨ w = CycleVert.side₂ .node := by
      intro w hw
      rcases w with _ | a | b | _ | c
      · exact hw.elim
      · have h : some _ = some a := hw
        exact Or.inl (congrArg _ (Option.some.inj h).symm)
      · have h : some _ = some b := hw
        exact Or.inr (congrArg _ (Option.some.inj h).symm)
      · rcases hw with h | h <;> exact absurd h (Option.some_ne_none _)
      · exact hw.elim
    rcases key w huw with rfl | rfl <;> rcases key w' huw' with rfl | rfl
    · exact absurd rfl hef
    · show s₂ + (t₁ - s₂) = s₁ + (t₁ - s₁)
      ring
    · show (t₁ - s₂) + s₂ = (t₁ - s₁) + s₁
      ring
    · exact absurd rfl hef
  obtain ⟨ι⟩ := nonempty_sdMetricIso_unrootedMetric hb₁ (θ := N₁.metricData)
    (θ' := N₂.metricData) (fun _ => rfl) hlen hroot
  exact ⟨Model.SDMetricIso.ofLib (u₁.trans (ι.trans u₂.symm))⟩

/-- **`quartetCF_root_invariant` applies to different rooted networks**: Network 3 of S1 Text with
the root at two different points `s₁ ≠ s₂` of its internal edge `t₁` gives two different rooted
networks, which satisfy the hypothesis of `quartetCF_root_invariant`
(`network3_internal_sdMetricIso`), and so have the same quartet CFs. -/
theorem network3_internal_quartetCF (hs₁ : 0 < s₁) (hst₁ : s₁ < t₁) (hs₂ : 0 < s₂)
    (hst₂ : s₂ < t₁) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (ht₂ : 0 < t₂) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (hp : ∀ i, 0 < p i) (hne : s₁ ≠ s₂) :
    (network3 .internal s₁ γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo ≠
        (network3 .internal s₂ γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo ∧
      ∀ a ∈ (network3 .internal s₁ γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo.taxa,
      ∀ b ∈ (network3 .internal s₁ γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo.taxa,
      ∀ c ∈ (network3 .internal s₁ γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo.taxa,
      ∀ e ∈ (network3 .internal s₁ γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo.taxa, [a, b, c, e].Nodup →
        (network3 .internal s₁ γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo.quartetCF a b c e =
          (network3 .internal s₂ γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo.quartetCF a b c e := by
  refine ⟨fun h => hne ?_, quartetCF_root_invariant _ _ _ _ _ _ rfl
    (network3_internal_sdMetricIso hs₁ hst₁ hs₂ hst₂ hγ₀ hγ₁ ht₂ hℓ₁ hℓ₂ hp)⟩
  simp only [network3, Net.toPhylo, Side.toPhylo, Phylogenetics.Net.cycle.injEq,
    Phylogenetics.Side.node.injEq] at h
  exact h.2.1.1

end Example

end Snaq
