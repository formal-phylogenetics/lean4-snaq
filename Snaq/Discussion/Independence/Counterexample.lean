module

public import Snaq.Discussion.Independence.Bounds
public import Snaq.Discussion.Independence.Quarnet
public import Phylogenetics.Network.Quartets
public import Phylogenetics.NMSC.Basic
public import Phylogenetics.NMSC.TreeCF

/-! # Quartets from two 4-taxon sets: the reading with the internal edges of the 4-taxon networks

The Discussion's hypothesis read as "no arc of the network lies on an internal edge of both induced
semidirected 4-taxon networks" (`IsQuarnetInternalArc`) does not give independence. On the binary
tree `indepCxNetwork`, with root children `L = ((a, e), (b, c))` and `R = ((d, f), (g, i))`, the sets
`{a, b, c, d}` and `{e, f, g, i}` are disjoint, and the internal edge of the first induced quartet
tree is the arc `L → (b, c)`, that of the second the arc `R → (g, i)`. With probability close to
one, the lineages of `a` and `e` coalesce on the long arc `L → (a, e)`, which is pendant in both
4-taxon networks, and those of `d` and `f` on the long arc `R → (d, f)`; a single coalescence of the
two merged lineages then decides both quartets.

The proof bounds the probability of both `ad|bc` and `ef|gi` from below by one history: the two
cherries coalesce on their long arcs and nothing else coalesces below the root, with probability
`(1 - e^{-100})² e^{-8/1000}`; above the root, the six lineages produce both quartets with
probability at least `3/25`, by first-step analysis of the merges. Each concordance factor is at most
`1 - (2/3) e^{-4/1000}`, since each of the two other quartet trees on its taxa has probability at least
`e^{-4/1000}/3`, by the history in which none of its four lineages coalesce below the root. And
`(1 - e^{-100})² e^{-8/1000} · 3/25 > (1 - (2/3) e^{-4/1000})²`. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset RootedNetwork NMSC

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
have length `100`, the arcs into the taxa length `1`, and the other arcs length `1/1000`. All arcs
are tree arcs. -/
def indepCxMetric : RootedNetwork.MetricData (Fin 14) where
  length := ![1 / 1000, 1 / 1000, 100, 1 / 1000, 100, 1 / 1000, 1, 1, 1, 1, 1, 1, 1, 1]
  inheritance _ := 1

/-- The quartet tree `ad|bc` of the counterexample. -/
def indepCxQ₁ : QuartetTree (Fin 8) := quartetTree 0 3 1 2 (by decide)

/-- The quartet tree `ef|gi` of the counterexample. -/
def indepCxQ₂ : QuartetTree (Fin 8) := quartetTree 4 5 6 7 (by decide)

namespace IndepCx

/-! ### The network -/

theorem target_lt_source : ∀ e : Fin 14, indepCxNetwork.graph.target e < indepCxNetwork.graph.source e := by decide

theorem parent : ∀ v : Fin 15, v ≠ 14 → ∃ p : Fin 14, ∀ f : Fin 14, indepCxNetwork.graph.target f = v ↔ f = p := by
  decide

theorem indegree_eq (v : Fin 15) :
    indepCxNetwork.graph.indegree v = #(univ.filter fun e : Fin 14 => indepCxNetwork.graph.target e = v) := by
  unfold DirectedMultigraph.indegree
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp

theorem outdegree_eq (v : Fin 15) :
    indepCxNetwork.graph.outdegree v = #(univ.filter fun e : Fin 14 => indepCxNetwork.graph.source e = v) := by
  unfold DirectedMultigraph.outdegree
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp

theorem indegree_le_one (v : Fin 15) : indepCxNetwork.graph.indegree v ≤ 1 := by
  rw [indegree_eq]
  revert v
  decide

theorem not_isHybridArc (e : Fin 14) : ¬ indepCxNetwork.IsHybridArc e := fun h => by
  have := indegree_le_one (indepCxNetwork.graph.target e)
  unfold IsHybridArc at h
  omega

theorem transGen_lt {u v : Fin 15} (h : Relation.TransGen indepCxNetwork.graph.Adj u v) : v < u := by
  induction h with
  | single h =>
    obtain ⟨e, rfl, rfl⟩ := h
    exact target_lt_source e
  | tail _ h ih =>
    obtain ⟨e, rfl, rfl⟩ := h
    exact (target_lt_source e).trans ih

theorem root_reaches (v : Fin 15) : indepCxNetwork.graph.Reaches 14 v := by
  suffices h : ∀ n : ℕ, ∀ v : Fin 15, 14 - v.val ≤ n → indepCxNetwork.graph.Reaches 14 v from h _ v le_rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    have hv' : v.val = 14 := by
      have := v.isLt
      omega
    have : v = 14 := Fin.ext (by rw [hv']; rfl)
    subst this
    exact .refl
  | succ n ih =>
    intro v hv
    by_cases h14 : v = 14
    · subst h14
      exact .refl
    obtain ⟨p, hp⟩ := parent v h14
    have ht : indepCxNetwork.graph.target p = v := (hp p).2 rfl
    have hlt := target_lt_source p
    rw [ht] at hlt
    have hs := ih (indepCxNetwork.graph.source p) (by
      have := (indepCxNetwork.graph.source p).isLt
      rw [Fin.lt_def] at hlt
      omega)
    exact hs.tail ⟨p, rfl, ht⟩

theorem isPhylogenetic : indepCxNetwork.IsPhylogenetic where
  finite_vertices := inferInstance
  finite_arcs := inferInstance
  finite_taxa := inferInstance
  acyclic := fun v h => lt_irrefl v (transGen_lt h)
  root_reaches := root_reaches
  root_indegree := by
    rw [indegree_eq]
    decide
  nonroot_indegree := fun v hv => by
    rw [indegree_eq]
    revert v
    decide
  leaf_injective := Fin.castLE_injective (by norm_num)
  leaf_indegree := fun x => by
    rw [indegree_eq]
    revert x
    decide
  leaves := fun v => by
    rw [DirectedMultigraph.outdegree_eq_zero_iff]
    revert v
    decide

theorem isBinary : indepCxNetwork.IsBinary := by
  refine ⟨?_, fun v hv h0 => ?_⟩
  · rw [outdegree_eq]
    decide
  · rw [indegree_eq, outdegree_eq] at *
    revert v
    decide

theorem not_two_le_indegree (u : Fin 15) : ¬ 2 ≤ indepCxNetwork.graph.indegree u := fun h => by
  have := indegree_le_one u
  omega

theorem isLevelOne : indepCxNetwork.IsLevelOne := by
  intro v
  simp [not_isHybridArc, not_two_le_indegree]

theorem isMetric : indepCxNetwork.IsMetric indepCxMetric := by
  refine ⟨fun e _ => ?_, fun e h => absurd h (not_isHybridArc e), fun _ _ => rfl,
    fun _ _ => one_pos, fun v hv => absurd (indegree_le_one v) (by omega)⟩
  fin_cases e <;> norm_num [indepCxMetric]

/-! ### Reachability -/

/-- The vertices below each vertex. -/
def desc : Fin 15 → Finset (Fin 15) :=
  ![{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8, 0, 4}, {9, 1, 2}, {10, 3, 5}, {11, 6, 7},
    {12, 8, 9, 0, 4, 1, 2}, {13, 10, 11, 3, 5, 6, 7}, univ]

theorem desc_closed : ∀ (u : Fin 15) (e : Fin 14),
    indepCxNetwork.graph.source e ∈ desc u → indepCxNetwork.graph.target e ∈ desc u := by
  decide

theorem reaches_mem_desc {u v : Fin 15} (h : indepCxNetwork.graph.Reaches u v) : v ∈ desc u := by
  induction h with
  | refl =>
    revert u
    decide
  | tail _ h ih =>
    obtain ⟨e, rfl, hv⟩ := h
    rw [← hv]
    exact desc_closed _ e ih

/-! ### The internal edges of the two induced quartet trees -/

theorem taxa₁ : indepCxQ₁.taxa = {0, 3, 1, 2} := quartetTree_taxa _ _ _ _ _

theorem taxa₂ : indepCxQ₂.taxa = {4, 5, 6, 7} := quartetTree_taxa _ _ _ _ _

theorem nontrivial₁ : (indepCxQ₁.taxa : Set (Fin 8)).Nontrivial :=
  one_lt_card_iff_nontrivial.1 (by rw [taxa₁]; decide)

theorem nontrivial₂ : (indepCxQ₂.taxa : Set (Fin 8)).Nontrivial :=
  one_lt_card_iff_nontrivial.1 (by rw [taxa₂]; decide)

/-- An arc ancestral to a set of taxa has one of them in `desc` of its target. -/
theorem desc_of_ancestralArcs {Y : Finset (Fin 8)} {e : Fin 14}
    (h : e ∈ indepCxNetwork.ancestralArcs (Y : Set (Fin 8))) :
    ∃ x ∈ Y, indepCxNetwork.leaf x ∈ desc (indepCxNetwork.graph.target e) := by
  obtain ⟨x, hx, hr⟩ := h
  exact ⟨x, hx, reaches_mem_desc hr⟩

theorem path3 {a b c d w : Fin 15} (e₁ e₂ e₃ : Fin 14)
    (h₁ : indepCxNetwork.graph.source e₁ = a ∧ indepCxNetwork.graph.target e₁ = b)
    (h₂ : indepCxNetwork.graph.source e₂ = b ∧ indepCxNetwork.graph.target e₂ = c)
    (h₃ : indepCxNetwork.graph.source e₃ = c ∧ indepCxNetwork.graph.target e₃ = d)
    (ha : a ≠ w) (hb : b ≠ w) (hc : c ≠ w) (hd : d ≠ w) :
    indepCxNetwork.HasPathAvoiding a d w :=
  ⟨ha, hd, ((Relation.ReflTransGen.single ⟨⟨e₁, h₁⟩, ha, hb⟩).tail ⟨⟨e₂, h₂⟩, hb, hc⟩).tail
    ⟨⟨e₃, h₃⟩, hc, hd⟩⟩

theorem isLeastStableAncestor₁ :
    indepCxNetwork.IsLeastStableAncestor (indepCxQ₁.taxa : Set (Fin 8)) 14 := by
  refine ⟨indepCxNetwork.root_isStableAncestor _, fun w hw => ?_⟩
  by_cases h14 : w = 14
  · rw [h14]
    exact Relation.ReflTransGen.refl
  exfalso
  have hcase : ∀ w : Fin 15, w ≠ 14 → (w ≠ 13 ∧ w ≠ 10 ∧ w ≠ 3) ∨ (w ≠ 12 ∧ w ≠ 8 ∧ w ≠ 0) := by
    decide
  rcases hcase w h14 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hw 3 (by rw [taxa₁]; decide)
      (path3 1 4 10 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (Ne.symm h14) (Ne.symm h1) (Ne.symm h2)
        (Ne.symm h3))
  · exact hw 0 (by rw [taxa₁]; decide)
      (path3 0 2 6 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (Ne.symm h14) (Ne.symm h1) (Ne.symm h2)
        (Ne.symm h3))

theorem lsa₁ : lsa isPhylogenetic (indepCxQ₁.taxa : Set (Fin 8)) nontrivial₁.nonempty = 14 :=
  (lsa_spec isPhylogenetic _ _).unique isPhylogenetic isLeastStableAncestor₁

theorem mem_belowArcs₁ {e : Fin 14} {x : Fin 8} (hx : x ∈ indepCxQ₁.taxa)
    (hr : indepCxNetwork.graph.Reaches (indepCxNetwork.graph.target e) (indepCxNetwork.leaf x)) :
    e ∈ indepCxNetwork.belowArcs (lsa isPhylogenetic (indepCxQ₁.taxa : Set (Fin 8))
      nontrivial₁.nonempty) (indepCxQ₁.taxa : Set (Fin 8)) :=
  ⟨by rw [lsa₁]; exact root_reaches _, x, hx, hr⟩

theorem mem_belowVertices₁ {v : Fin 15} {x : Fin 8} (hx : x ∈ indepCxQ₁.taxa)
    (hr : indepCxNetwork.graph.Reaches v (indepCxNetwork.leaf x)) :
    v ∈ indepCxNetwork.belowVertices (lsa isPhylogenetic (indepCxQ₁.taxa : Set (Fin 8))
      nontrivial₁.nonempty) (indepCxQ₁.taxa : Set (Fin 8)) :=
  ⟨by rw [lsa₁]; exact root_reaches _, x, hx, hr⟩

/-- The arcs of the induced subgraph on `{a, b, c, d}`. -/
abbrev B₁ : Set (Fin 14) := indepCxNetwork.belowArcs
  (lsa isPhylogenetic (indepCxQ₁.taxa : Set (Fin 8)) nontrivial₁.nonempty)
  (indepCxQ₁.taxa : Set (Fin 8))

theorem a_mem : (0 : Fin 8) ∈ indepCxQ₁.taxa := by rw [taxa₁]; decide

theorem d_mem : (3 : Fin 8) ∈ indepCxQ₁.taxa := by rw [taxa₁]; decide

/-- The arcs of the induced subgraph on `{a, b, c, d}` leaving a vertex. -/
theorem source_iff₁ (v : Fin 15) (c : Fin 14)
    (h : ∀ f : Fin 14, indepCxNetwork.graph.source f = v →
      (∃ x ∈ ({0, 3, 1, 2} : Finset (Fin 8)),
        indepCxNetwork.leaf x ∈ desc (indepCxNetwork.graph.target f)) → f = c)
    (hc : indepCxNetwork.graph.source c = v) :
    ∀ f ∈ indepCxNetwork.belowArcs (lsa isPhylogenetic (indepCxQ₁.taxa : Set (Fin 8))
      nontrivial₁.nonempty) (indepCxQ₁.taxa : Set (Fin 8)),
      indepCxNetwork.graph.source f = v ↔ f = c := by
  intro f hf
  refine ⟨fun hs => h f hs ?_, fun h' => h' ▸ hc⟩
  have := desc_of_ancestralArcs hf.2
  rwa [taxa₁] at this

theorem target_iff (v : Fin 15) (p : Fin 14)
    (h : ∀ f : Fin 14, indepCxNetwork.graph.target f = v ↔ f = p) {B : Set (Fin 14)} :
    ∀ f ∈ B, indepCxNetwork.graph.target f = v ↔ f = p := fun f _ => h f

theorem hv8 : (8 : Fin 15) ∈ indepCxNetwork.belowVertices
    (lsa isPhylogenetic (indepCxQ₁.taxa : Set (Fin 8)) nontrivial₁.nonempty)
    (indepCxQ₁.taxa : Set (Fin 8)) :=
  mem_belowVertices₁ a_mem (Relation.ReflTransGen.single ⟨6, rfl, rfl⟩)

theorem hv10 : (10 : Fin 15) ∈ indepCxNetwork.belowVertices
    (lsa isPhylogenetic (indepCxQ₁.taxa : Set (Fin 8)) nontrivial₁.nonempty)
    (indepCxQ₁.taxa : Set (Fin 8)) :=
  mem_belowVertices₁ d_mem (Relation.ReflTransGen.single ⟨10, rfl, rfl⟩)

theorem hv13 : (13 : Fin 15) ∈ indepCxNetwork.belowVertices
    (lsa isPhylogenetic (indepCxQ₁.taxa : Set (Fin 8)) nontrivial₁.nonempty)
    (indepCxQ₁.taxa : Set (Fin 8)) :=
  mem_belowVertices₁ d_mem
    ((Relation.ReflTransGen.single ⟨4, rfl, rfl⟩).tail ⟨10, rfl, rfl⟩)

theorem hb0 : (0 : Fin 14) ∈ B₁ := mem_belowArcs₁ a_mem
  ((Relation.ReflTransGen.single ⟨2, rfl, rfl⟩).tail ⟨6, rfl, rfl⟩)

theorem hb1 : (1 : Fin 14) ∈ B₁ := mem_belowArcs₁ d_mem
  ((Relation.ReflTransGen.single ⟨4, rfl, rfl⟩).tail ⟨10, rfl, rfl⟩)

theorem hb2 : (2 : Fin 14) ∈ B₁ := mem_belowArcs₁ a_mem (Relation.ReflTransGen.single ⟨6, rfl, rfl⟩)

theorem hb4 : (4 : Fin 14) ∈ B₁ := mem_belowArcs₁ d_mem (Relation.ReflTransGen.single ⟨10, rfl, rfl⟩)

theorem hb6 : (6 : Fin 14) ∈ B₁ := mem_belowArcs₁ a_mem Relation.ReflTransGen.refl

theorem hb10 : (10 : Fin 14) ∈ B₁ := mem_belowArcs₁ d_mem Relation.ReflTransGen.refl

theorem chain8 : (lsaNetwork isPhylogenetic _ nontrivial₁.nonempty).IsChainVertex ⟨8, hv8⟩ :=
  Indep.isChainVertex_lsaNetwork isPhylogenetic nontrivial₁ hv8 hb2
    (target_iff 8 2 (by decide)) hb6 (source_iff₁ 8 6 (by decide) rfl)

theorem chain10 : (lsaNetwork isPhylogenetic _ nontrivial₁.nonempty).IsChainVertex ⟨10, hv10⟩ :=
  Indep.isChainVertex_lsaNetwork isPhylogenetic nontrivial₁ hv10 hb4
    (target_iff 10 4 (by decide)) hb10 (source_iff₁ 10 10 (by decide) rfl)

theorem chain13 : (lsaNetwork isPhylogenetic _ nontrivial₁.nonempty).IsChainVertex ⟨13, hv13⟩ :=
  Indep.isChainVertex_lsaNetwork isPhylogenetic nontrivial₁ hv13 hb1
    (target_iff 13 1 (by decide)) hb4 (source_iff₁ 13 4 (by decide) rfl)

/-- The chain from `R` reaches `d`. -/
theorem chainReach13 : (lsaNetwork isPhylogenetic _ nontrivial₁.nonempty).ChainReach ⟨13, hv13⟩
    ((lsaNetwork isPhylogenetic _ nontrivial₁.nonempty).leaf ⟨3, d_mem⟩) :=
  (Relation.ReflTransGen.single ⟨chain13, ⟨4, hb4⟩, rfl, rfl⟩).tail
    ⟨chain10, ⟨10, hb10⟩, rfl, rfl⟩

/-- The arcs of `N` ancestral to both `{a, b, c, d}` and `{e, f, g, i}`. -/
theorem shared_arcs : ∀ e : Fin 14,
    (∃ x ∈ ({0, 3, 1, 2} : Finset (Fin 8)),
      indepCxNetwork.leaf x ∈ desc (indepCxNetwork.graph.target e)) →
    (∃ x ∈ ({4, 5, 6, 7} : Finset (Fin 8)),
      indepCxNetwork.leaf x ∈ desc (indepCxNetwork.graph.target e)) →
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 4 := by
  decide

/-- **No arc lies on an internal edge of both induced quartet trees.** -/
theorem not_shared_internal (e : Fin 14) :
    ¬ (IsQuarnetInternalArc indepCxNetwork isPhylogenetic _ nontrivial₁ e ∧
      IsQuarnetInternalArc indepCxNetwork isPhylogenetic _ nontrivial₂ e) := by
  rintro ⟨h₁, h₂⟩
  have ha₁ := desc_of_ancestralArcs h₁.1.2
  have ha₂ := desc_of_ancestralArcs h₂.1.2
  rw [taxa₁] at ha₁
  rw [taxa₂] at ha₂
  rcases shared_arcs e ha₁ ha₂ with rfl | rfl | rfl | rfl
  · exact Indep.not_isQuarnetInternalArc_of_root isPhylogenetic isBinary nontrivial₁
      (by rw [lsa₁]; rfl) hb1 (by rw [lsa₁]; rfl) (by decide) ⟨3, d_mem⟩
      ((Relation.ReflTransGen.single ⟨chain13, ⟨4, hb4⟩, rfl, rfl⟩).tail
        ⟨chain10, ⟨10, hb10⟩, rfl, rfl⟩) h₁
  · exact Indep.not_isQuarnetInternalArc_of_chainReach isPhylogenetic nontrivial₁ hb1 ⟨3, d_mem⟩
      ((Relation.ReflTransGen.single ⟨chain13, ⟨4, hb4⟩, rfl, rfl⟩).tail
        ⟨chain10, ⟨10, hb10⟩, rfl, rfl⟩) h₁
  · exact Indep.not_isQuarnetInternalArc_of_chainReach isPhylogenetic nontrivial₁ hb2 ⟨0, a_mem⟩
      (Relation.ReflTransGen.single ⟨chain8, ⟨6, hb6⟩, rfl, rfl⟩) h₁
  · exact Indep.not_isQuarnetInternalArc_of_chainReach isPhylogenetic nontrivial₁ hb4 ⟨3, d_mem⟩
      (Relation.ReflTransGen.single ⟨chain10, ⟨10, hb10⟩, rfl, rfl⟩) h₁

/-! ### Histories -/

/-- The arcs leaving each vertex. -/
def children : Fin 15 → Finset (Fin 14) :=
  ![∅, ∅, ∅, ∅, ∅, ∅, ∅, ∅, {6, 7}, {8, 9}, {10, 11}, {12, 13}, {2, 3}, {4, 5}, {0, 1}]

theorem source_iff : ∀ (v : Fin 15) (e : Fin 14),
    indepCxNetwork.graph.source e = v ↔ e ∈ children v := by
  decide

theorem arriving_eq (inj : Fin 15 → Finset (Finset (Fin 8)))
    (top : Fin 14 → Finset (Finset (Fin 8))) (v : Fin 15) :
    arriving indepCxNetwork inj top v = inj v ∪ (children v).biUnion top := by
  unfold arriving
  congr 2
  ext e
  simp [source_iff]

theorem taxaInj_eq (Y : Finset (Fin 8)) (v : Fin 15) :
    taxaInj indepCxNetwork Y v =
      (Y.filter fun x => indepCxNetwork.leaf x = v).image fun x => ({x} : Finset (Fin 8)) := by
  unfold taxaInj
  congr 1
  ext x
  simp

theorem isForest_iff (F : Finset (Finset (Fin 8))) :
    IsForest F ↔ (∀ A ∈ F, A.Nonempty) ∧ ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B :=
  Iff.rfl

/-- On the network, a history is determined by the forests at the tops of the arcs, those at the
bottom being the forests arriving at the targets; its weight is the product of the transition
probabilities. -/
theorem injWeight_eq (inj : Fin 15 → Finset (Finset (Fin 8)))
    (top : Fin 14 → Finset (Finset (Fin 8))) :
    injWeight indepCxNetwork indepCxMetric 0 inj
        (fun e => arriving indepCxNetwork inj top (indepCxNetwork.graph.target e)) top =
      ∏ e, kingmanTransition (indepCxMetric.length e)
        (arriving indepCxNetwork inj top (indepCxNetwork.graph.target e)) (top e) :=
  Indep.injWeight_tree isPhylogenetic (fun v hv => parent v hv) (fun _ => rfl) inj _ top
    fun _ => rfl

/-- A history without coalescence: its weight. -/
theorem prod_still (top : Fin 14 → Finset (Finset (Fin 8))) (hF : ∀ e, IsForest (top e)) :
    ∏ e, kingmanTransition (indepCxMetric.length e) (top e) (top e) =
      Real.exp (-∑ e, (((#(roots (top e))).choose 2 : ℕ) : ℝ) * indepCxMetric.length e) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_congr rfl fun e _ => ?_
  rw [kingmanTransition_apply_self (hF e)]

/-- The lower bound from a history without coalescence. -/
theorem eventMass_ge_still (Y : Finset (Fin 8)) (P : Finset (Finset (Fin 8)) → Prop)
    (top : Fin 14 → Finset (Finset (Fin 8)))
    (hbot : ∀ e, arriving indepCxNetwork (taxaInj indepCxNetwork Y) top
      (indepCxNetwork.graph.target e) = top e)
    (hF : ∀ e, IsForest (top e)) :
    Real.exp (-∑ e, (((#(roots (top e))).choose 2 : ℕ) : ℝ) * indepCxMetric.length e) *
        Indep.absMass (arriving indepCxNetwork (taxaInj indepCxNetwork Y) top 14) P ≤
      Indep.eventMass indepCxNetwork indepCxMetric 0 (taxaInj indepCxNetwork Y) P := by
  have h := Indep.eventMass_ge isPhylogenetic isMetric ⟨le_rfl, zero_le_one⟩
    (validInj_taxaInj (N := indepCxNetwork) Y) P
    (fun e => arriving indepCxNetwork (taxaInj indepCxNetwork Y) top (indepCxNetwork.graph.target e))
    top
  rw [injWeight_eq] at h
  simp only [hbot] at h
  rwa [prod_still top hF] at h

/-! ### The concordance factors -/

/-- The history of the lineages of `a, b, c, d` without coalescence. -/
def topT : Fin 14 → Finset (Finset (Fin 8)) :=
  ![{{0}, {1}, {2}}, {{3}}, {{0}}, {{1}, {2}}, {{3}}, ∅, {{0}}, ∅, {{1}}, {{2}}, {{3}}, ∅, ∅, ∅]

/-- The history of the lineages of `e, f, g, i` without coalescence. -/
def topU : Fin 14 → Finset (Finset (Fin 8)) :=
  ![{{4}}, {{5}, {6}, {7}}, {{4}}, ∅, {{5}}, {{6}, {7}}, ∅, {{4}}, ∅, ∅, ∅, {{5}}, {{6}}, {{7}}]

set_option maxRecDepth 100000 in
theorem botT : ∀ e, arriving indepCxNetwork (taxaInj indepCxNetwork {0, 1, 2, 3}) topT
    (indepCxNetwork.graph.target e) = topT e := by
  intro e
  rw [arriving_eq, taxaInj_eq]
  revert e
  decide

set_option maxRecDepth 100000 in
theorem botU : ∀ e, arriving indepCxNetwork (taxaInj indepCxNetwork {4, 5, 6, 7}) topU
    (indepCxNetwork.graph.target e) = topU e := by
  intro e
  rw [arriving_eq, taxaInj_eq]
  revert e
  decide

set_option maxRecDepth 100000 in
theorem rootT : arriving indepCxNetwork (taxaInj indepCxNetwork {0, 1, 2, 3}) topT 14 =
    {{0}, {1}, {2}, {3}} := by
  rw [arriving_eq, taxaInj_eq]
  decide

set_option maxRecDepth 100000 in
theorem rootU : arriving indepCxNetwork (taxaInj indepCxNetwork {4, 5, 6, 7}) topU 14 =
    {{4}, {5}, {6}, {7}} := by
  rw [arriving_eq, taxaInj_eq]
  decide

set_option maxRecDepth 100000 in
theorem forestT : ∀ e, IsForest (topT e) := by
  intro e
  rw [isForest_iff]
  revert e
  decide

set_option maxRecDepth 100000 in
theorem forestU : ∀ e, IsForest (topU e) := by
  intro e
  rw [isForest_iff]
  revert e
  decide

set_option maxRecDepth 100000 in
theorem chooseT : ∀ e, (#(roots (topT e))).choose 2 = (![3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
    Fin 14 → ℕ) e := by
  decide

set_option maxRecDepth 100000 in
theorem chooseU : ∀ e, (#(roots (topU e))).choose 2 = (![0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :
    Fin 14 → ℕ) e := by
  decide

theorem sumT : ∑ e, (((#(roots (topT e))).choose 2 : ℕ) : ℝ) * indepCxMetric.length e =
    4 / 1000 := by
  simp only [chooseT]
  simp [Fin.sum_univ_succ, indepCxMetric]
  norm_num

theorem sumU : ∑ e, (((#(roots (topU e))).choose 2 : ℕ) : ℝ) * indepCxMetric.length e =
    4 / 1000 := by
  simp only [chooseU]
  simp [Fin.sum_univ_succ, indepCxMetric]
  norm_num

/-- Four singleton lineages above the root show a quartet tree with probability at least `1/3`: the
first merge is one of its two cherries with probability `2/6`. -/
theorem absMass_four {a b c d : Fin 8} (q : QuartetTree (Fin 8))
    (hF : IsForest ({{a}, {b}, {c}, {d}} : Finset (Finset (Fin 8))))
    (hr : #(roots ({{a}, {b}, {c}, {d}} : Finset (Finset (Fin 8)))) = 4)
    (ha : {a} ∈ roots ({{a}, {b}, {c}, {d}} : Finset (Finset (Fin 8))))
    (hb : {b} ∈ roots ({{a}, {b}, {c}, {d}} : Finset (Finset (Fin 8))))
    (hc : {c} ∈ roots ({{a}, {b}, {c}, {d}} : Finset (Finset (Fin 8))))
    (hd : {d} ∈ roots ({{a}, {b}, {c}, {d}} : Finset (Finset (Fin 8))))
    (hab : ({a} : Finset (Fin 8)) ≠ {b}) (hcd : ({c} : Finset (Fin 8)) ≠ {d})
    (hne : insert ({a} ∪ {b}) ({{a}, {b}, {c}, {d}} : Finset (Finset (Fin 8))) ≠
      insert ({c} ∪ {d}) {{a}, {b}, {c}, {d}})
    (hq₁ : ({a} ∪ {b}) ∩ q.taxa ∈ q.val) (hq₂ : ({c} ∪ {d}) ∩ q.taxa ∈ q.val) :
    1 / 3 ≤ Indep.absMass ({{a}, {b}, {c}, {d}} : Finset (Finset (Fin 8))) (Indep.Shows q) := by
  set F : Finset (Finset (Fin 8)) := {{a}, {b}, {c}, {d}} with hFdef
  have hS : ({insert ({a} ∪ {b}) F, insert ({c} ∪ {d}) F} : Finset (Finset (Finset (Fin 8)))) ⊆
      merges F := by
    intro F' hF'
    rcases mem_insert.1 hF' with rfl | hF'
    · exact mem_merges.2 ⟨_, ha, _, hb, hab, rfl⟩
    · rw [mem_singleton.1 hF']
      exact mem_merges.2 ⟨_, hc, _, hd, hcd, rfl⟩
  have h := Indep.absMass_ge_sum hF (by omega) (Indep.Shows q) hS
  rw [sum_pair hne, Indep.absMass_show_eq_one ((hF.of_mem_merges (hS (mem_insert_self _ _))).1)
    (mem_insert_self _ _) hq₁,
    Indep.absMass_show_eq_one ((hF.of_mem_merges (hS (mem_insert_of_mem (mem_singleton_self _)))).1)
    (mem_insert_self _ _) hq₂, hr] at h
  have h6 : (((Nat.choose 4 2 : ℕ) : ℝ))⁻¹ * (1 + 1) = 1 / 3 := by norm_num [Nat.choose]
  linarith

/-- A minor quartet tree on `{a, b, c, d}` has probability at least `e^{-4/1000}/3`. -/
theorem nmscCF_ge_T (q : QuartetTree (Fin 8)) (hq : q.taxa = {0, 1, 2, 3})
    (h : 1 / 3 ≤ Indep.absMass ({{0}, {1}, {2}, {3}} : Finset (Finset (Fin 8))) (Indep.Shows q)) :
    Real.exp (-(4 / 1000)) / 3 ≤ nmscCF indepCxNetwork indepCxMetric 0 q := by
  rw [Indep.nmscCF_eq_eventMass isPhylogenetic isMetric ⟨le_rfl, zero_le_one⟩ q
    (Z := {0, 1, 2, 3}) hq.le]
  have h' := eventMass_ge_still {0, 1, 2, 3} (Indep.Shows q) topT botT forestT
  rw [sumT, rootT] at h'
  calc Real.exp (-(4 / 1000)) / 3 ≤ Real.exp (-(4 / 1000)) * Indep.absMass _ (Indep.Shows q) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ ≤ _ := h'

/-- A minor quartet tree on `{e, f, g, i}` has probability at least `e^{-4/1000}/3`. -/
theorem nmscCF_ge_U (q : QuartetTree (Fin 8)) (hq : q.taxa = {4, 5, 6, 7})
    (h : 1 / 3 ≤ Indep.absMass ({{4}, {5}, {6}, {7}} : Finset (Finset (Fin 8))) (Indep.Shows q)) :
    Real.exp (-(4 / 1000)) / 3 ≤ nmscCF indepCxNetwork indepCxMetric 0 q := by
  rw [Indep.nmscCF_eq_eventMass isPhylogenetic isMetric ⟨le_rfl, zero_le_one⟩ q
    (Z := {4, 5, 6, 7}) hq.le]
  have h' := eventMass_ge_still {4, 5, 6, 7} (Indep.Shows q) topU botU forestU
  rw [sumU, rootU] at h'
  calc Real.exp (-(4 / 1000)) / 3 ≤ Real.exp (-(4 / 1000)) * Indep.absMass _ (Indep.Shows q) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ ≤ _ := h'

/-! ### The two quartet trees together -/

/-- The history of all the lineages in which only the two cherries `(a, e)` and `(d, f)` coalesce
below the root. -/
def topS : Fin 14 → Finset (Finset (Fin 8)) :=
  ![{{0}, {4}, {0, 4}, {1}, {2}}, {{3}, {5}, {3, 5}, {6}, {7}}, {{0}, {4}, {0, 4}}, {{1}, {2}},
    {{3}, {5}, {3, 5}}, {{6}, {7}}, {{0}}, {{4}}, {{1}}, {{2}}, {{3}}, {{5}}, {{6}}, {{7}}]

/-- The lineages of all the taxa. -/
abbrev allTaxa : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6, 7}

set_option maxRecDepth 100000 in
theorem botS : ∀ e : Fin 14, e ≠ 2 → e ≠ 4 →
    arriving indepCxNetwork (taxaInj indepCxNetwork allTaxa) topS
      (indepCxNetwork.graph.target e) = topS e := by
  intro e
  rw [arriving_eq, taxaInj_eq]
  revert e
  decide

set_option maxRecDepth 100000 in
theorem botS2 : arriving indepCxNetwork (taxaInj indepCxNetwork allTaxa) topS
    (indepCxNetwork.graph.target 2) = ({0, 4} : Finset (Fin 8)).image fun x => {x} := by
  rw [arriving_eq, taxaInj_eq]
  decide

set_option maxRecDepth 100000 in
theorem botS4 : arriving indepCxNetwork (taxaInj indepCxNetwork allTaxa) topS
    (indepCxNetwork.graph.target 4) = ({3, 5} : Finset (Fin 8)).image fun x => {x} := by
  rw [arriving_eq, taxaInj_eq]
  decide

set_option maxRecDepth 100000 in
theorem rootS : arriving indepCxNetwork (taxaInj indepCxNetwork allTaxa) topS 14 =
    {{0}, {4}, {0, 4}, {1}, {2}, {3}, {5}, {3, 5}, {6}, {7}} := by
  rw [arriving_eq, taxaInj_eq]
  decide

set_option maxRecDepth 100000 in
theorem forestS : ∀ e, IsForest (topS e) := by
  intro e
  rw [isForest_iff]
  revert e
  decide

set_option maxRecDepth 100000 in
theorem chooseS : ∀ e, (#(roots (topS e))).choose 2 = (![3, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :
    Fin 14 → ℕ) e := by
  decide

theorem sumS : ∑ e, (((#(roots (topS e))).choose 2 : ℕ) : ℝ) * indepCxMetric.length e =
    8 / 1000 := by
  simp only [chooseS]
  simp [Fin.sum_univ_succ, indepCxMetric]
  norm_num

/-- The weight of the history: `(1 - e^{-100})² e^{-8/1000}`. -/
theorem weightS : ∏ e, kingmanTransition (indepCxMetric.length e)
      (arriving indepCxNetwork (taxaInj indepCxNetwork allTaxa) topS
        (indepCxNetwork.graph.target e)) (topS e) =
    (1 - Real.exp (-100)) ^ 2 * Real.exp (-(8 / 1000)) := by
  have hcherry : ∀ e : Fin 14, (e = 2 ∨ e = 4) →
      kingmanTransition (indepCxMetric.length e)
        (arriving indepCxNetwork (taxaInj indepCxNetwork allTaxa) topS
          (indepCxNetwork.graph.target e)) (topS e) = 1 - Real.exp (-100) := by
    rintro e (rfl | rfl)
    · rw [botS2, show topS 2 = insert {0, 4} (({0, 4} : Finset (Fin 8)).image fun x => {x}) by
        decide, kingmanTransition_singletons_cherry (by decide)]
      rfl
    · rw [botS4, show topS 4 = insert {3, 5} (({3, 5} : Finset (Fin 8)).image fun x => {x}) by
        decide, kingmanTransition_singletons_cherry (by decide)]
      rfl
  have hone : ∀ e : Fin 14, (e = 2 ∨ e = 4) →
      kingmanTransition (indepCxMetric.length e) (topS e) (topS e) = 1 := by
    intro e he
    rw [kingmanTransition_apply_self (forestS e), chooseS]
    rcases he with rfl | rfl <;> simp
  have hsplit : ∀ e : Fin 14, kingmanTransition (indepCxMetric.length e)
      (arriving indepCxNetwork (taxaInj indepCxNetwork allTaxa) topS
        (indepCxNetwork.graph.target e)) (topS e) =
      (if e = 2 ∨ e = 4 then 1 - Real.exp (-100) else 1) *
        kingmanTransition (indepCxMetric.length e) (topS e) (topS e) := by
    intro e
    by_cases he : e = 2 ∨ e = 4
    · simp only [he, ↓reduceIte]
      rw [hcherry e he, hone e he, mul_one]
    · simp only [he, ↓reduceIte, one_mul]
      push Not at he
      rw [botS e he.1 he.2]
  rw [prod_congr rfl fun e _ => hsplit e, prod_mul_distrib, prod_still topS forestS, sumS]
  congr 1
  simp [Fin.prod_univ_succ]
  ring

/-- The forest arriving at the root in the history. -/
abbrev FS : Finset (Finset (Fin 8)) := {{0}, {4}, {0, 4}, {1}, {2}, {3}, {5}, {3, 5}, {6}, {7}}

theorem val₁ : indepCxQ₁.val = {{0, 3}, {1, 2}} := quartetTree_val _ _ _ _ _

theorem val₂ : indepCxQ₂.val = {{4, 5}, {6, 7}} := quartetTree_val _ _ _ _ _

/-- A forest containing clusters that decide both quartet trees shows both. -/
theorem absMass_both {F : Finset (Finset (Fin 8))} (hF : IsForest F) {C₁ C₂ : Finset (Fin 8)}
    (h₁ : C₁ ∈ F) (h₂ : C₂ ∈ F) (hq₁ : C₁ ∩ {0, 3, 1, 2} ∈ ({{0, 3}, {1, 2}} : Finset (Finset (Fin 8))))
    (hq₂ : C₂ ∩ {4, 5, 6, 7} ∈ ({{4, 5}, {6, 7}} : Finset (Finset (Fin 8)))) :
    Indep.absMass F (fun G => Indep.Shows indepCxQ₁ G ∧ Indep.Shows indepCxQ₂ G) = 1 :=
  Indep.absMass_shows_eq_one hF h₁ h₂ (by rwa [taxa₁, val₁]) (by rwa [taxa₂, val₂])

/-- Five roots, of which one merge decides both quartet trees. -/
theorem absMass_five_one {F : Finset (Finset (Fin 8))} (hF : IsForest F) (hr : #(roots F) = 5)
    {X Y : Finset (Fin 8)} (hX : X ∈ roots F) (hY : Y ∈ roots F) (hXY : X ≠ Y)
    {C₁ C₂ : Finset (Fin 8)} (h₁ : C₁ ∈ insert (X ∪ Y) F) (h₂ : C₂ ∈ insert (X ∪ Y) F)
    (hq₁ : C₁ ∩ {0, 3, 1, 2} ∈ ({{0, 3}, {1, 2}} : Finset (Finset (Fin 8))))
    (hq₂ : C₂ ∩ {4, 5, 6, 7} ∈ ({{4, 5}, {6, 7}} : Finset (Finset (Fin 8)))) :
    1 / 10 ≤ Indep.absMass F (fun G => Indep.Shows indepCxQ₁ G ∧ Indep.Shows indepCxQ₂ G) := by
  have hm : insert (X ∪ Y) F ∈ merges F := mem_merges.2 ⟨X, hX, Y, hY, hXY, rfl⟩
  have h := Indep.absMass_ge_sum hF (by omega)
    (fun G => Indep.Shows indepCxQ₁ G ∧ Indep.Shows indepCxQ₂ G) (singleton_subset_iff.2 hm)
  rw [sum_singleton, absMass_both (hF.of_mem_merges hm).1 h₁ h₂ hq₁ hq₂, hr] at h
  have h10 : (((Nat.choose 5 2 : ℕ) : ℝ))⁻¹ * 1 = 1 / 10 := by norm_num [Nat.choose]
  linarith

/-- Five roots, of which two merges decide both quartet trees. -/
theorem absMass_five_two {F : Finset (Finset (Fin 8))} (hF : IsForest F) (hr : #(roots F) = 5)
    {X Y X' Y' : Finset (Fin 8)} (hX : X ∈ roots F) (hY : Y ∈ roots F) (hXY : X ≠ Y)
    (hX' : X' ∈ roots F) (hY' : Y' ∈ roots F) (hXY' : X' ≠ Y')
    (hne : insert (X ∪ Y) F ≠ insert (X' ∪ Y') F)
    {C₁ C₂ C₁' C₂' : Finset (Fin 8)} (h₁ : C₁ ∈ insert (X ∪ Y) F) (h₂ : C₂ ∈ insert (X ∪ Y) F)
    (hq₁ : C₁ ∩ {0, 3, 1, 2} ∈ ({{0, 3}, {1, 2}} : Finset (Finset (Fin 8))))
    (hq₂ : C₂ ∩ {4, 5, 6, 7} ∈ ({{4, 5}, {6, 7}} : Finset (Finset (Fin 8))))
    (h₁' : C₁' ∈ insert (X' ∪ Y') F) (h₂' : C₂' ∈ insert (X' ∪ Y') F)
    (hq₁' : C₁' ∩ {0, 3, 1, 2} ∈ ({{0, 3}, {1, 2}} : Finset (Finset (Fin 8))))
    (hq₂' : C₂' ∩ {4, 5, 6, 7} ∈ ({{4, 5}, {6, 7}} : Finset (Finset (Fin 8)))) :
    2 / 10 ≤ Indep.absMass F (fun G => Indep.Shows indepCxQ₁ G ∧ Indep.Shows indepCxQ₂ G) := by
  have hm : insert (X ∪ Y) F ∈ merges F := mem_merges.2 ⟨X, hX, Y, hY, hXY, rfl⟩
  have hm' : insert (X' ∪ Y') F ∈ merges F := mem_merges.2 ⟨X', hX', Y', hY', hXY', rfl⟩
  have hS : ({insert (X ∪ Y) F, insert (X' ∪ Y') F} : Finset (Finset (Finset (Fin 8)))) ⊆
      merges F := by
    intro G hG
    rcases mem_insert.1 hG with rfl | hG
    · exact hm
    · rw [mem_singleton.1 hG]
      exact hm'
  have h := Indep.absMass_ge_sum hF (by omega)
    (fun G => Indep.Shows indepCxQ₁ G ∧ Indep.Shows indepCxQ₂ G) hS
  rw [sum_pair hne, absMass_both (hF.of_mem_merges hm).1 h₁ h₂ hq₁ hq₂,
    absMass_both (hF.of_mem_merges hm').1 h₁' h₂' hq₁' hq₂', hr] at h
  have h10 : (((Nat.choose 5 2 : ℕ) : ℝ))⁻¹ * (1 + 1) = 2 / 10 := by norm_num [Nat.choose]
  linarith

/-- The merge of two roots of a forest. -/
theorem merge_mem (F : Finset (Finset (Fin 8))) {X Y : Finset (Fin 8)} (hX : X ∈ roots F)
    (hY : Y ∈ roots F) (hXY : X ≠ Y) : insert (X ∪ Y) F ∈ merges F :=
  mem_merges.2 ⟨X, hX, Y, hY, hXY, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- **Above the root**, the six lineages show both quartet trees with probability at least `3/25`. -/
theorem absMass_FS :
    3 / 25 ≤ Indep.absMass FS (fun G => Indep.Shows indepCxQ₁ G ∧ Indep.Shows indepCxQ₂ G) := by
  have hF : IsForest FS := by rw [isForest_iff]; decide +kernel
  have hr : #(roots FS) = 6 := by decide +kernel
  have hm : ∀ X Y : Finset (Fin 8), X ∈ roots FS → Y ∈ roots FS → X ≠ Y →
      insert (X ∪ Y) FS ∈ merges FS := fun X Y hX hY hXY => merge_mem FS hX hY hXY
  have hS : ({insert ({0, 4} ∪ {3, 5}) FS, insert ({1} ∪ {2}) FS, insert ({6} ∪ {7}) FS,
      insert ({1} ∪ {6}) FS, insert ({1} ∪ {7}) FS, insert ({2} ∪ {6}) FS,
      insert ({2} ∪ {7}) FS} : Finset (Finset (Finset (Fin 8)))) ⊆ merges FS := by
    refine insert_subset_iff.2 ⟨hm {0, 4} {3, 5} (by decide +kernel) (by decide +kernel) (by decide +kernel), insert_subset_iff.2
      ⟨hm {1} {2} (by decide +kernel) (by decide +kernel) (by decide +kernel), insert_subset_iff.2 ⟨hm {6} {7} (by decide +kernel) (by decide +kernel) (by decide +kernel), insert_subset_iff.2
      ⟨hm {1} {6} (by decide +kernel) (by decide +kernel) (by decide +kernel), insert_subset_iff.2 ⟨hm {1} {7} (by decide +kernel) (by decide +kernel) (by decide +kernel), insert_subset_iff.2
      ⟨hm {2} {6} (by decide +kernel) (by decide +kernel) (by decide +kernel), singleton_subset_iff.2 (hm {2} {7} (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩⟩⟩⟩⟩
  have h := Indep.absMass_ge_sum hF (by omega)
    (fun G => Indep.Shows indepCxQ₁ G ∧ Indep.Shows indepCxQ₂ G) hS
  have hfor : ∀ X Y : Finset (Fin 8), X ∈ roots FS → Y ∈ roots FS → X ≠ Y →
      IsForest (insert (X ∪ Y) FS) := fun X Y hX hY hXY => (hF.of_mem_merges (hm X Y hX hY hXY)).1
  rw [sum_insert (by decide +kernel), sum_insert (by decide +kernel), sum_insert (by decide +kernel),
    sum_insert (by decide +kernel), sum_insert (by decide +kernel), sum_insert (by decide +kernel),
    sum_singleton, hr] at h
  have hAD := absMass_both (hfor {0, 4} {3, 5} (by decide +kernel) (by decide +kernel)
    (by decide +kernel)) (C₁ := {0, 4} ∪ {3, 5}) (C₂ := {0, 4} ∪ {3, 5})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hBC := absMass_five_two (hfor {1} {2} (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel) (X := {0, 4}) (Y := {3, 5}) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (X' := {6}) (Y' := {7}) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (C₁ := {0, 4} ∪ {3, 5})
      (C₂ := {0, 4} ∪ {3, 5}) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (C₁' := {1} ∪ {2}) (C₂' := {6} ∪ {7}) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hGI := absMass_five_two (hfor {6} {7} (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel) (X := {0, 4}) (Y := {3, 5}) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (X' := {1}) (Y' := {2}) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (C₁ := {0, 4} ∪ {3, 5})
      (C₂ := {0, 4} ∪ {3, 5}) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (C₁' := {1} ∪ {2}) (C₂' := {6} ∪ {7}) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hcross : ∀ X Y : Finset (Fin 8), X ∈ roots FS → Y ∈ roots FS → X ≠ Y →
      #(roots (insert (X ∪ Y) FS)) = 5 → {0, 4} ∈ roots (insert (X ∪ Y) FS) →
      {3, 5} ∈ roots (insert (X ∪ Y) FS) →
      1 / 10 ≤ Indep.absMass (insert (X ∪ Y) FS)
        (fun G => Indep.Shows indepCxQ₁ G ∧ Indep.Shows indepCxQ₂ G) :=
    fun X Y hX hY hXY hr5 h04 h35 => absMass_five_one (hfor X Y hX hY hXY) hr5 h04 h35
      (by decide) (C₁ := {0, 4} ∪ {3, 5}) (C₂ := {0, 4} ∪ {3, 5}) (mem_insert_self _ _)
      (mem_insert_self _ _) (by decide) (by decide)
  have hBG := hcross {1} {6} (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hBI := hcross {1} {7} (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hCG := hcross {2} {6} (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hCI := hcross {2} {7} (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h15 : (((Nat.choose 6 2 : ℕ) : ℝ))⁻¹ = 1 / 15 := by norm_num [Nat.choose]
  rw [h15] at h
  have hsum := add_le_add (le_of_eq hAD.symm) (add_le_add hBC (add_le_add hGI
    (add_le_add hBG (add_le_add hBI (add_le_add hCG hCI)))))
  calc (3 : ℝ) / 25 = 1 / 15 * (1 + (2 / 10 + (2 / 10 + (1 / 10 + (1 / 10 + (1 / 10 + 1 / 10)))))) := by
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := h

/-! ### The dependence -/

/-- **The probability of both quartet trees** is at least `(1 - e^{-100})² e^{-8/1000} · 3/25`. -/
theorem joint_ge : (1 - Real.exp (-100)) ^ 2 * Real.exp (-(8 / 1000)) * (3 / 25) ≤
    nmscJointCF indepCxNetwork indepCxMetric 0 indepCxQ₁ indepCxQ₂ := by
  rw [Indep.nmscJointCF_eq_eventMass isPhylogenetic isMetric ⟨le_rfl, zero_le_one⟩ _ _
    (Z := allTaxa) (by rw [taxa₁]; decide) (by rw [taxa₂]; decide)]
  have h := Indep.eventMass_ge isPhylogenetic isMetric ⟨le_rfl, zero_le_one⟩
    (validInj_taxaInj (N := indepCxNetwork) allTaxa)
    (fun G => Indep.Shows indepCxQ₁ G ∧ Indep.Shows indepCxQ₂ G)
    (fun e => arriving indepCxNetwork (taxaInj indepCxNetwork allTaxa) topS
      (indepCxNetwork.graph.target e)) topS
  rw [injWeight_eq, weightS, show indepCxNetwork.root = 14 from rfl, rootS] at h
  calc _ ≤ (1 - Real.exp (-100)) ^ 2 * Real.exp (-(8 / 1000)) *
        Indep.absMass FS (fun G => Indep.Shows indepCxQ₁ G ∧ Indep.Shows indepCxQ₂ G) :=
        mul_le_mul_of_nonneg_left absMass_FS (by positivity)
    _ ≤ _ := h

/-- The quartet tree `ab|cd`. -/
def qab : QuartetTree (Fin 8) := quartetTree 0 1 2 3 (by decide)

/-- The quartet tree `ac|bd`. -/
def qac : QuartetTree (Fin 8) := quartetTree 0 2 1 3 (by decide)

/-- The quartet tree `eg|fi`. -/
def qeg : QuartetTree (Fin 8) := quartetTree 4 6 5 7 (by decide)

/-- The quartet tree `ei|fg`. -/
def qei : QuartetTree (Fin 8) := quartetTree 4 7 5 6 (by decide)

set_option maxRecDepth 100000 in
theorem ne_ab_ac : qab ≠ qac := fun h => absurd (congrArg Subtype.val h)
  (by simp only [qab, qac, quartetTree_val]; decide)

set_option maxRecDepth 100000 in
theorem ne_ab_q₁ : qab ≠ indepCxQ₁ := fun h => absurd (congrArg Subtype.val h)
  (by simp only [qab, indepCxQ₁, quartetTree_val]; decide)

set_option maxRecDepth 100000 in
theorem ne_ac_q₁ : qac ≠ indepCxQ₁ := fun h => absurd (congrArg Subtype.val h)
  (by simp only [qac, indepCxQ₁, quartetTree_val]; decide)

set_option maxRecDepth 100000 in
theorem ne_eg_ei : qeg ≠ qei := fun h => absurd (congrArg Subtype.val h)
  (by simp only [qeg, qei, quartetTree_val]; decide)

set_option maxRecDepth 100000 in
theorem ne_eg_q₂ : qeg ≠ indepCxQ₂ := fun h => absurd (congrArg Subtype.val h)
  (by simp only [qeg, indepCxQ₂, quartetTree_val]; decide)

set_option maxRecDepth 100000 in
theorem ne_ei_q₂ : qei ≠ indepCxQ₂ := fun h => absurd (congrArg Subtype.val h)
  (by simp only [qei, indepCxQ₂, quartetTree_val]; decide)

set_option maxRecDepth 100000 in
theorem treesOn₁ : treesOn indepCxQ₁.taxa = {qab, qac, indepCxQ₁} := by
  have hne₁ := ne_ab_ac
  have hne₂ := ne_ab_q₁
  have hne₃ := ne_ac_q₁
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rw [mem_treesOn, taxa₁]
    rcases hr with rfl | rfl | rfl
    · simp only [qab, quartetTree_taxa]
      decide
    · simp only [qac, quartetTree_taxa]
      decide
    · exact taxa₁
  · rw [card_treesOn indepCxQ₁.card_taxa, card_insert_of_notMem (by simp [hne₁, hne₂]),
      card_insert_of_notMem (by simp [hne₃]), card_singleton]

set_option maxRecDepth 100000 in
theorem treesOn₂ : treesOn indepCxQ₂.taxa = {qeg, qei, indepCxQ₂} := by
  have hne₁ := ne_eg_ei
  have hne₂ := ne_eg_q₂
  have hne₃ := ne_ei_q₂
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rw [mem_treesOn, taxa₂]
    rcases hr with rfl | rfl | rfl
    · simp only [qeg, quartetTree_taxa]
      decide
    · simp only [qei, quartetTree_taxa]
      decide
    · exact taxa₂
  · rw [card_treesOn indepCxQ₂.card_taxa, card_insert_of_notMem (by simp [hne₁, hne₂]),
      card_insert_of_notMem (by simp [hne₃]), card_singleton]

set_option maxRecDepth 100000 in
theorem cf_qab : Real.exp (-(4 / 1000)) / 3 ≤ nmscCF indepCxNetwork indepCxMetric 0 qab := by
  refine nmscCF_ge_T qab (by simp only [qab, quartetTree_taxa]) ?_
  exact absMass_four (a := 0) (b := 1) (c := 2) (d := 3) qab (by rw [isForest_iff]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp only [qab, quartetTree_taxa, quartetTree_val]; decide)
    (by simp only [qab, quartetTree_taxa, quartetTree_val]; decide)

set_option maxRecDepth 100000 in
theorem cf_qac : Real.exp (-(4 / 1000)) / 3 ≤ nmscCF indepCxNetwork indepCxMetric 0 qac := by
  refine nmscCF_ge_T qac (by simp only [qac, quartetTree_taxa]; decide) ?_
  have h := absMass_four (a := 0) (b := 2) (c := 1) (d := 3) qac (by rw [isForest_iff]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp only [qac, quartetTree_taxa, quartetTree_val]; decide)
    (by simp only [qac, quartetTree_taxa, quartetTree_val]; decide)
  rwa [show ({{0}, {2}, {1}, {3}} : Finset (Finset (Fin 8))) = {{0}, {1}, {2}, {3}} by decide] at h

set_option maxRecDepth 100000 in
theorem cf_qeg : Real.exp (-(4 / 1000)) / 3 ≤ nmscCF indepCxNetwork indepCxMetric 0 qeg := by
  refine nmscCF_ge_U qeg (by simp only [qeg, quartetTree_taxa]; decide) ?_
  have h := absMass_four (a := 4) (b := 6) (c := 5) (d := 7) qeg (by rw [isForest_iff]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp only [qeg, quartetTree_taxa, quartetTree_val]; decide)
    (by simp only [qeg, quartetTree_taxa, quartetTree_val]; decide)
  rwa [show ({{4}, {6}, {5}, {7}} : Finset (Finset (Fin 8))) = {{4}, {5}, {6}, {7}} by decide] at h

set_option maxRecDepth 100000 in
theorem cf_qei : Real.exp (-(4 / 1000)) / 3 ≤ nmscCF indepCxNetwork indepCxMetric 0 qei := by
  refine nmscCF_ge_U qei (by simp only [qei, quartetTree_taxa]; decide) ?_
  have h := absMass_four (a := 4) (b := 7) (c := 5) (d := 6) qei (by rw [isForest_iff]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp only [qei, quartetTree_taxa, quartetTree_val]; decide)
    (by simp only [qei, quartetTree_taxa, quartetTree_val]; decide)
  rwa [show ({{4}, {7}, {5}, {6}} : Finset (Finset (Fin 8))) = {{4}, {5}, {6}, {7}} by decide] at h

/-- **Each concordance factor** is at most `1 - (2/3) e^{-4/1000}`. -/
theorem cf₁_le : nmscCF indepCxNetwork indepCxMetric 0 indepCxQ₁ ≤
    1 - 2 * (Real.exp (-(4 / 1000)) / 3) := by
  have h := sum_nmscCF isPhylogenetic isMetric ⟨le_rfl, zero_le_one⟩ indepCxQ₁.card_taxa
  have hne₁ : qab ∉ ({qac, indepCxQ₁} : Finset (QuartetTree (Fin 8))) := by
    simp [ne_ab_ac, ne_ab_q₁]
  have hne₂ : qac ∉ ({indepCxQ₁} : Finset (QuartetTree (Fin 8))) := by
    simp [ne_ac_q₁]
  rw [treesOn₁, sum_insert hne₁, sum_insert hne₂, sum_singleton] at h
  linarith [cf_qab, cf_qac]

theorem cf₂_le : nmscCF indepCxNetwork indepCxMetric 0 indepCxQ₂ ≤
    1 - 2 * (Real.exp (-(4 / 1000)) / 3) := by
  have h := sum_nmscCF isPhylogenetic isMetric ⟨le_rfl, zero_le_one⟩ indepCxQ₂.card_taxa
  have hne₁ : qeg ∉ ({qei, indepCxQ₂} : Finset (QuartetTree (Fin 8))) := by
    simp [ne_eg_ei, ne_eg_q₂]
  have hne₂ : qei ∉ ({indepCxQ₂} : Finset (QuartetTree (Fin 8))) := by
    simp [ne_ei_q₂]
  rw [treesOn₂, sum_insert hne₁, sum_insert hne₂, sum_singleton] at h
  linarith [cf_qeg, cf_qei]

/-- **The two quartet trees are not independent.** -/
theorem dependent : nmscJointCF indepCxNetwork indepCxMetric 0 indepCxQ₁ indepCxQ₂ ≠
    nmscCF indepCxNetwork indepCxMetric 0 indepCxQ₁ *
      nmscCF indepCxNetwork indepCxMetric 0 indepCxQ₂ := by
  intro heq
  have hJ := joint_ge
  have hx := cf₁_le
  have hy := cf₂_le
  have hx0 := (nmscCF_pos isPhylogenetic isMetric ⟨le_rfl, zero_le_one⟩ indepCxQ₁).le
  have hy0 := (nmscCF_pos isPhylogenetic isMetric ⟨le_rfl, zero_le_one⟩ indepCxQ₂).le
  have e4 := Real.add_one_le_exp (-(4 / 1000))
  have e8 := Real.add_one_le_exp (-(8 / 1000))
  have e100 : Real.exp (-100) ≤ 1 / 101 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 100])
  set x := nmscCF indepCxNetwork indepCxMetric 0 indepCxQ₁
  set y := nmscCF indepCxNetwork indepCxMetric 0 indepCxQ₂
  have hx' : x ≤ 1008 / 3000 := by linarith
  have hy' : y ≤ 1008 / 3000 := by linarith
  have hxy : x * y ≤ (1008 / 3000) * (1008 / 3000) := mul_le_mul hx' hy' hy0 (by norm_num)
  have hA : (100 / 101 : ℝ) ≤ 1 - Real.exp (-100) := by linarith
  have hB : (992 / 1000 : ℝ) ≤ Real.exp (-(8 / 1000)) := by linarith
  have hLB : (100 / 101 : ℝ) ^ 2 * (992 / 1000) * (3 / 25) ≤
      (1 - Real.exp (-100)) ^ 2 * Real.exp (-(8 / 1000)) * (3 / 25) := by
    gcongr
  have hnum : (1008 / 3000 : ℝ) * (1008 / 3000) < (100 / 101) ^ 2 * (992 / 1000) * (3 / 25) := by
    norm_num
  linarith

end IndepCx

/-- **The reading of `snaq:indep` with the internal edges of the 4-taxon networks fails**: on the
binary tree `indepCxNetwork` with the parameters `indepCxMetric`, the taxa of `ad|bc` and of
`ef|gi` are disjoint and no arc lies on an internal edge of both induced 4-taxon networks (the
internal edge of the first is the arc `L → (b, c)`, that of the second the arc `R → (g, i)`), but the
gene tree does not display `ad|bc` independently of `ef|gi`. Numerically, the probability of both is
about `0.164`, and each concordance factor is about `0.334`. -/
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
  refine ⟨IndepCx.isPhylogenetic, IndepCx.nontrivial₁, IndepCx.nontrivial₂, IndepCx.isBinary,
    IndepCx.isLevelOne, IndepCx.isMetric, ?_, IndepCx.not_shared_internal, IndepCx.dependent⟩
  rw [IndepCx.taxa₁, IndepCx.taxa₂]
  decide

end Counterexample

end Snaq
