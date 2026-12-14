module

public import Banos2019.Network.SemidirectedDesc
public import Phylogenetics.Network.Level1.ToRootedNetwork

/-! # Semidirected networks of rooted networks, and the placements of the root

The main text roots a semidirected network by an outgroup ("Like phylogenetic trees, this network
can be rooted by a known outgroup") and says which taxa of Fig. 1 can be outgroups. This module
gives the tools for these statements, on the semidirected network `N⁻` of a binary rooted network
`N` (Baños 2019, Definition 5: `Phylogenetics.RootedNetwork.semidirected`) and the isomorphisms of
semidirected networks of `Banos2019` (`Banos2019.SDIso`).

* `Snaq.Linked G a b`, `Snaq.Arrow G a b`, `Snaq.NoParallel G`: an edge joins `a` and `b`; a
  hybrid edge goes from `a` to `b`; no two edges join the same two nodes.
* `Snaq.nonempty_sdIso`: a bijection of the nodes of two semidirected networks without parallel
  edges that keeps the edges, the hybrid edges with their directions, and the taxa, gives an
  isomorphism.
* `Snaq.linked_semidirected_iff`, `Snaq.arrow_semidirected_iff`, `Snaq.noParallel_semidirected`:
  when the root of `N` is the lowest stable ancestor of the taxa, the nodes of `N⁻` are those of `N`
  but the root; its edges are the arcs of `N`, the two arcs at the root merged into one edge
  between the two children of the root; its hybrid edges are the hybrid arcs.
* `Snaq.lsa_eq_root_of_adj_leaf`: if the root is the parent of a leaf (the root is on the pendant
  edge of that taxon), it is the lowest stable ancestor of the taxa.
* `Snaq.CanBeOutgroup G x`: some rooted network whose root is the parent of the leaf `x` has a
  semidirected network isomorphic to `G`.
* `Snaq.isEmpty_sdIso_of_hybrid_parent`, `Snaq.isEmpty_sdIso_of_hybrid_grandparent`: a taxon whose
  pendant edge leads, through tree edges only, to a hybrid node cannot be an outgroup. A root on its
  pendant edge would direct those tree edges toward the hybrid node, which would then have three
  parents.
* For network terms (`Phylogenetics.Net`): decidable equality of the vertices and decidable edges
  (`Snaq.netDecEqVert`, `Snaq.netDecAdj`), the rooted network of a term on all the taxa `X`
  (`Snaq.netRooted`), and the isomorphism criterion `Snaq.nonempty_sdIso_netRooted`, whose
  hypotheses are decidable for explicit terms.
-/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Phylogenetics.RootedNetwork

universe u

local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side

/-! ### Isomorphisms from the nodes -/

section Iso

variable {V E X V' E' : Type*}

/-- Some edge of `G` joins the nodes `a` and `b`. -/
def Linked (G : SemidirectedNetwork V E X) (a b : V) : Prop :=
  ∃ e, Banos2019.Joins G.graph e a b

/-- Some hybrid edge of `G` goes from `a` to `b`. -/
def Arrow (G : SemidirectedNetwork V E X) (a b : V) : Prop :=
  ∃ e, G.IsDirected e ∧ G.graph.source e = a ∧ G.graph.target e = b

/-- No two edges of `G` join the same two nodes. -/
def NoParallel (G : SemidirectedNetwork V E X) : Prop :=
  ∀ e f a b, Banos2019.Joins G.graph e a b → Banos2019.Joins G.graph f a b → e = f

instance [DecidableEq V] (G : DirectedMultigraph V E) :
    ∀ e a b, Decidable (Banos2019.Joins G e a b) :=
  fun _ _ _ => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

instance [DecidableEq V] [Fintype E] (G : SemidirectedNetwork V E X) :
    ∀ a b, Decidable (Linked G a b) :=
  fun _ _ => inferInstanceAs (Decidable (∃ _e, _))

instance [DecidableEq V] [Fintype E] (G : SemidirectedNetwork V E X) [DecidablePred G.IsDirected] :
    ∀ a b, Decidable (Arrow G a b) :=
  fun _ _ => inferInstanceAs (Decidable (∃ _e, _ ∧ _ ∧ _))

theorem joins_comm {G : DirectedMultigraph V E} {e : E} {a b : V} :
    Banos2019.Joins G e a b ↔ Banos2019.Joins G e b a := by
  unfold Banos2019.Joins
  tauto

theorem joins_self (G : DirectedMultigraph V E) (e : E) :
    Banos2019.Joins G e (G.source e) (G.target e) :=
  Or.inl ⟨rfl, rfl⟩

theorem linked_comm {G : SemidirectedNetwork V E X} {a b : V} : Linked G a b ↔ Linked G b a :=
  ⟨fun ⟨e, h⟩ => ⟨e, joins_comm.1 h⟩, fun ⟨e, h⟩ => ⟨e, joins_comm.1 h⟩⟩

/-- An edge joining `a` and `b` joins its source and its target, so `{a, b}` is the pair of its
ends. -/
theorem joins_of_joins {G : DirectedMultigraph V E} {e : E} {a b : V}
    (h : Banos2019.Joins G e a b) {c d : V} (h' : Banos2019.Joins G e c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp only [h₁, h₂, and_true, true_or, or_true]

/-- **An isomorphism from a bijection of the nodes.** Two semidirected networks without parallel
edges are isomorphic if a bijection of their nodes keeps the pairs of nodes joined by an edge, the
hybrid edges with their directions, and the taxa. -/
theorem nonempty_sdIso {G : SemidirectedNetwork V E X} {G' : SemidirectedNetwork V' E' X}
    (hG : NoParallel G) (hG' : NoParallel G') (φ : V ≃ V')
    (hL : ∀ a b, Linked G' (φ a) (φ b) ↔ Linked G a b)
    (hA : ∀ a b, Arrow G' (φ a) (φ b) ↔ Arrow G a b)
    (hleaf : ∀ x, G'.leaf x = φ (G.leaf x)) : Nonempty (Banos2019.SDIso G G') := by
  have hf : ∀ e, ∃ e', Banos2019.Joins G'.graph e' (φ (G.graph.source e)) (φ (G.graph.target e)) :=
    fun e => (hL _ _).2 ⟨e, joins_self _ _⟩
  have hg : ∀ e', ∃ e, Banos2019.Joins G.graph e (φ.symm (G'.graph.source e'))
      (φ.symm (G'.graph.target e')) := fun e' =>
    (hL _ _).1 (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact ⟨e', joins_self _ _⟩)
  choose f hf using hf
  choose g hg using hg
  have hgf : ∀ e, g (f e) = e := fun e => by
    refine hG _ _ (G.graph.source e) (G.graph.target e) ?_ (joins_self _ _)
    rcases joins_of_joins (joins_self G'.graph (f e)) (hf e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simpa only [h₁, h₂, φ.symm_apply_apply] using hg (f e)
    · exact joins_comm.1 (by simpa only [h₁, h₂, φ.symm_apply_apply] using hg (f e))
  have hfg : ∀ e', f (g e') = e' := fun e' => by
    refine hG' _ _ (G'.graph.source e') (G'.graph.target e') ?_ (joins_self _ _)
    rcases joins_of_joins (joins_self G.graph (g e')) (hg e') with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simpa only [h₁, h₂, φ.apply_symm_apply] using hf (g e')
    · exact joins_comm.1 (by simpa only [h₁, h₂, φ.apply_symm_apply] using hf (g e'))
  -- a directed edge of `G` goes to a directed edge of `G'` with the same direction
  have hdir : ∀ e, G.IsDirected e → G'.IsDirected (f e) ∧
      G'.graph.source (f e) = φ (G.graph.source e) ∧
        G'.graph.target (f e) = φ (G.graph.target e) := fun e he => by
    obtain ⟨d, hd, hs, ht⟩ := (hA _ _).2 ⟨e, he, rfl, rfl⟩
    have hdf : d = f e := hG' _ _ _ _ (by rw [← hs, ← ht]; exact joins_self _ _) (hf e)
    exact hdf ▸ ⟨hd, hs, ht⟩
  refine ⟨⟨φ, ⟨f, g, hgf, hfg⟩, fun e => ⟨fun he => ?_, fun he => (hdir e he).1⟩, hf,
    fun e he => (hdir e he).2, hleaf⟩⟩
  -- a directed image comes from a directed edge
  change G'.IsDirected (f e) at he
  rcases joins_of_joins (joins_self G'.graph (f e)) (hf e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨d, hd, hs, ht⟩ := (hA _ _).1 ⟨f e, he, h₁, h₂⟩
    have : d = e := hG _ _ _ _ (by rw [← hs, ← ht]; exact joins_self _ _) (joins_self _ _)
    exact this ▸ hd
  · obtain ⟨d, hd, hs, ht⟩ := (hA _ _).1 ⟨f e, he, h₁, h₂⟩
    have : d = e := hG _ _ _ _ (by rw [← hs, ← ht]; exact joins_self _ _)
      (joins_comm.1 (joins_self _ _))
    exact this ▸ hd

end Iso

/-! ### The semidirected network when the root is the lowest stable ancestor -/

section Rooted

variable {V E X : Type*} {M : RootedNetwork V E X}

/-- No two arcs have the same source and the same target. -/
def NoParallelArcs (M : RootedNetwork V E X) : Prop :=
  ∀ e f, M.graph.source e = M.graph.source f → M.graph.target e = M.graph.target f → e = f

/-- Two distinct arcs entering `v`: `v` has in-degree at least two. -/
theorem two_le_indegree (hM : M.IsPhylogenetic) {e f : E} (hne : e ≠ f) {v : V}
    (he : M.graph.target e = v) (hf : M.graph.target f = v) : 2 ≤ M.graph.indegree v := by
  have := hM.finite_arcs
  have h := Set.ncard_le_ncard (s := {e, f}) (t := {g | M.graph.target g = v})
    (by rintro g (rfl | rfl) <;> assumption) (Set.toFinite _)
  rwa [Set.ncard_pair hne] at h

/-- Three distinct arcs entering `v`: `v` has in-degree at least three. -/
theorem three_le_indegree (hM : M.IsPhylogenetic) {e f g : E} (hef : e ≠ f) (heg : e ≠ g)
    (hfg : f ≠ g) {v : V} (he : M.graph.target e = v) (hf : M.graph.target f = v)
    (hg : M.graph.target g = v) : 3 ≤ M.graph.indegree v := by
  have := hM.finite_arcs
  have h := Set.ncard_le_ncard (s := {e, f, g}) (t := {k | M.graph.target k = v})
    (by rintro k (rfl | rfl | rfl) <;> assumption) (Set.toFinite _)
  rwa [Set.ncard_eq_three.2 ⟨e, f, g, hef, heg, hfg, rfl⟩] at h

/-- In a binary network, no node has three parents. -/
theorem indegree_le_two (hM : M.IsPhylogenetic) (hB : M.IsBinary) (v : V) :
    M.graph.indegree v ≤ 2 := by
  by_cases hr : v = M.root
  · rw [hr, hM.root_indegree]
    omega
  by_cases h0 : M.graph.outdegree v = 0
  · obtain ⟨x, rfl⟩ := (hM.leaves v).1 h0
    rw [hM.leaf_indegree]
    omega
  · have := hB.2 v hr h0
    omega

/-- An arc from the root is one of any two distinct arcs from the root. -/
theorem eq_or_eq_of_source_root (hM : M.IsPhylogenetic) (hB : M.IsBinary) {e₁ e₂ f : E}
    (h₁ : M.graph.source e₁ = M.root) (h₂ : M.graph.source e₂ = M.root) (hne : e₁ ≠ e₂)
    (hf : M.graph.source f = M.root) : f = e₁ ∨ f = e₂ := by
  have := hM.finite_arcs
  by_contra h
  simp only [not_or] at h
  have hc := Set.ncard_le_ncard (s := {e₁, e₂, f}) (t := {g | M.graph.source g = M.root})
    (by rintro g (rfl | rfl | rfl) <;> assumption) (Set.toFinite _)
  rw [Set.ncard_eq_three.2 ⟨e₁, e₂, f, hne, fun h' => h.1 h'.symm, fun h' => h.2 h'.symm, rfl⟩]
    at hc
  have : M.graph.outdegree M.root = 2 := hB.1
  unfold DirectedMultigraph.outdegree at this
  omega

/-- The root has two distinct arcs. -/
theorem exists_root_arcs (hB : M.IsBinary) :
    ∃ e₁ e₂, e₁ ≠ e₂ ∧ M.graph.source e₁ = M.root ∧ M.graph.source e₂ = M.root := by
  have h : M.graph.outdegree M.root = 2 := hB.1
  unfold DirectedMultigraph.outdegree at h
  obtain ⟨e₁, e₂, hne, hs⟩ := Set.ncard_eq_two.1 h
  have h₁ : e₁ ∈ {e | M.graph.source e = M.root} := hs ▸ Or.inl rfl
  have h₂ : e₂ ∈ {e | M.graph.source e = M.root} := hs ▸ Or.inr rfl
  exact ⟨e₁, e₂, hne, h₁, h₂⟩

/-- A path avoiding `w` extended by an arc at its start. -/
theorem hasPathAvoiding_step {u v t w : V} (hu : u ≠ w) (hv : v ≠ w) (h : M.graph.Adj u v)
    (h' : M.HasPathAvoiding v t w) : M.HasPathAvoiding u t w :=
  ⟨hu, h'.2.1, .head ⟨h, hu, hv⟩ h'.2.2⟩

/-- The empty path avoids every other node. -/
theorem hasPathAvoiding_refl {t w : V} (h : t ≠ w) : M.HasPathAvoiding t t w :=
  ⟨h, h, .refl⟩

/-- The root is the lowest stable ancestor of the taxa if every other node is avoided by some path
from the root to a taxon. -/
theorem lsa_eq_root_of_forall [Nonempty X] (hM : M.IsPhylogenetic)
    (h : ∀ w, w ≠ M.root → ∃ z, M.HasPathAvoiding M.root (M.leaf z) w) :
    lsa hM Set.univ Set.univ_nonempty = M.root := by
  by_contra hne
  obtain ⟨z, hz⟩ := h _ hne
  exact (lsa_spec hM Set.univ Set.univ_nonempty).1 z (Set.mem_univ z) hz

/-- **A root on a pendant edge is the lowest stable ancestor of the taxa**: if the root is the
parent of the leaf `x`, the path from the root to `x` avoids every other node, and the lowest
stable ancestor is not a leaf. -/
theorem lsa_eq_root_of_adj_leaf (hM : M.IsPhylogenetic) [Nontrivial X] {x : X}
    (hx : M.graph.Adj M.root (M.leaf x)) : lsa hM Set.univ Set.univ_nonempty = M.root := by
  have hst := (lsa_spec hM Set.univ Set.univ_nonempty).1
  by_contra hne
  have hlx := hst.leaf_ne hM Set.nontrivial_univ x
  exact hst x (Set.mem_univ x) ⟨fun h => hne h.symm, hlx, .single ⟨hx, fun h => hne h.symm, hlx⟩⟩

variable (hM : M.IsPhylogenetic) (hB : M.IsBinary) (hX : Nontrivial X)
  (hl : lsa hM Set.univ Set.univ_nonempty = M.root)

include hl in
theorem sdVert_ne_root (v : SemidirectedVertex hM hX) : Banos2019.sdVert hM hX v ≠ M.root := by
  have h := (Banos2019.mem_range_sdVert hM hX _).1 ⟨v, rfl⟩
  rw [hl] at h
  exact h.2

include hl in
theorem exists_sdVert_eq {v : V} (hv : v ≠ M.root) : ∃ u, Banos2019.sdVert hM hX u = v :=
  (Banos2019.mem_range_sdVert hM hX v).2 ⟨hl ▸ hM.root_reaches v, hl ▸ hv⟩

include hl in
theorem sdRootArc_source : M.graph.source (Banos2019.sdRootArc hM hB hX) = M.root :=
  (Banos2019.sdRootArc_spec hM hB hX).1.trans hl

include hl in
theorem exists_sdArc_eq {e : E} (he : e ≠ Banos2019.sdRootArc hM hB hX) :
    ∃ g, Banos2019.sdArc hM hB hX g = e :=
  (Banos2019.mem_range_sdArc hM hB hX e).2 ⟨hl ▸ hM.root_reaches _, he⟩

theorem sdArc_ne_sdRootArc (g : SemidirectedArc hM hB hX) :
    Banos2019.sdArc hM hB hX g ≠ Banos2019.sdRootArc hM hB hX :=
  ((Banos2019.mem_range_sdArc hM hB hX _).1 ⟨g, rfl⟩).2

include hl in
open Classical in
theorem sdVert_source_eq (g : SemidirectedArc hM hB hX) :
    Banos2019.sdVert hM hX ((semidirected hM hB hX).graph.source g) =
      if M.graph.source (Banos2019.sdArc hM hB hX g) = M.root then
        M.graph.target (Banos2019.sdRootArc hM hB hX)
      else M.graph.source (Banos2019.sdArc hM hB hX g) := by
  rw [Banos2019.sdVert_source, hl]

include hl in
/-- The nodes of `N⁻` are the nodes of `N` but the root. -/
def sdVertEquivRoot : SemidirectedVertex hM hX ≃ {v : V // v ≠ M.root} :=
  Equiv.ofBijective (fun v => ⟨Banos2019.sdVert hM hX v, sdVert_ne_root hM hX hl v⟩)
    ⟨fun _ _ h => Banos2019.sdVert_injective hM hX (by simpa using h), fun v =>
      let ⟨w, hw⟩ := exists_sdVert_eq hM hX hl v.2
      ⟨w, Subtype.ext hw⟩⟩

theorem sdVertEquivRoot_apply (v : SemidirectedVertex hM hX) :
    (sdVertEquivRoot hM hX hl v).1 = Banos2019.sdVert hM hX v := rfl

include hl in
/-- **The edges of `N⁻`**, when the root of `N` is the lowest stable ancestor of the taxa and `N`
has no parallel arcs: two nodes are joined by an edge if an arc of `N` joins them or if they are the
two children of the root. -/
theorem linked_semidirected_iff (hpar : NoParallelArcs M) (a b : SemidirectedVertex hM hX) :
    Linked (semidirected hM hB hX) a b ↔
      M.graph.Adj (Banos2019.sdVert hM hX a) (Banos2019.sdVert hM hX b) ∨
        M.graph.Adj (Banos2019.sdVert hM hX b) (Banos2019.sdVert hM hX a) ∨
          (Banos2019.sdVert hM hX a ≠ Banos2019.sdVert hM hX b ∧
            M.graph.Adj M.root (Banos2019.sdVert hM hX a) ∧
              M.graph.Adj M.root (Banos2019.sdVert hM hX b)) := by
  classical
  have hrs := sdRootArc_source hM hB hX hl
  constructor
  · rintro ⟨g, hj⟩
    have hs := sdVert_source_eq hM hB hX hl g
    have ht := Banos2019.sdVert_target hM hB hX g
    have hne := sdArc_ne_sdRootArc hM hB hX g
    -- the ends of `g` in `N`
    have key : (Banos2019.sdVert hM hX ((semidirected hM hB hX).graph.source g) =
        Banos2019.sdVert hM hX a ∧ Banos2019.sdVert hM hX ((semidirected hM hB hX).graph.target g) =
          Banos2019.sdVert hM hX b) ∨
        (Banos2019.sdVert hM hX ((semidirected hM hB hX).graph.source g) =
          Banos2019.sdVert hM hX b ∧
            Banos2019.sdVert hM hX ((semidirected hM hB hX).graph.target g) =
              Banos2019.sdVert hM hX a) := by
      rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨by rw [h₁], by rw [h₂]⟩
      · exact Or.inr ⟨by rw [h₁], by rw [h₂]⟩
    rw [hs, ht] at key
    split_ifs at key with hr
    · -- the edge of the two arcs at the root
      have hc : M.graph.target (Banos2019.sdRootArc hM hB hX) ≠
          M.graph.target (Banos2019.sdArc hM hB hX g) := fun h =>
        hne (hpar _ _ (hr.trans hrs.symm) h.symm)
      have h₁ : M.graph.Adj M.root (M.graph.target (Banos2019.sdRootArc hM hB hX)) :=
        ⟨_, hrs, rfl⟩
      have h₂ : M.graph.Adj M.root (M.graph.target (Banos2019.sdArc hM hB hX g)) := ⟨_, hr, rfl⟩
      rcases key with ⟨ka, kb⟩ | ⟨kb, ka⟩
      · exact Or.inr (Or.inr ⟨ka ▸ kb ▸ hc, ka ▸ h₁, kb ▸ h₂⟩)
      · exact Or.inr (Or.inr ⟨ka ▸ kb ▸ hc.symm, ka ▸ h₂, kb ▸ h₁⟩)
    · rcases key with ⟨ka, kb⟩ | ⟨kb, ka⟩
      · exact Or.inl ⟨_, ka, kb⟩
      · exact Or.inr (Or.inl ⟨_, kb, ka⟩)
  · -- an arc between `a` and `b`, not at the root, is an edge
    have harc : ∀ a b : SemidirectedVertex hM hX,
        M.graph.Adj (Banos2019.sdVert hM hX a) (Banos2019.sdVert hM hX b) →
          Linked (semidirected hM hB hX) a b := by
      rintro a b ⟨e, hea, heb⟩
      have hra : M.graph.source e ≠ M.root := hea ▸ sdVert_ne_root hM hX hl a
      obtain ⟨g, rfl⟩ := exists_sdArc_eq hM hB hX hl (e := e) fun h => hra (h ▸ hrs)
      have hs := sdVert_source_eq hM hB hX hl g
      rw [ite_eq_right hra, hea] at hs
      have ht := (Banos2019.sdVert_target hM hB hX g).trans heb
      exact ⟨g, Or.inl ⟨Banos2019.sdVert_injective hM hX hs, Banos2019.sdVert_injective hM hX ht⟩⟩
    rintro (h | h | ⟨hne, ⟨ea, hea, hta⟩, ⟨eb, heb, htb⟩⟩)
    · exact harc a b h
    · exact linked_comm.1 (harc b a h)
    · have hab : ea ≠ eb := fun h => hne (by rw [← hta, ← htb, h])
      rcases eq_or_eq_of_source_root hM hB hea heb hab hrs with h | h
      · -- the arc to `a` is merged into the arc to `b`
        have hne' : eb ≠ Banos2019.sdRootArc hM hB hX := fun h' => hab (h.symm.trans h'.symm)
        obtain ⟨g, rfl⟩ := exists_sdArc_eq hM hB hX hl hne'
        have hs := sdVert_source_eq hM hB hX hl g
        rw [ite_eq_left heb, h, hta] at hs
        have ht := (Banos2019.sdVert_target hM hB hX g).trans htb
        exact ⟨g, Or.inl ⟨Banos2019.sdVert_injective hM hX hs, Banos2019.sdVert_injective hM hX ht⟩⟩
      · have hne' : ea ≠ Banos2019.sdRootArc hM hB hX := fun h' => hab (h'.trans h)
        obtain ⟨g, rfl⟩ := exists_sdArc_eq hM hB hX hl hne'
        have hs := sdVert_source_eq hM hB hX hl g
        rw [ite_eq_left hea, h, htb] at hs
        have ht := (Banos2019.sdVert_target hM hB hX g).trans hta
        exact ⟨g, Or.inr ⟨Banos2019.sdVert_injective hM hX hs, Banos2019.sdVert_injective hM hX ht⟩⟩

include hl in
/-- **The hybrid edges of `N⁻`**, when the root of `N` is the lowest stable ancestor of the taxa
and its two arcs are tree arcs: the hybrid arcs of `N`, with their directions. -/
theorem arrow_semidirected_iff (hT : ∀ e, M.graph.source e = M.root → M.IsTreeArc e)
    (a b : SemidirectedVertex hM hX) :
    Arrow (semidirected hM hB hX) a b ↔ ∃ e, M.IsHybridArc e ∧
      M.graph.source e = Banos2019.sdVert hM hX a ∧
        M.graph.target e = Banos2019.sdVert hM hX b := by
  classical
  have hrs := sdRootArc_source hM hB hX hl
  constructor
  · rintro ⟨g, hd, hga, hgb⟩
    have hh := (Banos2019.semidirected_isDirected_iff hM hB hX g).1 hd
    have hr : M.graph.source (Banos2019.sdArc hM hB hX g) ≠ M.root := fun h => by
      have h1 : M.graph.indegree (M.graph.target (Banos2019.sdArc hM hB hX g)) = 1 := hT _ h
      have h2 : 2 ≤ M.graph.indegree (M.graph.target (Banos2019.sdArc hM hB hX g)) := hh
      omega
    have hs := sdVert_source_eq hM hB hX hl g
    rw [ite_eq_right hr, hga] at hs
    exact ⟨_, hh, hs.symm, (Banos2019.sdVert_target hM hB hX g).symm.trans (by rw [hgb])⟩
  · rintro ⟨e, hh, hea, heb⟩
    have hra : M.graph.source e ≠ M.root := hea ▸ sdVert_ne_root hM hX hl a
    obtain ⟨g, rfl⟩ := exists_sdArc_eq hM hB hX hl (e := e) fun h => hra (h ▸ hrs)
    have hs := sdVert_source_eq hM hB hX hl g
    rw [ite_eq_right hra, hea] at hs
    have ht := (Banos2019.sdVert_target hM hB hX g).trans heb
    exact ⟨g, (Banos2019.semidirected_isDirected_iff hM hB hX g).2 hh,
      Banos2019.sdVert_injective hM hX hs, Banos2019.sdVert_injective hM hX ht⟩

include hl in
/-- **`N⁻` has no parallel edges**, when the root of `N` is the lowest stable ancestor of the taxa,
`N` has no parallel arcs and no arc joins the two children of the root (the root is not the top
node of a cycle of three nodes). -/
theorem noParallel_semidirected (hpar : NoParallelArcs M)
    (hrc : ∀ e₁ e₂, M.graph.source e₁ = M.root → M.graph.source e₂ = M.root →
      ¬ M.graph.Adj (M.graph.target e₁) (M.graph.target e₂)) :
    NoParallel (semidirected hM hB hX) := by
  classical
  have hrs := sdRootArc_source hM hB hX hl
  -- the ends in `N` of an edge of `N⁻`
  have ends : ∀ (g : SemidirectedArc hM hB hX) (a b : SemidirectedVertex hM hX),
      Banos2019.Joins (semidirected hM hB hX).graph g a b →
        Banos2019.Joins M.graph (Banos2019.sdArc hM hB hX g)
            (Banos2019.sdVert hM hX a) (Banos2019.sdVert hM hX b) ∨
          (M.graph.source (Banos2019.sdArc hM hB hX g) = M.root ∧
            ((M.graph.target (Banos2019.sdRootArc hM hB hX) = Banos2019.sdVert hM hX a ∧
              M.graph.target (Banos2019.sdArc hM hB hX g) = Banos2019.sdVert hM hX b) ∨
              (M.graph.target (Banos2019.sdRootArc hM hB hX) = Banos2019.sdVert hM hX b ∧
                M.graph.target (Banos2019.sdArc hM hB hX g) = Banos2019.sdVert hM hX a))) := by
    intro g a b hj
    have hs := sdVert_source_eq hM hB hX hl g
    have ht := Banos2019.sdVert_target hM hB hX g
    by_cases hr : M.graph.source (Banos2019.sdArc hM hB hX g) = M.root
    · rw [ite_eq_left hr] at hs
      right
      refine ⟨hr, ?_⟩
      rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨hs.symm.trans (by rw [h₁]), ht.symm.trans (by rw [h₂])⟩
      · exact Or.inr ⟨hs.symm.trans (by rw [h₁]), ht.symm.trans (by rw [h₂])⟩
    · rw [ite_eq_right hr] at hs
      left
      rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨hs.symm.trans (by rw [h₁]), ht.symm.trans (by rw [h₂])⟩
      · exact Or.inr ⟨hs.symm.trans (by rw [h₁]), ht.symm.trans (by rw [h₂])⟩
  intro g g' a b hg hg'
  refine Subtype.ext (Subtype.ext ?_)
  change Banos2019.sdArc hM hB hX g = Banos2019.sdArc hM hB hX g'
  have hne := sdArc_ne_sdRootArc hM hB hX g
  have hne' := sdArc_ne_sdRootArc hM hB hX g'
  have hadj : ∀ e : E, M.graph.Adj (M.graph.source e) (M.graph.target e) := fun e => ⟨e, rfl, rfl⟩
  rcases ends g a b hg with h | ⟨hr, h⟩ <;> rcases ends g' a b hg' with h' | ⟨hr', h'⟩
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
    · exact hpar _ _ (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)
    · exact absurd (Relation.TransGen.tail (.single (h₁ ▸ h₂ ▸ hadj _))
        (h₂' ▸ h₁' ▸ hadj (Banos2019.sdArc hM hB hX g'))) (hM.acyclic _)
    · exact absurd (Relation.TransGen.tail (.single (h₁ ▸ h₂ ▸ hadj _))
        (h₂' ▸ h₁' ▸ hadj (Banos2019.sdArc hM hB hX g'))) (hM.acyclic _)
    · exact hpar _ _ (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)
  · -- `g'` is the edge at the root, `g` an arc between the children of the root
    exfalso
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
    · exact hrc _ _ hrs hr' (h₁' ▸ h₂' ▸ h₁ ▸ h₂ ▸ hadj _)
    · exact hrc _ _ hr' hrs (h₁' ▸ h₂' ▸ h₁ ▸ h₂ ▸ hadj _)
    · exact hrc _ _ hr' hrs (h₁' ▸ h₂' ▸ h₁ ▸ h₂ ▸ hadj _)
    · exact hrc _ _ hrs hr' (h₁' ▸ h₂' ▸ h₁ ▸ h₂ ▸ hadj _)
  · exfalso
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
    · exact hrc _ _ hrs hr (h₁ ▸ h₂ ▸ h₁' ▸ h₂' ▸ hadj _)
    · exact hrc _ _ hr hrs (h₁ ▸ h₂ ▸ h₁' ▸ h₂' ▸ hadj _)
    · exact hrc _ _ hr hrs (h₁ ▸ h₂ ▸ h₁' ▸ h₂' ▸ hadj _)
    · exact hrc _ _ hrs hr (h₁ ▸ h₂ ▸ h₁' ▸ h₂' ▸ hadj _)
  · -- both are the edge at the root
    have hab : Banos2019.sdArc hM hB hX g ≠ Banos2019.sdRootArc hM hB hX := hne
    rcases eq_or_eq_of_source_root hM hB hr hrs hab hr' with h'' | h''
    · exact h''.symm
    · exact absurd h'' hne'

end Rooted

/-! ### Outgroups -/

section Outgroup

variable {V' E' X : Type*}

/-- **`x` can be an outgroup of the semidirected network `G`**: some binary rooted phylogenetic
network whose root is the parent of the leaf `x` (the root on the pendant edge of `x`) has a
semidirected network isomorphic to `G`. -/
def CanBeOutgroup [Nontrivial X] (G : SemidirectedNetwork V' E' X) (x : X) : Prop :=
  ∃ (V E : Type) (M : RootedNetwork V E X) (hM : M.IsPhylogenetic) (hB : M.IsBinary),
    M.graph.Adj M.root (M.leaf x) ∧ Nonempty (Banos2019.SDIso (semidirected hM hB inferInstance) G)

variable {V E : Type*} {M : RootedNetwork V E X} (hM : M.IsPhylogenetic) (hB : M.IsBinary)
  [hX : Nontrivial X]

/-- The arcs at a root on the pendant edge of `x`: the arc to the leaf `x` and an arc to another
node `c`; in `N⁻` they form the one edge at the leaf `x`, which joins it to `c`. -/
theorem exists_edge_at_root {x : X} (hx : M.graph.Adj M.root (M.leaf x)) :
    ∃ (ex ec : E) (m : SemidirectedArc hM hB hX) (cD : SemidirectedVertex hM hX),
      M.graph.source ex = M.root ∧ M.graph.target ex = M.leaf x ∧ M.graph.source ec = M.root ∧
      ex ≠ ec ∧ M.graph.target ec ≠ M.leaf x ∧ Banos2019.sdVert hM hX cD = M.graph.target ec ∧
      (Banos2019.sdArc hM hB hX m = ex ∨ Banos2019.sdArc hM hB hX m = ec) ∧
      Banos2019.Joins (semidirected hM hB hX).graph m ((semidirected hM hB hX).leaf x) cD := by
  classical
  have hl := lsa_eq_root_of_adj_leaf hM hx
  have hrs := sdRootArc_source hM hB hX hl
  obtain ⟨ex, hexs, hext⟩ := hx
  obtain ⟨e₁, e₂, h12, h₁, h₂⟩ := exists_root_arcs hB
  obtain ⟨ec, hecs, hne⟩ : ∃ ec, M.graph.source ec = M.root ∧ ex ≠ ec := by
    by_cases h : ex = e₁
    · exact ⟨e₂, h₂, h ▸ h12⟩
    · exact ⟨e₁, h₁, h⟩
  have hect : M.graph.target ec ≠ M.leaf x := fun h => by
    have := two_le_indegree hM hne hext h
    rw [hM.leaf_indegree] at this
    omega
  obtain ⟨cD, hcD⟩ := exists_sdVert_eq hM hX hl (hM.target_ne_root ec)
  have hxD : Banos2019.sdVert hM hX ((semidirected hM hB hX).leaf x) = M.leaf x :=
    Banos2019.sdVert_leaf hM hB hX x
  rcases eq_or_eq_of_source_root hM hB hexs hecs hne hrs with h | h
  · -- the arc to `x` is merged into the arc to `c`
    have hne' : ec ≠ Banos2019.sdRootArc hM hB hX := fun h' => hne (h.symm.trans h'.symm)
    obtain ⟨m, hm⟩ := exists_sdArc_eq hM hB hX hl hne'
    have hs := sdVert_source_eq hM hB hX hl m
    rw [hm, ite_eq_left hecs, h, hext, ← hxD] at hs
    have ht := (Banos2019.sdVert_target hM hB hX m).trans (by rw [hm, ← hcD])
    refine ⟨ex, ec, m, cD, hexs, hext, hecs, hne, hect, hcD, Or.inr hm, Or.inl
      ⟨Banos2019.sdVert_injective hM hX hs, Banos2019.sdVert_injective hM hX ht⟩⟩
  · have hne' : ex ≠ Banos2019.sdRootArc hM hB hX := fun h' => hne (h'.trans h)
    obtain ⟨m, hm⟩ := exists_sdArc_eq hM hB hX hl hne'
    have hs := sdVert_source_eq hM hB hX hl m
    rw [hm, ite_eq_left hexs, h, ← hcD] at hs
    have ht := (Banos2019.sdVert_target hM hB hX m).trans (by rw [hm, hext, ← hxD])
    refine ⟨ex, ec, m, cD, hexs, hext, hecs, hne, hect, hcD, Or.inl hm, Or.inr
      ⟨Banos2019.sdVert_injective hM hX hs, Banos2019.sdVert_injective hM hX ht⟩⟩

/-- **A hybrid parent of a leaf excludes it as an outgroup.** If, in `G`, the one edge at the leaf
`x` is a tree edge to a node `h` with two hybrid edges entering it, then no rooted network whose
root is the parent of `x` has a semidirected network isomorphic to `G`: in such a network the root
would be a parent of `h` besides the two parents of its hybrid edges. -/
theorem isEmpty_sdIso_of_hybrid_parent {x : X} (hx : M.graph.Adj M.root (M.leaf x))
    (G' : SemidirectedNetwork V' E' X) {h u₁ u₂ : V'}
    (hxh : ∀ e w, Banos2019.Joins G'.graph e (G'.leaf x) w → w = h ∧ ¬ G'.IsDirected e)
    (h₁ : Arrow G' u₁ h) (h₂ : Arrow G' u₂ h) (hu : u₁ ≠ u₂) :
    IsEmpty (Banos2019.SDIso (semidirected hM hB hX) G') := by
  classical
  refine ⟨fun ι => ?_⟩
  have hl := lsa_eq_root_of_adj_leaf hM hx
  obtain ⟨ex, ec, m, cD, hexs, hext, hecs, hne, hect, hcD, hm, hj⟩ := exists_edge_at_root hM hB hx
  -- the image of the edge at `x` joins `x` to `h`, and is a tree edge
  have hjm := ι.joins m
  have hm' : Banos2019.Joins G'.graph (ι.edge m) (G'.leaf x) (ι.vert cD) := by
    rw [ι.leaf]
    rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [h₁, h₂] at hjm
    · rw [h₁, h₂] at hjm
      exact joins_comm.1 hjm
  obtain ⟨hch, hmu⟩ := hxh _ _ hm'
  have hmd : ¬ (semidirected hM hB hX).IsDirected m := fun h => hmu ((ι.isDirected_iff m).2 h)
  -- the two hybrid edges into `h`, in `N⁻`
  obtain ⟨d₁', hd₁, hs₁, ht₁⟩ := h₁
  obtain ⟨d₂', hd₂, hs₂, ht₂⟩ := h₂
  have hd12 : d₁' ≠ d₂' := fun h => hu (hs₁.symm.trans (h ▸ hs₂))
  have arc : ∀ d', G'.IsDirected d' → G'.graph.target d' = h →
      M.graph.target (Banos2019.sdArc hM hB hX (ι.symm.edge d')) = M.graph.target ec ∧
        M.graph.source (Banos2019.sdArc hM hB hX (ι.symm.edge d')) ≠ M.root := by
    intro d' hd ht
    have hdD : (semidirected hM hB hX).IsDirected (ι.symm.edge d') :=
      (ι.symm.isDirected_iff d').2 hd
    have htD : (semidirected hM hB hX).graph.target (ι.symm.edge d') = cD := by
      rw [(ι.symm.directed d' hd).2, ht, ← hch]
      exact ι.vert.symm_apply_apply cD
    have htc : M.graph.target (Banos2019.sdArc hM hB hX (ι.symm.edge d')) =
        M.graph.target ec := by
      rw [← Banos2019.sdVert_target, htD, hcD]
    refine ⟨htc, fun hr => ?_⟩
    -- an arc from the root into `c` is the arc of the edge at `x`, a tree edge
    rcases eq_or_eq_of_source_root hM hB hexs hecs hne hr with he | he
    · exact hect (by rw [← htc, he, hext])
    · have hrt := sdRootArc_source hM hB hX hl
      rcases hm with hm | hm
      · rcases eq_or_eq_of_source_root hM hB hexs hecs hne hrt with h' | h'
        · exact sdArc_ne_sdRootArc hM hB hX m (hm.trans h'.symm)
        · exact sdArc_ne_sdRootArc hM hB hX _ (he.trans h'.symm)
      · have : ι.symm.edge d' = m := Banos2019.sdArc_injective hM hB hX (he.trans hm.symm)
        exact hmd (this ▸ hdD)
  obtain ⟨ht₁', hr₁⟩ := arc d₁' hd₁ ht₁
  obtain ⟨ht₂', hr₂⟩ := arc d₂' hd₂ ht₂
  have hne₁₂ : Banos2019.sdArc hM hB hX (ι.symm.edge d₁') ≠
      Banos2019.sdArc hM hB hX (ι.symm.edge d₂') := fun h =>
    hd12 (ι.symm.edge.injective (Banos2019.sdArc_injective hM hB hX h))
  have h3 := three_le_indegree hM hne₁₂ (fun h => hr₁ (h ▸ hecs)) (fun h => hr₂ (h ▸ hecs)) ht₁'
    ht₂' rfl
  have := indegree_le_two hM hB (M.graph.target ec)
  omega

/-- **A hybrid grandparent of a leaf excludes it as an outgroup.** If, in `G`, the one edge at the
leaf `x` joins it to a node `a`, and a tree edge joins `a` to a node `h` with two hybrid edges
entering it, then no rooted network whose root is the parent of `x` has a semidirected network
isomorphic to `G`: in such a network the root is the parent of `a`, the tree edge goes from `a` to
`h` (else `a` would have two parents and the edge would be hybrid), and `h` would have three
parents. -/
theorem isEmpty_sdIso_of_hybrid_grandparent {x : X} (hx : M.graph.Adj M.root (M.leaf x))
    (G' : SemidirectedNetwork V' E' X) {a h u₁ u₂ : V'}
    (hxa : ∀ e w, Banos2019.Joins G'.graph e (G'.leaf x) w → w = a)
    (hah : Linked G' a h) (hund : ∀ e, Banos2019.Joins G'.graph e a h → ¬ G'.IsDirected e)
    (hhx : h ≠ G'.leaf x) (hha : h ≠ a)
    (h₁ : Arrow G' u₁ h) (h₂ : Arrow G' u₂ h) (hu : u₁ ≠ u₂) :
    IsEmpty (Banos2019.SDIso (semidirected hM hB hX) G') := by
  classical
  refine ⟨fun ι => ?_⟩
  have hl := lsa_eq_root_of_adj_leaf hM hx
  have hrt := sdRootArc_source hM hB hX hl
  obtain ⟨ex, ec, m, cD, hexs, hext, hecs, hne, hect, hcD, -, hj⟩ := exists_edge_at_root hM hB hx
  -- the image of the edge at `x` joins `x` to `a`
  have hjm := ι.joins m
  have hm' : Banos2019.Joins G'.graph (ι.edge m) (G'.leaf x) (ι.vert cD) := by
    rw [ι.leaf]
    rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [h₁, h₂] at hjm
    · rw [h₁, h₂] at hjm
      exact joins_comm.1 hjm
  have hca : ι.vert cD = a := hxa _ _ hm'
  have hcD' : ι.symm.vert a = cD := by rw [← hca]; exact ι.vert.symm_apply_apply cD
  -- the node `h` in `N`
  set hD := ι.symm.vert h with hhD
  have hDx : Banos2019.sdVert hM hX hD ≠ M.leaf x := fun h' => by
    have : hD = (semidirected hM hB hX).leaf x :=
      Banos2019.sdVert_injective hM hX (h'.trans (Banos2019.sdVert_leaf hM hB hX x).symm)
    apply hhx
    rw [ι.leaf, ← this, hhD]
    exact (ι.vert.apply_symm_apply h).symm
  have hDc : Banos2019.sdVert hM hX hD ≠ M.graph.target ec := fun h' => by
    have : hD = cD := Banos2019.sdVert_injective hM hX (h'.trans hcD.symm)
    apply hha
    rw [← hca, ← this, hhD]
    exact (ι.vert.apply_symm_apply h).symm
  -- the tree edge between `a` and `h`, in `N`
  obtain ⟨f', hf'⟩ := hah
  have hfj : Banos2019.Joins (semidirected hM hB hX).graph (ι.symm.edge f') cD hD := by
    have h' := ι.symm.joins f'
    rcases hf' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [h₁, h₂, hcD'] at h'
    · rw [h₁, h₂, hcD'] at h'
      exact joins_comm.1 h'
  have hfu : ¬ M.IsHybridArc (Banos2019.sdArc hM hB hX (ι.symm.edge f')) := fun hh =>
    hund f' hf' ((ι.symm.isDirected_iff f').1
      ((Banos2019.semidirected_isDirected_iff hM hB hX _).2 hh))
  have hs := sdVert_source_eq hM hB hX hl (ι.symm.edge f')
  have ht := Banos2019.sdVert_target hM hB hX (ι.symm.edge f')
  have hroot : M.graph.source (Banos2019.sdArc hM hB hX (ι.symm.edge f')) ≠ M.root := fun hr => by
    -- an edge at the root joins `x` and `c`, but `h` is neither
    rw [ite_eq_left hr] at hs
    have hT : M.graph.target (Banos2019.sdRootArc hM hB hX) = M.leaf x ∨
        M.graph.target (Banos2019.sdRootArc hM hB hX) = M.graph.target ec := by
      rcases eq_or_eq_of_source_root hM hB hexs hecs hne hrt with h' | h'
      · exact Or.inl (h' ▸ hext)
      · exact Or.inr (h' ▸ rfl)
    have hF : M.graph.target (Banos2019.sdArc hM hB hX (ι.symm.edge f')) = M.leaf x ∨
        M.graph.target (Banos2019.sdArc hM hB hX (ι.symm.edge f')) = M.graph.target ec := by
      rcases eq_or_eq_of_source_root hM hB hexs hecs hne hr with h' | h'
      · exact Or.inl (h' ▸ hext)
      · exact Or.inr (h' ▸ rfl)
    rcases hfj with hfj | hfj
    · rw [← ht, hfj.2] at hF
      rcases hF with h' | h'
      exacts [hDx h', hDc h']
    · rw [← hs, hfj.1] at hT
      rcases hT with h' | h'
      exacts [hDx h', hDc h']
  rw [ite_eq_right hroot] at hs
  rcases hfj with hfj | hfj
  · -- the tree edge goes from `c` to `h`, and enters `h`
    have htf : M.graph.target (Banos2019.sdArc hM hB hX (ι.symm.edge f')) =
        Banos2019.sdVert hM hX hD := by rw [← ht, hfj.2]
    obtain ⟨d₁', hd₁, hs₁, ht₁⟩ := h₁
    obtain ⟨d₂', hd₂, hs₂, ht₂⟩ := h₂
    have hd12 : d₁' ≠ d₂' := fun h => hu (hs₁.symm.trans (h ▸ hs₂))
    have arc : ∀ d', G'.IsDirected d' → G'.graph.target d' = h →
        M.graph.target (Banos2019.sdArc hM hB hX (ι.symm.edge d')) =
          Banos2019.sdVert hM hX hD := by
      intro d' hd ht'
      rw [← Banos2019.sdVert_target, (ι.symm.directed d' hd).2, ht']
    have hne₁₂ : Banos2019.sdArc hM hB hX (ι.symm.edge d₁') ≠
        Banos2019.sdArc hM hB hX (ι.symm.edge d₂') := fun h =>
      hd12 (ι.symm.edge.injective (Banos2019.sdArc_injective hM hB hX h))
    have h2 := two_le_indegree hM hne₁₂ (arc d₁' hd₁ ht₁) (arc d₂' hd₂ ht₂)
    exact hfu (by unfold RootedNetwork.IsHybridArc; rw [htf]; exact h2)
  · -- the tree edge would go from `h` to `c`, making `c` hybrid
    have htf : M.graph.target (Banos2019.sdArc hM hB hX (ι.symm.edge f')) =
        M.graph.target ec := by rw [← ht, hfj.2, hcD]
    have hne' : Banos2019.sdArc hM hB hX (ι.symm.edge f') ≠ ec := fun h' => hroot (h' ▸ hecs)
    exact hfu (by unfold RootedNetwork.IsHybridArc; rw [htf]; exact two_le_indegree hM hne' htf rfl)

end Outgroup

/-! ### Network terms -/

section NetTerm

variable {X : Type u}

mutual
/-- Decidable equality of the vertices of the graph of a network term. -/
@[instance_reducible]
def netDecEqVert : (N : PNet X) → DecidableEq N.Vert
  | .cycle _ S₁ S₂ _ N =>
    letI := sideDecEqVert S₁
    letI := sideDecEqVert S₂
    letI := netDecEqVert N
    inferInstanceAs (DecidableEq (CycleVert S₁.Vert S₂.Vert N.Vert))
  | .tree _ N₁ _ N₂ =>
    letI := netDecEqVert N₁
    letI := netDecEqVert N₂
    inferInstanceAs (DecidableEq (TreeVert N₁.Vert N₂.Vert))
  | .leaf _ => inferInstanceAs (DecidableEq Unit)

/-- Decidable equality of the vertices of the graph of a side. -/
@[instance_reducible]
def sideDecEqVert : (S : PSide X) → DecidableEq S.Vert
  | .node _ _ N S =>
    letI := netDecEqVert N
    letI := sideDecEqVert S
    inferInstanceAs (DecidableEq (NodeVert N.Vert S.Vert))
  | .hyb _ => inferInstanceAs (DecidableEq Empty)
end

instance (N : PNet X) : DecidableEq N.Vert := netDecEqVert N

instance (S : PSide X) : DecidableEq S.Vert := sideDecEqVert S

mutual
/-- The edges of the graph of a network term are decidable. -/
@[instance_reducible]
def netDecAdj : (N : PNet X) → DecidableRel N.toGraph.Adj
  | .leaf _ => fun _ _ => isFalse id
  | .tree _ N₁ _ N₂ => fun u v =>
    match u, v with
    | .root, .left a => inferInstanceAs (Decidable (a = N₁.root))
    | .root, .right b => inferInstanceAs (Decidable (b = N₂.root))
    | .left a, .left a' => netDecAdj N₁ a a'
    | .right b, .right b' => netDecAdj N₂ b b'
    | .root, .root | .left _, .root | .left _, .right _ | .right _, .root | .right _, .left _ =>
      isFalse id
  | .cycle _ S₁ S₂ _ N => fun u v =>
    match u, v with
    | .top, .side₁ a => inferInstanceAs (Decidable (S₁.toGraph.first = some a))
    | .top, .side₂ b => inferInstanceAs (Decidable (S₂.toGraph.first = some b))
    | .top, .hyb =>
      inferInstanceAs (Decidable (S₁.toGraph.first = none ∨ S₂.toGraph.first = none))
    | .side₁ a, .side₁ a' => sideDecAdj S₁ a a'
    | .side₁ a, .hyb => inferInstanceAs (Decidable (S₁.toGraph.last = some a))
    | .side₂ b, .side₂ b' => sideDecAdj S₂ b b'
    | .side₂ b, .hyb => inferInstanceAs (Decidable (S₂.toGraph.last = some b))
    | .hyb, .below c => inferInstanceAs (Decidable (c = N.root))
    | .below c, .below c' => netDecAdj N c c'
    | .top, .top | .top, .below _ | .side₁ _, .top | .side₁ _, .side₂ _ | .side₁ _, .below _
    | .side₂ _, .top | .side₂ _, .side₁ _ | .side₂ _, .below _ | .hyb, .top | .hyb, .side₁ _
    | .hyb, .side₂ _ | .hyb, .hyb | .below _, .top | .below _, .side₁ _ | .below _, .side₂ _
    | .below _, .hyb => isFalse id

/-- The edges of the graph of a side are decidable. -/
@[instance_reducible]
def sideDecAdj : (S : PSide X) → DecidableRel S.toGraph.graph.Adj
  | .hyb _ => fun u _ => nomatch u
  | .node _ _ N S => fun u v =>
    match u, v with
    | .node, .pendant a => inferInstanceAs (Decidable (a = N.root))
    | .node, .rest c => inferInstanceAs (Decidable (S.toGraph.first = some c))
    | .pendant a, .pendant a' => netDecAdj N a a'
    | .rest c, .rest c' => sideDecAdj S c c'
    | .node, .node | .pendant _, .node | .pendant _, .rest _ | .rest _, .node
    | .rest _, .pendant _ => isFalse id
end

instance (N : PNet X) : DecidableRel N.toGraph.Adj := netDecAdj N

instance (S : PSide X) : DecidableRel S.toGraph.graph.Adj := sideDecAdj S

/-- The vertex `v` has two parents. -/
def TwoParents (N : PNet X) (v : N.Vert) : Prop :=
  ∃ u u', u ≠ u' ∧ N.toGraph.Adj u v ∧ N.toGraph.Adj u' v

instance (N : PNet X) : DecidablePred (TwoParents N) :=
  fun _ => inferInstanceAs (Decidable (∃ _u _u', _ ∧ _ ∧ _))

/-- The vertices `a` and `b` are joined by an edge of the semidirected network of `N`: an edge of
`N` joins them, or they are the two children of the root. -/
def NetLinked (N : PNet X) (a b : N.Vert) : Prop :=
  N.toGraph.Adj a b ∨ N.toGraph.Adj b a ∨
    (a ≠ b ∧ N.toGraph.Adj N.root a ∧ N.toGraph.Adj N.root b)

instance (N : PNet X) : DecidableRel (NetLinked N) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ (_ ∧ _ ∧ _)))

/-- A hybrid edge of `N` goes from `a` to `b`. -/
def NetArrow (N : PNet X) (a b : N.Vert) : Prop := N.toGraph.Adj a b ∧ TwoParents N b

instance (N : PNet X) : DecidableRel (NetArrow N) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem two_le_indeg_iff (N : PNet X) (v : N.Vert) :
    2 ≤ N.toGraph.indeg v ↔ TwoParents N v := by
  unfold MetricDigraph.indeg TwoParents
  rw [show (2 ≤ {u | N.toGraph.Adj u v}.ncard) ↔ 1 < {u | N.toGraph.Adj u v}.ncard from
    Nat.succ_le_iff, Set.one_lt_ncard_iff (Set.toFinite _)]
  constructor
  · rintro ⟨u, u', hu, hu', hne⟩
    exact ⟨u, u', hne, hu, hu'⟩
  · rintro ⟨u, u', hne, hu, hu'⟩
    exact ⟨u, u', hu, hu', hne⟩

/-- No edge enters the root of a network term. -/
theorem net_not_adj_root : (N : PNet X) → ∀ u, ¬ N.toGraph.Adj u N.root
  | .leaf _, _ => id
  | .tree .., u => by cases u <;> exact id
  | .cycle .., u => by cases u <;> exact id

/-- The taxa `X`, as the taxa of a term with a leaf for each of them. -/
def netTaxonEquiv (N : PNet X) (hX : ∀ x, x ∈ N.leaves) : X ≃ N.toGraph.Taxon where
  toFun x := ⟨x, Net.taxon_iff.2 (hX x)⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The rooted network of a term** with a leaf for each taxon of `X`, on the taxa `X`
(`Phylogenetics.Net.toRootedNetwork`, its taxa renamed). -/
def netRooted (N : PNet X) (hN : N.WellFormed) (h2 : 2 ≤ N.leaves.length)
    (hX : ∀ x, x ∈ N.leaves) : RootedNetwork N.Vert N.toGraph.Arc X :=
  (N.toRootedNetwork hN h2).renameTaxa (netTaxonEquiv N hX)

variable {N : PNet X} (hN : N.WellFormed) (h2 : 2 ≤ N.leaves.length) (hX : ∀ x, x ∈ N.leaves)

theorem netRooted_isPhylogenetic : (netRooted N hN h2 hX).IsPhylogenetic :=
  renameTaxa_isPhylogenetic (Net.toRootedNetwork_isPhylogenetic hN h2) _

theorem netRooted_isBinary : (netRooted N hN h2 hX).IsBinary :=
  Net.toRootedNetwork_isBinary hN h2

theorem netRooted_root : (netRooted N hN h2 hX).root = N.root :=
  (MetricDigraph.eq_toRootedNetwork_root (Net.isNetwork_toGraph hN h2)
    (MetricDigraph.indeg_eq_zero_iff.2 (net_not_adj_root N))).symm

theorem netRooted_adj {u v : N.Vert} :
    (netRooted N hN h2 hX).graph.Adj u v ↔ N.toGraph.Adj u v :=
  MetricDigraph.toMultigraph_adj _

theorem netRooted_source (e : N.toGraph.Arc) : (netRooted N hN h2 hX).graph.source e = e.1.1 :=
  rfl

theorem netRooted_target (e : N.toGraph.Arc) : (netRooted N hN h2 hX).graph.target e = e.1.2 :=
  rfl

theorem netRooted_indegree (v : N.Vert) :
    (netRooted N hN h2 hX).graph.indegree v = N.toGraph.indeg v :=
  MetricDigraph.toMultigraph_indegree _ v

/-- The leaf of the taxon `x` is the vertex labelled `x`. -/
theorem netRooted_leaf {v : N.Vert} {x : X} (hv : N.toGraph.label v = some x) :
    (netRooted N hN h2 hX).leaf x = v :=
  (Net.isNetwork_toGraph hN h2).labelled.label_injective _ _ x
    (MetricDigraph.label_toRootedNetwork_leaf (Net.isNetwork_toGraph hN h2) _) hv

theorem netRooted_noParallelArcs : NoParallelArcs (netRooted N hN h2 hX) :=
  fun _ _ hs ht => Subtype.ext (Prod.ext hs ht)

theorem netRooted_isHybridArc_iff (e : N.toGraph.Arc) :
    (netRooted N hN h2 hX).IsHybridArc e ↔ TwoParents N e.1.2 := by
  unfold RootedNetwork.IsHybridArc
  rw [netRooted_target, netRooted_indegree, two_le_indeg_iff]

/-- A root that is the parent of a leaf is the lowest stable ancestor of the taxa
(`Snaq.lsa_eq_root_of_adj_leaf`, for the rooted network of a term). -/
theorem lsa_netRooted_of_adj_leaf [Nontrivial X] {v : N.Vert} {x : X}
    (hv : N.toGraph.label v = some x) (hadj : N.toGraph.Adj N.root v) :
    lsa (netRooted_isPhylogenetic hN h2 hX) Set.univ Set.univ_nonempty =
      (netRooted N hN h2 hX).root :=
  lsa_eq_root_of_adj_leaf _ (x := x)
    (by rw [netRooted_root, netRooted_leaf hN h2 hX hv, netRooted_adj]; exact hadj)

/-- **The isomorphism criterion for network terms.** The semidirected network of the rooted network
of `N` is isomorphic to `G` if the root of `N` is the lowest stable ancestor of the taxa, its two
children are tree nodes not joined by an edge, and a bijection `nm` from the other vertices of `N`
to the nodes of `G` keeps the edges of the semidirected network of `N` (`Snaq.NetLinked`), its
hybrid edges with their directions (`Snaq.NetArrow`), and the labels of the leaves. For an explicit
term and an explicit `G`, all but the first hypothesis are decidable. -/
theorem nonempty_sdIso_netRooted [Nontrivial X] {V' E' : Type*}
    (hl : lsa (netRooted_isPhylogenetic hN h2 hX) Set.univ Set.univ_nonempty =
      (netRooted N hN h2 hX).root)
    (G' : SemidirectedNetwork V' E' X) (hG' : NoParallel G')
    (nm : {v : N.Vert // v ≠ N.root} ≃ V')
    (hT : ∀ v, N.toGraph.Adj N.root v → ¬ TwoParents N v)
    (hrc : ∀ a b, N.toGraph.Adj N.root a → N.toGraph.Adj N.root b → ¬ N.toGraph.Adj a b)
    (hL : ∀ a b : {v : N.Vert // v ≠ N.root}, Linked G' (nm a) (nm b) ↔ NetLinked N a.1 b.1)
    (hA : ∀ a b : {v : N.Vert // v ≠ N.root}, Arrow G' (nm a) (nm b) ↔ NetArrow N a.1 b.1)
    (hleaf : ∀ (v : {v : N.Vert // v ≠ N.root}) (x : X), N.toGraph.label v.1 = some x →
      G'.leaf x = nm v) :
    Nonempty (Banos2019.SDIso (semidirected (netRooted_isPhylogenetic hN h2 hX)
      (netRooted_isBinary hN h2 hX) inferInstance) G') := by
  have hM := netRooted_isPhylogenetic hN h2 hX
  have hB := netRooted_isBinary hN h2 hX
  have hroot := netRooted_root hN h2 hX
  have hX' : Nontrivial X := inferInstance
  let φ : SemidirectedVertex hM hX' ≃ V' :=
    (sdVertEquivRoot hM hX' hl).trans
      ((Equiv.subtypeEquivRight fun v => by rw [hroot]).trans nm)
  have hφ : ∀ a, φ a = nm ⟨Banos2019.sdVert hM hX' a, hroot ▸ sdVert_ne_root hM hX' hl a⟩ :=
    fun _ => rfl
  refine nonempty_sdIso (noParallel_semidirected hM hB hX' hl (netRooted_noParallelArcs hN h2 hX)
    ?_) hG' φ (fun a b => ?_) (fun a b => ?_) (fun x => ?_)
  · -- the children of the root are not joined
    intro e₁ e₂ h₁ h₂ h
    rw [netRooted_adj] at h
    rw [netRooted_source, hroot] at h₁ h₂
    exact hrc _ _ (h₁ ▸ e₁.2) (h₂ ▸ e₂.2) h
  · rw [hφ, hφ, hL, linked_semidirected_iff hM hB hX' hl (netRooted_noParallelArcs hN h2 hX)]
    simp only [NetLinked, netRooted_adj, hroot]
  · rw [hφ, hφ, hA, arrow_semidirected_iff hM hB hX' hl ?_]
    · simp only [NetArrow]
      constructor
      · rintro ⟨hab, hb⟩
        exact ⟨⟨(_, _), hab⟩, (netRooted_isHybridArc_iff hN h2 hX _).2 hb, rfl, rfl⟩
      · rintro ⟨⟨⟨s, t⟩, hst⟩, he, hea, heb⟩
        rw [netRooted_isHybridArc_iff] at he
        rw [netRooted_source] at hea
        rw [netRooted_target] at heb
        simp only at hea heb he
        subst hea heb
        exact ⟨hst, he⟩
    · -- the arcs at the root are tree arcs
      intro e he
      rw [netRooted_source, hroot] at he
      have h1 : 1 ≤ (netRooted N hN h2 hX).graph.indegree
          ((netRooted N hN h2 hX).graph.target e) :=
        hM.nonroot_indegree _ (hM.target_ne_root e)
      have h2' : ¬ 2 ≤ (netRooted N hN h2 hX).graph.indegree
          ((netRooted N hN h2 hX).graph.target e) := by
        rw [netRooted_indegree, two_le_indeg_iff]
        exact hT _ (he ▸ e.2)
      unfold RootedNetwork.IsTreeArc
      omega
  · have hv : Banos2019.sdVert hM hX' ((semidirected hM hB hX').leaf x) =
        (netRooted N hN h2 hX).leaf x :=
      Banos2019.sdVert_leaf hM hB hX' x
    have hl' : N.toGraph.label ((netRooted N hN h2 hX).leaf x) = some x :=
      MetricDigraph.label_toRootedNetwork_leaf (Net.isNetwork_toGraph hN h2) _
    rw [hφ]
    refine hleaf _ x ?_
    simp only
    rw [hv]
    exact hl'

end NetTerm

end Snaq
