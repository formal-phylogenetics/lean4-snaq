module

public import Snaq.Discussion.Independence.Defs
public import Phylogenetics.Network.Semidirected
public import Phylogenetics.Network.Cuts

/-! # Quartets from two 4-taxon sets: an arc above one of the sets

On a binary network, let the 4-taxon sets `Y₁` and `Y₂` overlap in at most one taxon, with
subnetworks that share no internal edge of the network (`ShareNoInternalArc`). Then for one of the
two sets, say `Y₁`, its least stable ancestor is not the root and no taxon of `Y₂` outside `Y₁` is
below it. The arc entering the least stable ancestor then dominates every taxon of `Y₁`, and no taxon
of `Y₂ \ Y₁` is below it (`exists_separating_arc`).

The argument: if a taxon `y` of `Y₂ \ Y₁` is below the least stable ancestor `l₁` of `Y₁`, the first
arc of a path from `l₁` to `y` is ancestral to `Y₁` (both arcs leaving `l₁` are, `N` being binary)
and to `y`. If `l₁` were below `l₂`, this arc would lie on both subnetworks without entering a taxon;
otherwise a path from the root to `y` through `l₁` meets `l₂` after `l₁`. So `l₁` is strictly above
`l₂`. The same holds with the two sets exchanged, and the network has no directed cycle. -/

@[expose] public noncomputable section

namespace Snaq

namespace Indep

open Phylogenetics Finset RootedNetwork

variable {V E X : Type*} {N : RootedNetwork V E X}

/-- The arcs leaving the least stable ancestor of a set of taxa of a binary network are ancestral to
the set. -/
theorem lsa_arc_ancestral (hN : N.IsPhylogenetic) (hB : N.IsBinary) {Y : Set X}
    (hY : Y.Nontrivial) {f : E} (hf : N.graph.source f = lsa hN Y hY.nonempty) :
    f ∈ N.ancestralArcs Y := by
  have : Finite E := hN.finite_arcs
  set l := lsa hN Y hY.nonempty with hl
  let S : Set E := Subtype.val ''
    {e | (lsaNetwork hN Y hY.nonempty).graph.source e = (lsaNetwork hN Y hY.nonempty).root}
  have h2 : S.ncard = 2 := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    exact lsaNetwork_outdegree_root hN hB hY
  have hsub : S ⊆ {f | N.graph.source f = l} := by
    rintro _ ⟨e, he, rfl⟩
    exact congrArg Subtype.val he
  have hle : ({f | N.graph.source f = l} : Set E).ncard ≤ 2 := by
    change N.graph.outdegree l ≤ 2
    by_cases hr : l = N.root
    · rw [hr, hB.1]
    · have h₁ := hN.nonroot_indegree _ hr
      have h₃ : N.graph.outdegree l ≠ 0 := by
        intro h0
        obtain ⟨x, hx⟩ := (hN.leaves l).mp h0
        exact (lsa_spec hN Y hY.nonempty).1.leaf_ne hN hY x hx
      have h₂ := hB.2 _ hr h₃
      omega
  have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  have hfS : f ∈ S := heq ▸ (show f ∈ {f | N.graph.source f = l} from hf)
  obtain ⟨e, -, rfl⟩ := hfS
  exact e.2.2

/-- The least stable ancestor of a set of taxa of a binary network, other than the root, has one
parent arc. -/
theorem lsa_indegree (hN : N.IsPhylogenetic) (hB : N.IsBinary) {Y : Set X} (hY : Y.Nontrivial)
    (hr : lsa hN Y hY.nonempty ≠ N.root) : N.graph.indegree (lsa hN Y hY.nonempty) = 1 := by
  have : Finite E := hN.finite_arcs
  set l := lsa hN Y hY.nonempty with hl
  let S : Set E := Subtype.val ''
    {e | (lsaNetwork hN Y hY.nonempty).graph.source e = (lsaNetwork hN Y hY.nonempty).root}
  have h2 : S.ncard = 2 := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    exact lsaNetwork_outdegree_root hN hB hY
  have hsub : S ⊆ {f | N.graph.source f = l} := by
    rintro _ ⟨e, he, rfl⟩
    exact congrArg Subtype.val he
  have hout : 2 ≤ N.graph.outdegree l :=
    h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  have h₁ := hN.nonroot_indegree _ hr
  have h₂ := hB.2 _ hr (by omega)
  omega

/-- A path that avoids the arc `e`, from a vertex other than `l`, does not visit `l` when `e` is
the only arc entering `l`. -/
theorem avoidingReach_avoids {e : E} {l u v : V} (he : ∀ f, N.graph.target f = l → f = e)
    (h : N.AvoidingReach e u v) (hu : u ≠ l) :
    Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ l ∧ b ≠ l) u v ∧ v ≠ l := by
  induction h with
  | refl => exact ⟨.refl, hu⟩
  | @tail b c _ hbc ih =>
    obtain ⟨f, hfe, hfs, hft⟩ := hbc
    have hc : c ≠ l := fun hc => hfe (he f (hft.trans hc))
    exact ⟨ih.1.tail ⟨⟨f, hfs, hft⟩, ih.2, hc⟩, hc⟩

/-- The arc entering a stable ancestor other than the root, when it is the only one, dominates the
taxa. -/
theorem dominates_of_isStableAncestor {Y : Set X} {l : V} (hl : N.IsStableAncestor Y l)
    (hlr : l ≠ N.root) {e : E} (he : ∀ f, N.graph.target f = l → f = e) {x : X} (hx : x ∈ Y)
    (hxl : N.leaf x ≠ l) : N.Dominates e x := by
  intro h
  obtain ⟨hp, -⟩ := avoidingReach_avoids he h hlr.symm
  exact hl x hx ⟨hlr.symm, hxl, hp⟩

/-- **The least stable ancestor of `Y₁` is strictly above that of `Y₂`** when a taxon of `Y₂`
outside `Y₁` is below it. -/
theorem transGen_lsa (hN : N.IsPhylogenetic) (hB : N.IsBinary) {Y₁ Y₂ : Set X}
    (h₁ : Y₁.Nontrivial) (h₂ : Y₂.Nontrivial) (hsh : ShareNoInternalArc N Y₁ Y₂) {y : X}
    (hy₂ : y ∈ Y₂) (hy₁ : y ∉ Y₁)
    (hreach : N.graph.Reaches (lsa hN Y₁ h₁.nonempty) (N.leaf y)) :
    Relation.TransGen N.graph.Adj (lsa hN Y₁ h₁.nonempty) (lsa hN Y₂ h₂.nonempty) := by
  have : Finite E := hN.finite_arcs
  set l₁ := lsa hN Y₁ h₁.nonempty with hl₁
  set l₂ := lsa hN Y₂ h₂.nonempty with hl₂
  have hs₁ := lsa_spec hN Y₁ h₁.nonempty
  have hs₂ := lsa_spec hN Y₂ h₂.nonempty
  rcases Relation.ReflTransGen.cases_head hreach with h | ⟨w, ⟨f, hfs, hft⟩, hw⟩
  · exact absurd h.symm (hs₁.1.leaf_ne hN h₁ y)
  have hfa := lsa_arc_ancestral hN hB h₁ hfs
  by_cases hc : N.graph.Reaches l₂ l₁
  · exfalso
    have hf₁ : f ∈ subnetworkArcs N Y₁ :=
      ⟨l₁, hs₁, (show N.graph.Reaches l₁ (N.graph.source f) by rw [hfs]; exact .refl), hfa⟩
    have hf₂ : f ∈ subnetworkArcs N Y₂ :=
      ⟨l₂, hs₂, (show N.graph.Reaches l₂ (N.graph.source f) by rw [hfs]; exact hc),
        y, hy₂, by rw [hft]; exact hw⟩
    obtain ⟨x, hx⟩ := hsh f hf₁ hf₂
    have hout : N.graph.outdegree (N.leaf x) = 0 := (hN.leaves _).mpr ⟨x, rfl⟩
    have hw' : N.graph.Reaches (N.leaf x) (N.leaf y) := by rw [← hx, hft]; exact hw
    have hxy : N.leaf y = N.leaf x := N.graph.eq_of_reaches_of_outdegree_eq_zero hw' hout
    obtain ⟨z, hz, hzr⟩ := hfa
    rw [hx] at hzr
    have hzx : N.leaf z = N.leaf x := N.graph.eq_of_reaches_of_outdegree_eq_zero hzr hout
    rw [hN.leaf_injective (hxy.trans hzx.symm)] at hy₁
    exact hy₁ hz
  · have hw₂ : N.graph.Reaches w l₂ := by
      by_contra hn
      have hp : N.HasPathAvoiding w (N.leaf y) l₂ := by
        by_contra hp
        exact hn (reaches_of_not_hasPathAvoiding hw hp).1
      have hq : N.HasPathAvoiding N.root l₁ l₂ := by
        by_contra hq
        exact hc (reaches_of_not_hasPathAvoiding (hN.root_reaches l₁) hq).2
      exact hs₂.1 y hy₂ ⟨hq.1, hp.2.1,
        (hq.2.2.tail ⟨⟨f, hfs, hft⟩, hq.2.1, hp.1⟩).trans hp.2.2⟩
    exact Relation.TransGen.head' ⟨f, hfs, hft⟩ hw₂

theorem shareNoInternalArc_comm {Y₁ Y₂ : Set X} (h : ShareNoInternalArc N Y₁ Y₂) :
    ShareNoInternalArc N Y₂ Y₁ := fun e h₂ h₁ => h e h₁ h₂

/-- For one of the two sets, the least stable ancestor is not the root and has no taxon of the other
set outside the first below it. -/
theorem exists_lsa_separates (hN : N.IsPhylogenetic) (hB : N.IsBinary) [DecidableEq X]
    {Y₁ Y₂ : Finset X} (h₁ : (Y₁ : Set X).Nontrivial) (h₂ : (Y₂ : Set X).Nontrivial)
    (hd₁ : (Y₁ \ Y₂).Nonempty) (hd₂ : (Y₂ \ Y₁).Nonempty)
    (hsh : ShareNoInternalArc N Y₁ Y₂) :
    (lsa hN (Y₁ : Set X) h₁.nonempty ≠ N.root ∧
        ∀ y ∈ Y₂, y ∉ Y₁ → ¬ N.graph.Reaches (lsa hN (Y₁ : Set X) h₁.nonempty) (N.leaf y)) ∨
      (lsa hN (Y₂ : Set X) h₂.nonempty ≠ N.root ∧
        ∀ y ∈ Y₁, y ∉ Y₂ → ¬ N.graph.Reaches (lsa hN (Y₂ : Set X) h₂.nonempty) (N.leaf y)) := by
  have key : ∀ {A B : Finset X} (hA : (A : Set X).Nontrivial) (hB' : (B : Set X).Nontrivial),
      (B \ A).Nonempty → ShareNoInternalArc N A B →
      ¬ (lsa hN (A : Set X) hA.nonempty ≠ N.root ∧
        ∀ y ∈ B, y ∉ A → ¬ N.graph.Reaches (lsa hN (A : Set X) hA.nonempty) (N.leaf y)) →
      Relation.TransGen N.graph.Adj (lsa hN (A : Set X) hA.nonempty)
        (lsa hN (B : Set X) hB'.nonempty) := by
    intro A B hA hB' hd hs hn
    rw [not_and_or] at hn
    rcases hn with hr | hy
    · obtain ⟨y, hy⟩ := hd
      obtain ⟨hyB, hyA⟩ := mem_sdiff.1 hy
      rw [not_not] at hr
      exact transGen_lsa hN hB hA hB' hs (Finset.mem_coe.2 hyB) (fun h => hyA (Finset.mem_coe.1 h))
        (hr ▸ hN.root_reaches _)
    · push Not at hy
      obtain ⟨y, hyB, hyA, hr⟩ := hy
      exact transGen_lsa hN hB hA hB' hs (Finset.mem_coe.2 hyB) (fun h => hyA (Finset.mem_coe.1 h))
        hr
  by_contra h
  rw [not_or] at h
  have t₁ := key h₁ h₂ hd₂ hsh h.1
  have t₂ := key h₂ h₁ hd₁ (shareNoInternalArc_comm hsh) h.2
  exact hN.acyclic _ (t₁.trans t₂)

/-- **An arc above one of the sets**: it dominates every taxon of that set, and no taxon of the other
set outside it is below it. -/
theorem exists_separating_arc (hN : N.IsPhylogenetic) (hB : N.IsBinary) [DecidableEq X]
    {Y₁ Y₂ : Finset X} (h₁ : (Y₁ : Set X).Nontrivial) (h₂ : (Y₂ : Set X).Nontrivial)
    (hd₁ : (Y₁ \ Y₂).Nonempty) (hd₂ : (Y₂ \ Y₁).Nonempty)
    (hsh : ShareNoInternalArc N Y₁ Y₂) :
    (∃ e, (∀ x ∈ Y₁, N.Dominates e x) ∧ ∀ y ∈ Y₂, y ∉ Y₁ → ¬ N.IsBelow e y) ∨
      (∃ e, (∀ x ∈ Y₂, N.Dominates e x) ∧ ∀ y ∈ Y₁, y ∉ Y₂ → ¬ N.IsBelow e y) := by
  have main : ∀ {A B : Finset X} (hA : (A : Set X).Nontrivial),
      lsa hN (A : Set X) hA.nonempty ≠ N.root →
      (∀ y ∈ B, y ∉ A → ¬ N.graph.Reaches (lsa hN (A : Set X) hA.nonempty) (N.leaf y)) →
      ∃ e, (∀ x ∈ A, N.Dominates e x) ∧ ∀ y ∈ B, y ∉ A → ¬ N.IsBelow e y := by
    intro A B hA hr hn
    obtain ⟨e, he⟩ := (N.graph.indegree_eq_one_iff _).mp (lsa_indegree hN hB hA hr)
    have hs := lsa_spec hN (A : Set X) hA.nonempty
    refine ⟨e, fun x hx => ?_, fun y hy hyA hb => ?_⟩
    · exact dominates_of_isStableAncestor hs.1 hr (fun f hf => (he f).mp hf)
        (Finset.mem_coe.2 hx) (hs.1.leaf_ne hN hA x)
    · have ht : N.graph.target e = lsa hN (A : Set X) hA.nonempty := (he e).mpr rfl
      exact hn y hy hyA (ht ▸ hb)
  rcases exists_lsa_separates hN hB h₁ h₂ hd₁ hd₂ hsh with ⟨hr, hn⟩ | ⟨hr, hn⟩
  · exact Or.inl (main h₁ hr hn)
  · exact Or.inr (main h₂ hr hn)

end Indep

end Snaq
