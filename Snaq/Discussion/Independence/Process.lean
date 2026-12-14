module

public import Snaq.Discussion.Independence.Defs
public import Phylogenetics.NMSC.Exchangeability

/-! # Quartets from two 4-taxon sets: the process above an arc

Let `e` be an arc that dominates every taxon of `s₁`, with no taxon of `s₂ \ s₁` below it, where `s₁`
and `s₂` are the taxa of the quartet trees `q₁` and `q₂` and overlap in at most one taxon. Then the
gene tree displays `q₁` independently of whether it displays `q₂` (`eventMass_shows_and`).

The argument follows the process of the lineages of `s₁ ∪ s₂` (`Phylogenetics.NMSC.injDist`) and
splits it at `e` (`Phylogenetics.NMSC.belowMass_mul_injDist`). The forest at the top of `e` is a
binary forest on `s₁`.

* Its restriction to `s₂` is the singleton of the common taxon, or nothing, whatever the forest; by
  sampling consistency the law of the quartet on `s₂` does not depend on it.
* If the forest has a cluster of two taxa, that cluster decides the quartet on `s₁`.
* Otherwise the forest is the singletons of `s₁`, and the process above `e` is invariant under the
  transpositions of the taxa of `s₁` outside `s₂`, which fix the event on `s₂`; the three quartet
  trees on `s₁` are then equally likely jointly with that event (`eventMass_third`).

## Main definitions and results

* `Shows`: a forest restricted to the taxa of a quartet tree contains one of its cherries.
* `eventMass`: the mass of the forests with a property, under the process with injected forests.
* `nmscJointCF_eq_eventMass`, `nmscCF_eq_eventMass`: the concordance factors as such masses, for
  the lineages of any set of taxa containing those of the quartet trees.
* `eventMass_shows_and`: the independence at an arc.
-/

@[expose] public noncomputable section

namespace Snaq

namespace Indep

open Phylogenetics Finset RootedNetwork NMSC
open scoped Classical

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X} {θ : RootedNetwork.MetricData E} {ρ : ℝ}

/-! ### Forests showing a quartet tree -/

/-- The forest `H` shows the quartet tree `q`: its restriction to the taxa of `q` contains a cherry
of `q`. -/
def Shows (q : QuartetTree X) (H : Finset (Finset X)) : Prop :=
  ∃ B ∈ q.val, B ∈ traceForest q.taxa H

omit [Fintype X] in
theorem traceForest_traceForest {S Z : Finset X} (h : S ⊆ Z) (F : Finset (Finset X)) :
    traceForest S (traceForest Z F) = traceForest S F := by
  have hZS : Z ∩ S = S := inter_eq_right.2 h
  ext D
  constructor
  · intro hD
    obtain ⟨A', hA', hne, rfl⟩ := mem_traceForest.1 hD
    obtain ⟨A, hA, -, rfl⟩ := mem_traceForest.1 hA'
    refine mem_traceForest.2 ⟨A, hA, ?_, ?_⟩
    · rwa [inter_assoc, hZS] at hne
    · rw [inter_assoc, hZS]
  · intro hD
    obtain ⟨A, hA, hne, rfl⟩ := mem_traceForest.1 hD
    refine mem_traceForest.2
      ⟨A ∩ Z, mem_traceForest.2 ⟨A, hA, hne.mono (inter_subset_inter_left h), rfl⟩, ?_, ?_⟩
    · rwa [inter_assoc, hZS]
    · rw [inter_assoc, hZS]

/-- Two conditionals with equivalent conditions, whatever their decision procedures. -/
theorem ite_congr_iff {α : Type*} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q)
    (a b : α) : @ite α p hp a b = @ite α q hq a b := by
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.1 h1) h2
  · exact absurd (h.2 h2) h1
  · rfl

omit [Fintype X] in
theorem shows_traceForest [Fintype X] {q : QuartetTree X} {Z : Finset X} (h : q.taxa ⊆ Z)
    (G : Finset (Finset X)) : Shows q (traceForest Z G) ↔ Shows q G := by
  unfold Shows
  rw [traceForest_traceForest h]

omit [Fintype X] in
theorem traceForest_relabel (π : Equiv.Perm X) (S : Finset X) (H : Finset (Finset X)) :
    traceForest (S.map π.toEmbedding) (relabelFamily π H) =
      relabelFamily π (traceForest S H) := by
  have key : ∀ A : Finset X,
      A.map π.toEmbedding ∩ S.map π.toEmbedding = (A ∩ S).map π.toEmbedding :=
    fun A => (map_inter A S).symm
  unfold traceForest relabelFamily
  rw [filter_image, image_image, image_image]
  have hf : (H.filter fun A => (A.map π.toEmbedding ∩ S.map π.toEmbedding).Nonempty) =
      H.filter fun A => (A ∩ S).Nonempty :=
    filter_congr fun A _ => by rw [key, map_nonempty]
  rw [hf]
  exact image_congr fun A _ => key A

theorem shows_relabel (π : Equiv.Perm X) (q : QuartetTree X) (H : Finset (Finset X)) :
    Shows (relabelQuartet π q) (relabelFamily π H) ↔ Shows q H := by
  unfold Shows
  rw [taxa_relabelQuartet, traceForest_relabel]
  constructor
  · rintro ⟨B, hB, hBH⟩
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    exact ⟨A, hA, map_mem_relabelFamily.1 hBH⟩
  · rintro ⟨A, hA, hAH⟩
    exact ⟨A.map π.toEmbedding, mem_image_of_mem _ hA, map_mem_relabelFamily.2 hAH⟩

omit [Fintype X] in
theorem relabelQuartet_eq_self [Fintype X] {π : Equiv.Perm X} {q : QuartetTree X}
    (h : ∀ z ∈ q.taxa, π z = z) : relabelQuartet π q = q := by
  refine Subtype.ext ?_
  change relabelFamily π q.val = q.val
  refine relabel_eq_self fun z hz => h z ?_
  obtain ⟨B, hB, hzB⟩ := mem_lineages.1 hz
  exact q.subset_taxa hB hzB

theorem shows_relabel_of_fix {π : Equiv.Perm X} {q : QuartetTree X} (h : ∀ z ∈ q.taxa, π z = z)
    (H : Finset (Finset X)) : Shows q (relabelFamily π H) ↔ Shows q H := by
  conv_lhs => rw [← relabelQuartet_eq_self h]
  exact shows_relabel π q H

/-- A cluster of two taxa of `q` in a forest decides whether the forest shows `q`. -/
theorem shows_iff_of_mem {q : QuartetTree X} {H : Finset (Finset X)} (hH : IsForest H)
    {C : Finset X} (hC : C ∈ H) (hC2 : #C = 2) (hCq : C ⊆ q.taxa) : Shows q H ↔ C ∈ q.val := by
  have hCt : C ∈ traceForest q.taxa H := by
    have h := inter_mem_traceForest (Z := q.taxa) hC
      (by rw [inter_eq_left.2 hCq]; exact card_pos.1 (by omega))
    rwa [inter_eq_left.2 hCq] at h
  constructor
  · rintro ⟨B, hB, hBH⟩
    exact mem_val_of_cherry (hH.traceForest q.taxa) hCt hC2 hCq hB hBH
  · intro h
    exact ⟨C, h, hCt⟩

/-- A forest shows at most one quartet tree on a set of four taxa. -/
theorem eq_of_shows {r r' : QuartetTree X} {H : Finset (Finset X)} (hH : IsForest H)
    (ht : r.taxa = r'.taxa) (h : Shows r H) (h' : Shows r' H) : r = r' := by
  obtain ⟨B, hB, hBH⟩ := h
  obtain ⟨B', hB', hB'H⟩ := h'
  rw [← ht] at hB'H
  have hmem := mem_val_of_cherry (hH.traceForest r.taxa) hB'H (r'.card_of_mem hB')
    (ht ▸ r'.subset_taxa hB') hB hBH
  exact QuartetTree.eq_of_taxa_eq_of_mem ht hmem hB'

omit [Fintype X] in
/-- In a binary forest, a cluster meeting `S` in at least two taxa contains a cluster meeting `S` in
exactly two. -/
theorem exists_inter_two {H : Finset (Finset X)} (hF : IsGoodForest H) (S : Finset X) :
    ∀ A ∈ H, 2 ≤ #(A ∩ S) → ∃ C ∈ H, #(C ∩ S) = 2 := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hA h2
    by_cases h2' : #(A ∩ S) = 2
    · exact ⟨A, hA, h2'⟩
    obtain ⟨B, hB, C, hC, hBC, rfl⟩ :=
      hF.2 A hA (le_trans h2 (card_le_card inter_subset_left))
    have hcard : #((B ∪ C) ∩ S) = #(B ∩ S) + #(C ∩ S) := by
      rw [union_inter_distrib_right,
        card_union_of_disjoint (hBC.mono inter_subset_left inter_subset_left)]
    have hB0 := (hF.1.1 B hB).card_pos
    have hC0 := (hF.1.1 C hC).card_pos
    have hBC' : #(B ∪ C) = #B + #C := card_union_of_disjoint hBC
    by_cases hB2 : 2 ≤ #(B ∩ S)
    · exact ih B (subset_union_left.ssubset_of_ne fun h => by rw [← h] at hBC'; omega) hB hB2
    by_cases hC2 : 2 ≤ #(C ∩ S)
    · exact ih C (subset_union_right.ssubset_of_ne fun h => by rw [← h] at hBC'; omega) hC hC2
    omega

/-- A binary forest with a cluster containing four taxa shows a quartet tree on them. -/
theorem exists_shows {H : Finset (Finset X)} (hF : IsGoodForest H) {A : Finset X} (hA : A ∈ H)
    {s : Finset X} (hs : s ⊆ A) (h4 : #s = 4) : ∃ r ∈ treesOn s, Shows r H := by
  have hAs : A ∩ s = s := inter_eq_right.2 hs
  obtain ⟨C, hC, hC2⟩ := exists_inter_two hF s A hA (by rw [hAs, h4]; omega)
  refine ⟨quartetOfCherry s (C ∩ s) h4 inter_subset_right hC2,
    mem_treesOn.2 (quartetOfCherry_taxa _ _ _ _ _), C ∩ s, by simp, ?_⟩
  rw [quartetOfCherry_taxa]
  exact inter_mem_traceForest hC (card_pos.1 (by omega))

/-- Exactly one quartet tree on `s` is shown, by a binary forest with a cluster containing `s`. -/
theorem sum_treesOn_shows {H : Finset (Finset X)} (hF : IsGoodForest H) {A : Finset X}
    (hA : A ∈ H) {s : Finset X} (hs : s ⊆ A) (h4 : #s = 4) (Q : Prop) (d : ℝ) :
    ∑ r ∈ treesOn s, (if Shows r H ∧ Q then d else 0) = if Q then d else 0 := by
  obtain ⟨r₀, hr₀, hs₀⟩ := exists_shows hF hA hs h4
  rw [sum_eq_single_of_mem r₀ hr₀]
  · by_cases hQ : Q <;> simp [hQ, hs₀]
  · intro r hr hne
    have hn : ¬ Shows r H := fun h =>
      hne (eq_of_shows hF.1 ((mem_treesOn.1 hr).trans (mem_treesOn.1 hr₀).symm) h hs₀)
    simp [hn]

/-! ### The mass of an event -/

variable (N θ ρ) in
/-- The mass of the forests with the property `P`, under the process with injected forests. -/
def eventMass (inj : V → Finset (Finset X)) (P : Finset (Finset X) → Prop) : ℝ :=
  ∑ H, if P H then injDist N θ ρ inj H else 0

theorem eventMass_congr {inj : V → Finset (Finset X)} {P Q : Finset (Finset X) → Prop}
    (h : ∀ H, injDist N θ ρ inj H ≠ 0 → (P H ↔ Q H)) :
    eventMass N θ ρ inj P = eventMass N θ ρ inj Q := by
  unfold eventMass
  refine sum_congr rfl fun H _ => ?_
  by_cases hd : injDist N θ ρ inj H = 0
  · simp [hd]
  · exact ite_congr_iff (h H hd) _ _

theorem eventMass_true (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {inj : V → Finset (Finset X)} (hinj : ValidInj inj) :
    eventMass N θ ρ inj (fun _ => True) = 1 := by
  unfold eventMass
  simp only [ite_true]
  exact sum_injDist hN hθ hρ hinj

theorem eventMass_false {inj : V → Finset (Finset X)} :
    eventMass N θ ρ inj (fun _ => False) = 0 := by
  simp [eventMass]

/-- Sampling consistency, for the mass of an event that depends on the restriction to `S`. -/
theorem eventMass_trace (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {inj : V → Finset (Finset X)} (hinj : ValidInj inj) (S : Finset X)
    (P : Finset (Finset X) → Prop) :
    eventMass N θ ρ inj (fun H => P (traceForest S H)) =
      eventMass N θ ρ (fun v => traceForest S (inj v)) P := by
  unfold eventMass
  have h : ∀ G : Finset (Finset X), (if P (traceForest S G) then injDist N θ ρ inj G else 0) =
      ∑ H, if traceForest S G = H then (if P H then injDist N θ ρ inj G else 0) else 0 := by
    intro G
    rw [sum_ite_eq]
    simp
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun H _ => ?_
  rw [← sum_injDist_trace hN hθ hρ hinj S H]
  by_cases hP : P H
  · simp only [hP, ite_true]
  · simp [hP]

theorem eventMass_shows (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {inj : V → Finset (Finset X)} (hinj : ValidInj inj) (q : QuartetTree X) :
    eventMass N θ ρ inj (Shows q) =
      cherryMass N θ ρ (fun v => traceForest q.taxa (inj v)) q := by
  have h := eventMass_trace hN hθ hρ hinj q.taxa (fun H => ∃ B ∈ q.val, B ∈ H)
  change eventMass N θ ρ inj (fun H => ∃ B ∈ q.val, B ∈ traceForest q.taxa H) = _
  rw [h]
  unfold eventMass cherryMass
  exact sum_congr rfl fun H _ => ite_congr_iff Iff.rfl _ _

/-- **The Markov property at an arc**, for the mass of an event. -/
theorem belowMass_mul_eventMass (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {inj : V → Finset (Finset X)} (hinj : ValidInj inj) {e : E}
    (hdom : DominatedInj N e inj) (P : Finset (Finset X) → Prop) :
    belowMass X N e * eventMass N θ ρ inj P =
      ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
        (∏ v ∈ belowSet N e, vertexWeight N θ ρ inj v bot top) *
          eventMass N θ ρ (liftInj N e inj (top e)) P := by
  unfold eventMass
  simp only [mul_sum]
  have h : ∀ H : Finset (Finset X), belowMass X N e *
      (if P H then injDist N θ ρ inj H else 0) =
      ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
        (∏ v ∈ belowSet N e, vertexWeight N θ ρ inj v bot top) *
          (if P H then injDist N θ ρ (liftInj N e inj (top e)) H else 0) := by
    intro H
    split_ifs
    · exact belowMass_mul_injDist hN hθ hρ hinj hdom H
    · simp
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun bot _ => ?_
  rw [sum_comm]

/-- The mass of an event is that of its image under a permutation fixing the injected forests. -/
theorem eventMass_relabel {inj : V → Finset (Finset X)} (π : Equiv.Perm X)
    (hsym : relabelInj π inj = inj) (P : Finset (Finset X) → Prop) :
    eventMass N θ ρ inj P = eventMass N θ ρ inj (fun H => P (relabelFamily π H)) := by
  unfold eventMass
  rw [← (relabelFamilyEquiv π).sum_comp]
  refine sum_congr rfl fun H _ => ?_
  simp only [relabelFamilyEquiv_apply]
  have hd : injDist N θ ρ inj (relabelFamily π H) = injDist N θ ρ inj H := by
    calc injDist N θ ρ inj (relabelFamily π H)
        = injDist N θ ρ (relabelInj π inj) (relabelFamily π H) := by rw [hsym]
      _ = injDist N θ ρ inj H := injDist_relabel π inj H
  rw [hd]
  rfl

/-- **The three quartet trees on `s` are equally likely, jointly with an event `Q`**, when the
injected forests and `Q` are fixed by the transpositions of the taxa of `s` other than `a`. -/
theorem eventMass_third {inj : V → Finset (Finset X)} {s : Finset X} (hs : #s = 4) {a : X}
    (ha : a ∈ s)
    (hsym : ∀ x ∈ s, ∀ y ∈ s, x ≠ a → y ≠ a → relabelInj (Equiv.swap x y) inj = inj)
    {Q : Finset (Finset X) → Prop}
    (hQ : ∀ x ∈ s, ∀ y ∈ s, x ≠ a → y ≠ a → ∀ H, Q (relabelFamily (Equiv.swap x y) H) ↔ Q H)
    (hsupp : ∀ H, injDist N θ ρ inj H ≠ 0 → IsGoodForest H ∧ ∃ A ∈ H, s ⊆ A)
    {r : QuartetTree X} (hr : r ∈ treesOn s) :
    eventMass N θ ρ inj (fun H => Shows r H ∧ Q H) = eventMass N θ ρ inj Q / 3 := by
  have heq : ∀ r₁ ∈ treesOn s, ∀ r₂ ∈ treesOn s,
      eventMass N θ ρ inj (fun H => Shows r₁ H ∧ Q H) =
        eventMass N θ ρ inj (fun H => Shows r₂ H ∧ Q H) := by
    intro r₁ h₁ r₂ h₂
    have ht₁ := mem_treesOn.1 h₁
    have ht₂ := mem_treesOn.1 h₂
    obtain ⟨B₁, hB₁, haB₁⟩ := exists_cherry_mem r₁ (ht₁ ▸ ha)
    obtain ⟨B₂, hB₂, haB₂⟩ := exists_cherry_mem r₂ (ht₂ ▸ ha)
    obtain ⟨x₁, hx₁⟩ : ∃ x₁, B₁ = {a, x₁} ∧ x₁ ≠ a := by
      obtain ⟨u, v, huv, hB⟩ := card_eq_two.1 (r₁.card_of_mem hB₁)
      rw [hB, mem_insert, mem_singleton] at haB₁
      rcases haB₁ with rfl | rfl
      · exact ⟨v, hB, huv.symm⟩
      · exact ⟨u, by rw [hB, pair_comm], huv⟩
    obtain ⟨x₂, hx₂⟩ : ∃ x₂, B₂ = {a, x₂} ∧ x₂ ≠ a := by
      obtain ⟨u, v, huv, hB⟩ := card_eq_two.1 (r₂.card_of_mem hB₂)
      rw [hB, mem_insert, mem_singleton] at haB₂
      rcases haB₂ with rfl | rfl
      · exact ⟨v, hB, huv.symm⟩
      · exact ⟨u, by rw [hB, pair_comm], huv⟩
    obtain ⟨hBe₁, hxa₁⟩ := hx₁
    obtain ⟨hBe₂, hxa₂⟩ := hx₂
    have hxY₁ : x₁ ∈ s := ht₁ ▸ r₁.subset_taxa hB₁ (by simp [hBe₁])
    have hxY₂ : x₂ ∈ s := ht₂ ▸ r₂.subset_taxa hB₂ (by simp [hBe₂])
    by_cases hx : x₁ = x₂
    · have : r₁ = r₂ := QuartetTree.eq_of_taxa_eq_of_mem (ht₁.trans ht₂.symm) hB₁
        (by rw [hBe₁, hx, ← hBe₂]; exact hB₂)
      rw [this]
    · have hsw : relabelQuartet (Equiv.swap x₁ x₂) r₁ = r₂ := by
        refine QuartetTree.eq_of_taxa_eq_of_mem ?_ (B := B₂) ?_ hB₂
        · rw [taxa_relabelQuartet, ht₁, ht₂]
          ext z
          simp only [mem_map_equiv, Equiv.symm_swap]
          by_cases hz1 : z = x₁
          · subst hz1
            simp [hxY₁, hxY₂]
          by_cases hz2 : z = x₂
          · subst hz2
            simp [hxY₁, hxY₂]
          rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
        · have : B₂ = B₁.map (Equiv.swap x₁ x₂).toEmbedding := by
            rw [hBe₁, hBe₂, map_insert, map_singleton]
            simp [Equiv.swap_apply_of_ne_of_ne hxa₁.symm hxa₂.symm]
          rw [this]
          exact mem_image_of_mem _ hB₁
      rw [eventMass_relabel (Equiv.swap x₁ x₂) (hsym x₁ hxY₁ x₂ hxY₂ hxa₁ hxa₂)
        (fun H => Shows r₂ H ∧ Q H)]
      refine congrArg _ (funext fun H => propext ?_)
      rw [← hsw, shows_relabel, hQ x₁ hxY₁ x₂ hxY₂ hxa₁ hxa₂ H]
  have hsum : ∑ r' ∈ treesOn s, eventMass N θ ρ inj (fun H => Shows r' H ∧ Q H) =
      eventMass N θ ρ inj Q := by
    unfold eventMass
    rw [sum_comm]
    refine sum_congr rfl fun H _ => ?_
    by_cases hd : injDist N θ ρ inj H = 0
    · simp [hd]
    obtain ⟨hgood, A, hA, hsA⟩ := hsupp H hd
    exact (sum_congr rfl fun r' _ => ite_congr_iff Iff.rfl _ _).trans
      ((sum_treesOn_shows hgood hA hsA hs (Q H) _).trans (ite_congr_iff Iff.rfl _ _))
  rw [sum_congr rfl fun r' hr' => heq r' hr' r hr, sum_const, card_treesOn hs] at hsum
  simp only [nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

/-! ### The concordance factors as masses of events -/

/-- The mass of an event of the gene tree on all the taxa that depends on its restriction to `Z`. -/
theorem sum_geneTreeDist_eq_eventMass (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (Z : Finset X) (P : Finset (Finset X) → Prop) :
    ∑ G, (if P (traceForest Z G) then geneTreeDist N θ ρ G else 0) =
      eventMass N θ ρ (taxaInj N Z) P := by
  unfold eventMass
  have h : ∀ G : Finset (Finset X), (if P (traceForest Z G) then geneTreeDist N θ ρ G else 0) =
      ∑ H, if traceForest Z G = H then (if P H then geneTreeDist N θ ρ G else 0) else 0 := by
    intro G
    rw [sum_ite_eq]
    simp
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun H _ => ?_
  have hd : injDist N θ ρ (taxaInj N Z) H =
      ∑ G, (if traceForest Z G = H then geneTreeDist N θ ρ G else 0) :=
    (geneTreeDist_trace hN hθ hρ Z H).symm
  rw [hd]
  by_cases hP : P H
  · simp only [hP, ite_true]
  · simp [hP]

theorem nmscJointCF_eq_eventMass (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (q₁ q₂ : QuartetTree X) {Z : Finset X} (h₁ : q₁.taxa ⊆ Z)
    (h₂ : q₂.taxa ⊆ Z) :
    nmscJointCF N θ ρ q₁ q₂ =
      eventMass N θ ρ (taxaInj N Z) (fun H => Shows q₁ H ∧ Shows q₂ H) := by
  rw [← sum_geneTreeDist_eq_eventMass hN hθ hρ Z]
  unfold nmscJointCF
  refine sum_congr rfl fun G _ => ite_congr_iff ?_ _ _
  rw [shows_traceForest h₁, shows_traceForest h₂]
  exact and_congr (displays_unroot_iff q₁ G) (displays_unroot_iff q₂ G)

theorem nmscCF_eq_eventMass (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (q : QuartetTree X) {Z : Finset X} (h : q.taxa ⊆ Z) :
    nmscCF N θ ρ q = eventMass N θ ρ (taxaInj N Z) (Shows q) := by
  rw [← sum_geneTreeDist_eq_eventMass hN hθ hρ Z]
  unfold nmscCF
  refine sum_congr rfl fun G _ => ite_congr_iff ?_ _ _
  rw [shows_traceForest h]
  exact displays_unroot_iff q G

/-! ### The independence at an arc -/

omit [Fintype X] in
/-- The restriction to `S` of a forest whose lineages meet `S` in at most one taxon. -/
theorem traceForest_of_card_le_one {F : Finset (Finset X)} {S : Finset X}
    (h : #(lineages F ∩ S) ≤ 1) :
    traceForest S F = (lineages F ∩ S).image fun z => ({z} : Finset X) := by
  have hsub : ∀ A ∈ F, A ∩ S ⊆ lineages F ∩ S := fun A hA =>
    inter_subset_inter_right (fun z hz => mem_lineages.2 ⟨A, hA, hz⟩)
  ext D
  rw [mem_traceForest, mem_image]
  constructor
  · rintro ⟨A, hA, ⟨z, hz⟩, rfl⟩
    refine ⟨z, hsub A hA hz, ?_⟩
    refine (eq_singleton_iff_unique_mem.2 ⟨hz, fun w hw => ?_⟩).symm
    exact card_le_one.1 h w (hsub A hA hw) z (hsub A hA hz)
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hzF, hzS⟩ := mem_inter.1 hz
    obtain ⟨A, hA, hzA⟩ := mem_lineages.1 hzF
    have hzAS : z ∈ A ∩ S := mem_inter.2 ⟨hzA, hzS⟩
    refine ⟨A, hA, ⟨z, hzAS⟩, eq_singleton_iff_unique_mem.2 ⟨hzAS, fun w hw => ?_⟩⟩
    exact card_le_one.1 h w (hsub A hA hw) z hz

/-- **The independence at an arc**: if `e` dominates every taxon of `q₁`, no taxon of `q₂` outside
`q₁` is below `e`, and the taxa of `q₁` and `q₂` overlap in at most one taxon, then for the lineages
of their taxa the mass of the forests showing both is the product of the masses. -/
theorem eventMass_shows_and (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (q₁ q₂ : QuartetTree X) (hov : #(q₁.taxa ∩ q₂.taxa) ≤ 1) {e : E}
    (hd : ∀ x ∈ q₁.taxa, N.Dominates e x)
    (hn : ∀ y ∈ q₂.taxa, y ∉ q₁.taxa → ¬ N.IsBelow e y) :
    eventMass N θ ρ (taxaInj N (q₁.taxa ∪ q₂.taxa)) (fun H => Shows q₁ H ∧ Shows q₂ H) =
      eventMass N θ ρ (taxaInj N (q₁.taxa ∪ q₂.taxa)) (Shows q₁) *
        eventMass N θ ρ (taxaInj N (q₁.taxa ∪ q₂.taxa)) (Shows q₂) := by
  set s₁ := q₁.taxa with hs₁
  set s₂ := q₂.taxa with hs₂
  set Z := s₁ ∪ s₂ with hZ
  set inj := taxaInj N Z with hinj
  have hv : ValidInj inj := validInj_taxaInj Z
  have hbelow : ∀ x, x ∈ Z ∧ N.IsBelow e x ↔ x ∈ s₁ := by
    intro x
    constructor
    · rintro ⟨hx, hb⟩
      by_contra hx₁
      rcases mem_union.1 hx with h | h
      · exact hx₁ h
      · exact hn x h hx₁ hb
    · intro hx
      exact ⟨mem_union_left _ hx, (hd x hx).isBelow hN⟩
  have hdom : DominatedInj N e inj :=
    dominatedInj_taxaInj fun x hx hb => hd x ((hbelow x).1 ⟨hx, hb⟩)
  -- the law of the quartet on `s₂` above `e`
  set F₀ : Finset (Finset X) := (s₁ ∩ s₂).image fun z => ({z} : Finset X) with hF₀
  set K := cherryMass N θ ρ (liftInj N e (fun v => traceForest s₂ (inj v)) F₀) q₂ with hK
  have hloc : ∀ bot top : E → Finset (Finset X),
      ∏ v ∈ belowSet N e, vertexWeight N θ ρ inj v bot top ≠ 0 →
      eventMass N θ ρ (liftInj N e inj (top e)) (Shows q₂) = K ∧
        eventMass N θ ρ (liftInj N e inj (top e)) (fun H => Shows q₁ H ∧ Shows q₂ H) =
          eventMass N θ ρ (liftInj N e inj (top e)) (Shows q₁) * K := by
    intro bot top hg
    set F := top e with hFdef
    have hgood : IsGoodForest F := good_top_of_prod_ne_zero hN hv hg
    have hlinF : ∀ x, x ∈ lineages F ↔ x ∈ s₁ := fun x =>
      (lineages_top_of_prod_ne_zero hN hv hdom hg x).trans
        ((exists_mem_below_taxaInj x).trans (hbelow x))
    have hlinF' : lineages F = s₁ := by
      ext x
      exact hlinF x
    set inj' := liftInj N e inj F with hinj'
    have hl : ValidInj inj' :=
      validInj_liftInj hv hgood fun x hx => (exists_mem_below_taxaInj x).2 ((hbelow x).2 ((hlinF x).1 hx))
    have hsrc : F ⊆ inj' (N.graph.source e) := by
      intro C hC
      rw [hinj']
      unfold liftInj
      exact mem_union_right _ (by simpa using hC)
    have hK' : eventMass N θ ρ inj' (Shows q₂) = K := by
      rw [eventMass_shows hN hθ hρ hl, hK]
      congr 1
      funext v
      rw [hinj']
      unfold liftInj
      rw [traceForest_union]
      congr 1
      · split_ifs
        · simp
        · rfl
      · split_ifs
        · rw [traceForest_of_card_le_one (by rwa [hlinF']), hlinF']
        · simp
    refine ⟨hK', ?_⟩
    rw [← hK']
    -- the support above `e`
    have hsupp : ∀ H, injDist N θ ρ inj' H ≠ 0 → IsGoodForest H ∧ F ⊆ H ∧ ∃ A ∈ H, s₁ ⊆ A := by
      intro H hH
      obtain ⟨hgH, hsubH, hlinH, honeH⟩ := injDist_support hN hl hH
      obtain ⟨x₀, hx₀⟩ : s₁.Nonempty := card_pos.1 (by rw [hs₁, q₁.card_taxa]; omega)
      have hx₀F : x₀ ∈ lineages F := (hlinF x₀).2 hx₀
      obtain ⟨C₀, hC₀, -⟩ := mem_lineages.1 hx₀F
      have hone := honeH ⟨N.graph.source e, C₀, hsrc hC₀⟩
      refine ⟨hgH, (hsrc.trans (hsubH _)), lineages H, lineages_mem_of_card_roots_eq_one hone,
        fun x hx => (hlinH x).2 ⟨N.graph.source e, ?_⟩⟩
      obtain ⟨C, hC, hxC⟩ := mem_lineages.1 ((hlinF x).2 hx)
      exact mem_lineages.2 ⟨C, hsrc hC, hxC⟩
    by_cases h2 : ∃ C ∈ F, #C = 2
    · obtain ⟨C, hC, hC2⟩ := h2
      have hCs : C ⊆ s₁ := fun x hx => (hlinF x).1 (mem_lineages.2 ⟨C, hC, hx⟩)
      have hiff : ∀ H, injDist N θ ρ inj' H ≠ 0 → (Shows q₁ H ↔ C ∈ q₁.val) := fun H hH =>
        shows_iff_of_mem (hsupp H hH).1.1 ((hsupp H hH).2.1 hC) hC2 hCs
      have hJ : eventMass N θ ρ inj' (fun H => Shows q₁ H ∧ Shows q₂ H) =
          eventMass N θ ρ inj' (fun H => C ∈ q₁.val ∧ Shows q₂ H) :=
        eventMass_congr fun H hH => and_congr_left' (hiff H hH)
      have hM : eventMass N θ ρ inj' (Shows q₁) = eventMass N θ ρ inj' (fun _ => C ∈ q₁.val) :=
        eventMass_congr fun H hH => hiff H hH
      rw [hJ, hM]
      by_cases hCq : C ∈ q₁.val
      · simp only [hCq, true_and]
        rw [eventMass_true hN hθ hρ hl, one_mul]
      · simp only [hCq, false_and]
        rw [eventMass_false, zero_mul]
    · -- the forest at the top of `e` is the singletons of `s₁`
      have hF : F = s₁.image fun x => ({x} : Finset X) := by
        rw [hgood.eq_singletons h2, hlinF']
      obtain ⟨a, ha, haout⟩ : ∃ a ∈ s₁, ∀ z ∈ s₁, z ≠ a → z ∉ s₂ := by
        by_cases hI : (s₁ ∩ s₂).Nonempty
        · obtain ⟨x, hx⟩ := hI
          refine ⟨x, (mem_inter.1 hx).1, fun z hz hzx hz₂ => hzx ?_⟩
          exact card_le_one.1 hov z (mem_inter.2 ⟨hz, hz₂⟩) x hx
        · obtain ⟨x, hx⟩ : s₁.Nonempty := card_pos.1 (by rw [hs₁, q₁.card_taxa]; omega)
          exact ⟨x, hx, fun z hz _ hz₂ => hI ⟨z, mem_inter.2 ⟨hz, hz₂⟩⟩⟩
      have hsym : ∀ x ∈ s₁, ∀ y ∈ s₁, x ≠ a → y ≠ a →
          relabelInj (Equiv.swap x y) inj' = inj' := by
        intro x hx y hy _ _
        refine relabelInj_lift_taxaInj (fun z hz hzb => ?_) ?_
        · have hzs : z ∉ s₁ := fun h => hzb ((hd z h).isBelow hN)
          exact Equiv.swap_apply_of_ne_of_ne (fun h => hzs (h ▸ hx)) (fun h => hzs (h ▸ hy))
        · rw [hF]
          exact relabelFamily_swap_singletons hx hy
      have hfix : ∀ x ∈ s₁, ∀ y ∈ s₁, x ≠ a → y ≠ a → ∀ z ∈ s₂, Equiv.swap x y z = z := by
        intro x hx y hy hxa hya z hz
        refine Equiv.swap_apply_of_ne_of_ne (fun h => haout x hx hxa (h ▸ hz))
          (fun h => haout y hy hya (h ▸ hz))
      have hsupp' : ∀ H, injDist N θ ρ inj' H ≠ 0 → IsGoodForest H ∧ ∃ A ∈ H, s₁ ⊆ A :=
        fun H hH => ⟨(hsupp H hH).1, (hsupp H hH).2.2⟩
      have hq₁ : q₁ ∈ treesOn s₁ := mem_treesOn.2 rfl
      have hJ := eventMass_third (inj := inj') q₁.card_taxa ha hsym
        (Q := Shows q₂) (fun x hx y hy hxa hya H => shows_relabel_of_fix
          (hfix x hx y hy hxa hya) H) hsupp' hq₁
      have hM := eventMass_third (inj := inj') q₁.card_taxa ha hsym
        (Q := fun _ => True) (fun _ _ _ _ _ _ _ => Iff.rfl) hsupp' hq₁
      have hM' : eventMass N θ ρ inj' (Shows q₁) =
          eventMass N θ ρ inj' (fun H => Shows q₁ H ∧ True) := by
        simp only [and_true]
      rw [hJ, hM', hM, eventMass_true hN hθ hρ hl]
      ring
  have hpos := belowMass_pos (N := N) (X := X) e
  have hM₂ : eventMass N θ ρ inj (Shows q₂) = K := by
    refine mul_left_cancel₀ hpos.ne' ?_
    rw [belowMass_mul_eventMass hN hθ hρ hv hdom, ← sum_sum_below (θ := θ) (ρ := ρ) hN hθ hρ hv e,
      sum_mul]
    refine sum_congr rfl fun bot _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun top _ => ?_
    by_cases hg : ∏ v ∈ belowSet N e, vertexWeight N θ ρ inj v bot top = 0
    · simp [hg]
    · rw [(hloc bot top hg).1]
  rw [hM₂]
  refine mul_left_cancel₀ hpos.ne' ?_
  rw [belowMass_mul_eventMass hN hθ hρ hv hdom, ← mul_assoc,
    belowMass_mul_eventMass hN hθ hρ hv hdom, sum_mul]
  refine sum_congr rfl fun bot _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun top _ => ?_
  by_cases hg : ∏ v ∈ belowSet N e, vertexWeight N θ ρ inj v bot top = 0
  · simp [hg]
  · rw [(hloc bot top hg).2]
    ring

end Indep

end Snaq
