module

public import Snaq.Discussion.Independence.Process
public import Phylogenetics.Coalescent.PMF

/-! # Quartets from two 4-taxon sets: lower bounds on the mass of an event

Tools to bound the mass of an event from below on an explicit network.

* `absMass F P`: the probability that the population above the root, entered by the forest `F`,
  produces a forest with the property `P`. First-step analysis (`absMass_ge_sum`) and decided
  events (`absMass_eq_one`, `absMass_shows_eq_one`).
* `eventMass_ge`: the mass of an event is at least the weight of one history times the mass of the
  event above the root, for the forest arriving at the root in that history.
* `injWeight_tree`: on a network whose vertices other than the root have one parent arc, of
  inheritance one, at inheritance correlation `0`, the weight of a history whose forest at the
  bottom of each arc is the forest arriving at its target is the product of the transition
  probabilities along the arcs.
-/

@[expose] public noncomputable section

namespace Snaq

namespace Indep

open Phylogenetics Finset RootedNetwork NMSC
open scoped Classical

/-! ### The population above the root -/

section Absorption

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The probability that the population above the root, entered by the forest `F`, produces a forest
with the property `P`. -/
def absMass (F : Finset (Finset X)) (P : Finset (Finset X) → Prop) : ℝ :=
  ∑ G, if P G then kingmanAbsorption F G else 0

theorem absMass_nonneg {F : Finset (Finset X)} (hF : IsForest F) (P : Finset (Finset X) → Prop) :
    0 ≤ absMass F P :=
  sum_nonneg fun G _ => by
    split_ifs
    · exact kingmanAbsorption_nonneg hF G
    · exact le_rfl

/-- An event that holds on every forest containing `F` has mass one. -/
theorem absMass_eq_one {F : Finset (Finset X)} (hF : IsForest F) {P : Finset (Finset X) → Prop}
    (h : ∀ G, IsForest G → F ⊆ G → P G) : absMass F P = 1 := by
  rw [← kingmanAbsorption_sum hF]
  refine sum_congr rfl fun G _ => ?_
  by_cases hG : kingmanAbsorption F G = 0
  · simp [hG]
  · obtain ⟨hGf, hsub, -⟩ := kingmanAbsorption_support_forest hF hG
    simp only [h G hGf hsub, ite_true]

/-- **First-step analysis**, as a lower bound over some of the merges. -/
theorem absMass_ge_sum {F : Finset (Finset X)} (hF : IsForest F) (hk : 2 ≤ #(roots F))
    (P : Finset (Finset X) → Prop) {S : Finset (Finset (Finset X))} (hS : S ⊆ merges F) :
    (((#(roots F)).choose 2 : ℕ) : ℝ)⁻¹ * ∑ F' ∈ S, absMass F' P ≤ absMass F P := by
  have hfirst : absMass F P =
      (((#(roots F)).choose 2 : ℕ) : ℝ)⁻¹ * ∑ F' ∈ merges F, absMass F' P := by
    unfold absMass
    rw [mul_sum]
    simp only [kingmanAbsorption_first_step hF hk, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun G _ => ?_
    split_ifs
    · rw [← mul_sum]
    · simp
  rw [hfirst]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  exact sum_le_sum_of_subset_of_nonneg hS fun F' hF' _ =>
    absMass_nonneg (hF.of_mem_merges hF').1 P

omit [Fintype X] in
/-- A cluster meeting the taxa of `q` in a cherry of `q` shows `q`. -/
theorem shows_of_mem {q : QuartetTree X} {G : Finset (Finset X)} {C : Finset X} (hC : C ∈ G)
    (hCq : C ∩ q.taxa ∈ q.val) : Shows q G := by
  refine ⟨C ∩ q.taxa, hCq, inter_mem_traceForest hC ?_⟩
  exact card_pos.1 (by rw [q.card_of_mem hCq]; omega)

/-- A forest with clusters deciding `q₁` and `q₂` in their favour shows both, after any number of
merges. -/
theorem absMass_shows_eq_one {F : Finset (Finset X)} (hF : IsForest F) {q₁ q₂ : QuartetTree X}
    {C₁ C₂ : Finset X} (h₁ : C₁ ∈ F) (h₂ : C₂ ∈ F) (hq₁ : C₁ ∩ q₁.taxa ∈ q₁.val)
    (hq₂ : C₂ ∩ q₂.taxa ∈ q₂.val) : absMass F (fun G => Shows q₁ G ∧ Shows q₂ G) = 1 :=
  absMass_eq_one hF fun _ _ hsub => ⟨shows_of_mem (hsub h₁) hq₁, shows_of_mem (hsub h₂) hq₂⟩

/-- A forest with a cluster deciding `q` in its favour shows it, after any number of merges. -/
theorem absMass_show_eq_one {F : Finset (Finset X)} (hF : IsForest F) {q : QuartetTree X}
    {C : Finset X} (h : C ∈ F) (hq : C ∩ q.taxa ∈ q.val) : absMass F (Shows q) = 1 :=
  absMass_eq_one hF fun _ _ hsub => shows_of_mem (hsub h) hq

end Absorption

/-! ### One history -/

section History

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X} {θ : RootedNetwork.MetricData E} {ρ : ℝ}

/-- The mass of an event is at least the weight of one history times the mass of the event above
the root. -/
theorem eventMass_ge (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {inj : V → Finset (Finset X)} (hinj : ValidInj inj) (P : Finset (Finset X) → Prop)
    (bot top : E → Finset (Finset X)) :
    injWeight N θ ρ inj bot top * absMass (arriving N inj top N.root) P ≤
      eventMass N θ ρ inj P := by
  have heq : eventMass N θ ρ inj P = ∑ b : E → Finset (Finset X), ∑ t : E → Finset (Finset X),
      ∑ G, if P G then injWeight N θ ρ inj b t * kingmanAbsorption (arriving N inj t N.root) G
        else 0 := by
    unfold eventMass injDist
    have h1 : ∀ G : Finset (Finset X), (if P G then ∑ b : E → Finset (Finset X),
        ∑ t : E → Finset (Finset X),
          injWeight N θ ρ inj b t * kingmanAbsorption (arriving N inj t N.root) G else 0) =
        ∑ b : E → Finset (Finset X), ∑ t : E → Finset (Finset X), (if P G then
          injWeight N θ ρ inj b t * kingmanAbsorption (arriving N inj t N.root) G else 0) := by
      intro G
      split_ifs <;> simp
    simp only [h1]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun b _ => Finset.sum_comm
  have hterm : ∀ b t : E → Finset (Finset X), 0 ≤ ∑ G, if P G then
      injWeight N θ ρ inj b t * kingmanAbsorption (arriving N inj t N.root) G else 0 :=
    fun b t => sum_nonneg fun G _ => by
      split_ifs
      · exact injDist_term_nonneg hN hθ hρ hinj b t G
      · exact le_rfl
  have hval : injWeight N θ ρ inj bot top * absMass (arriving N inj top N.root) P =
      ∑ G, if P G then
        injWeight N θ ρ inj bot top * kingmanAbsorption (arriving N inj top N.root) G else 0 := by
    unfold absMass
    rw [mul_sum]
    refine sum_congr rfl fun G _ => ?_
    split_ifs <;> simp
  rw [heq, hval]
  calc (∑ G, if P G then
        injWeight N θ ρ inj bot top * kingmanAbsorption (arriving N inj top N.root) G else 0)
      ≤ ∑ t : E → Finset (Finset X), ∑ G, if P G then
          injWeight N θ ρ inj bot t * kingmanAbsorption (arriving N inj t N.root) G else 0 :=
        single_le_sum (f := fun t => ∑ G, if P G then
          injWeight N θ ρ inj bot t * kingmanAbsorption (arriving N inj t N.root) G else 0)
          (fun t _ => hterm bot t) (mem_univ top)
    _ ≤ _ :=
        single_le_sum (f := fun b => ∑ t : E → Finset (Finset X), ∑ G, if P G then
          injWeight N θ ρ inj b t * kingmanAbsorption (arriving N inj t N.root) G else 0)
          (fun b _ => sum_nonneg fun t _ => hterm b t) (mem_univ bot)

omit [Fintype V] [Fintype X] in
/-- The part of a forest below its roots is the forest. -/
theorem forestBelow_roots [Fintype X] {F : Finset (Finset X)} : forestBelow F (roots F) = F := by
  ext A
  rw [mem_forestBelow]
  constructor
  · exact fun h => h.1
  · intro hA
    exact ⟨hA, exists_mem_roots_subset hA⟩

omit [Fintype V] in
/-- At a vertex with one parent arc, of inheritance one, at inheritance correlation `0`, the roots of
the forest arriving there all take that arc. -/
theorem allocationFactor_of_unique {v : V} {p : E} (hp : ∀ f, N.graph.target f = v ↔ f = p)
    (hγ : θ.inheritance p = 1) (F : Finset (Finset X)) (bot : E → Finset (Finset X))
    (hbot : bot p = F) : allocationFactor N θ 0 F v bot = 1 := by
  have hsub : ∀ e₁ e₂ : {e // N.graph.target e = v}, e₁ = e₂ := fun e₁ e₂ =>
    Subtype.ext (((hp e₁.1).1 e₁.2).trans ((hp e₂.1).1 e₂.2).symm)
  let p' : {e // N.graph.target e = v} := ⟨p, (hp p).2 rfl⟩
  let a₀ : {A // A ∈ roots F} → {e // N.graph.target e = v} := fun _ => p'
  unfold allocationFactor
  rw [sum_eq_single a₀ (fun a _ ha => absurd (funext fun r => hsub (a r) (a₀ r)) ha)
    (fun h => absurd (mem_univ a₀) h)]
  have hcond : ∀ e : {e // N.graph.target e = v},
      bot e.val = forestBelow F ((univ.filter fun r => a₀ r = e).image Subtype.val) := by
    intro e
    have he : e = p' := hsub e p'
    subst he
    have hfil : (univ.filter fun r : {A // A ∈ roots F} => a₀ r = p') = univ :=
      filter_true_of_mem fun _ _ => rfl
    have himg : (univ : Finset {A // A ∈ roots F}).image Subtype.val = roots F := by
      ext A
      simp
    rw [hfil, himg, forestBelow_roots]
    exact hbot
  simp only [hcond, implies_true, ite_true]
  rw [allocationWeight_rho_zero]
  exact prod_eq_one fun r _ => hγ

/-- **The weight of a history on a tree**: if every vertex other than the root has one parent arc,
every arc has inheritance one, and the forest at the bottom of each arc is the forest arriving at
its target, then at inheritance correlation `0` the weight of the history is the product of the
transition probabilities along the arcs. -/
theorem injWeight_tree (hN : N.IsPhylogenetic)
    (hpar : ∀ v, v ≠ N.root → ∃ p, ∀ f, N.graph.target f = v ↔ f = p)
    (hγ : ∀ e, θ.inheritance e = 1) (inj : V → Finset (Finset X))
    (bot top : E → Finset (Finset X))
    (hbot : ∀ e, bot e = arriving N inj top (N.graph.target e)) :
    injWeight N θ 0 inj bot top = ∏ e, kingmanTransition (θ.length e) (bot e) (top e) := by
  unfold injWeight vertexWeight
  rw [prod_mul_distrib]
  have h1 : ∏ v ∈ univ.erase N.root, allocationFactor N θ 0 (arriving N inj top v) v bot = 1 := by
    refine prod_eq_one fun v hv => ?_
    obtain ⟨p, hp⟩ := hpar v (ne_of_mem_erase hv)
    refine allocationFactor_of_unique hp (hγ p) _ bot ?_
    rw [hbot p, (hp p).2 rfl]
  rw [h1, one_mul]
  exact prod_fiberwise_of_maps_to (g := N.graph.target)
    (fun e _ => mem_erase.2 ⟨target_ne_root hN e, mem_univ _⟩) _

end History

end Indep

end Snaq
