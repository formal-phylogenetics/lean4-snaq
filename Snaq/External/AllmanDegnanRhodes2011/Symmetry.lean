module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Phylogenetics.NMSC.Level1.Displays

/-! # Relabelling the taxa, and the symmetries of a quartet CF

* `relabel σ N`: the network `N` with the leaf `x` relabelled `σ x`; for injective `σ` its quartet
  CFs are those of `N` at the relabelled taxa (`quartetCF_relabel`).
* The quartet CF `CF(ab|ce)` depends only on the split `{a, b} | {c, e}`: `quartetCF_swap_left`,
  `quartetCF_swap_right`, `quartetCF_swap_pairs`. They follow from the form of the CF as the
  probability that the gene tree on all the taxa displays the quartet
  (`Phylogenetics.quartetCF_eq_displays`). -/

@[expose] public noncomputable section

namespace External.AllmanDegnanRhodes2011

open Phylogenetics Finset

universe u v

variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]

/-- The network `N` with the leaf labelled `x` relabelled `σ x`. -/
def relabel (σ : X → Y) (N : Net X) : Net Y := N.bind fun x => .leaf (σ x)

theorem forestDist_relabel {L : Type*} [Fintype L] [DecidableEq L] (σ : X → Y)
    (hσ : Function.Injective σ) (s : L → X) (N : Net X) :
    (relabel σ N).forestDist (σ ∘ s) = N.forestDist s := by
  rw [Net.forestDist_eq, Net.forestDist_eq, relabel, Net.forestDistOf_bind]
  congr 1
  funext x
  simp only [Net.forestDistOf, sampledInput, sampledAt, Function.comp_apply, hσ.eq_iff]

/-- **Relabelling the taxa.** -/
theorem quartetCF_relabel (σ : X → Y) (hσ : Function.Injective σ) (N : Net X) (a b c e : X) :
    (relabel σ N).quartetCF (σ a) (σ b) (σ c) (σ e) = N.quartetCF a b c e := by
  have h : ![σ a, σ b, σ c, σ e] = σ ∘ ![a, b, c, e] := by
    funext i
    fin_cases i <;> rfl
  simp only [Net.quartetCF, Net.geneTreeDist, h, forestDist_relabel σ hσ]

section Split

variable [Fintype X] (N : Net X) (hN : N.leaves.Nodup) {a b c e : X} (hab : a ≠ b) (hac : a ≠ c)
  (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)

include hN hab hac hae hbc hbe hce

theorem quartetCF_swap_left : N.quartetCF a b c e = N.quartetCF b a c e := by
  rw [quartetCF_eq_displays N hN hab hac hae hbc hbe hce,
    quartetCF_eq_displays N hN hab.symm hbc hbe hac hae hce]
  refine Finset.sum_congr rfl fun G _ => ?_
  have : geneTreeDisplays G a b c e = geneTreeDisplays G b a c e := by
    simp only [geneTreeDisplays, decide_eq_decide]
    refine exists_congr fun C => and_congr_right fun _ => ?_
    tauto
  rw [this]

theorem quartetCF_swap_right : N.quartetCF a b c e = N.quartetCF a b e c := by
  rw [quartetCF_eq_displays N hN hab hac hae hbc hbe hce,
    quartetCF_eq_displays N hN hab hae hac hbe hbc hce.symm]
  refine Finset.sum_congr rfl fun G _ => ?_
  have : geneTreeDisplays G a b c e = geneTreeDisplays G a b e c := by
    simp only [geneTreeDisplays, decide_eq_decide]
    refine exists_congr fun C => and_congr_right fun _ => ?_
    tauto
  rw [this]

theorem quartetCF_swap_pairs : N.quartetCF a b c e = N.quartetCF c e a b := by
  rw [quartetCF_eq_displays N hN hab hac hae hbc hbe hce,
    quartetCF_eq_displays N hN hce hac.symm hbc.symm hae.symm hbe.symm hab]
  refine Finset.sum_congr rfl fun G _ => ?_
  have : geneTreeDisplays G a b c e = geneTreeDisplays G c e a b := by
    simp only [geneTreeDisplays, decide_eq_decide]
    refine exists_congr fun C => and_congr_right fun _ => ?_
    tauto
  rw [this]

end Split

end External.AllmanDegnanRhodes2011
