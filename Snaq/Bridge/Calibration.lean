module

public import Snaq.Components.Root
public import Snaq.Quartets.QuartetTree
import Phylogenetics.NMSC.Level1.Context

/-! # The separation of two taxa of the component of the root, for a cherry

`Snaq.rootPairSep N C w w'` reads the separation of two taxa `w, w'` of the part of `N` above its
subnetwork `C` from the quartet CF that their lineages and two lineages arriving apart at the top of
`C` give in the context of `C`. For a network whose root has a cherry on `w, w'` at the end of an
edge `b` and `C` at the end of an edge `c`, the context is the quartet tree `ww'|∙∙` with internal
edge `b + c`, and the separation is `e^{-(b + c)}` (`Snaq.rootPairSep_cherry`): the probability that
two lineages do not coalesce along the path from the top of `C` to the node of the cherry. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix Real

local notation "PNet" => Phylogenetics.Net

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
/-- A network is not its own child. -/
theorem tree_ne_right (ℓ₁ ℓ₂ : ℝ) (M C : PNet X) : Phylogenetics.Net.tree ℓ₁ M ℓ₂ C ≠ C := by
  intro h
  have := congrArg sizeOf h
  simp only [Phylogenetics.Net.tree.sizeOf_spec] at this
  omega

/-- **The separation of the two taxa of a cherry at the root, seen from the other child of the
root**: `e^{-(b + c)}`, for the edges `b` to the cherry and `c` to `C`. -/
theorem rootPairSep_cherry (p p' b c : ℝ) (C : PNet X) {a a' : X}
    (hN : (Phylogenetics.Net.tree b (.tree p (.leaf a) p' (.leaf a')) c C).leaves.Nodup) :
    rootPairSep (.tree b (.tree p (.leaf a) p' (.leaf a')) c C) C a a' = exp (-(b + c)) := by
  have hne : a ≠ a' := by rintro rfl; simp [Phylogenetics.Net.leaves] at hN
  have hC1 : Phylogenetics.Net.tree p (.leaf a) p' (.leaf a') ≠ C := by
    rintro rfl; simp [Phylogenetics.Net.leaves] at hN
  have hC2 : Phylogenetics.Net.leaf a ≠ C := by rintro rfl; simp [Phylogenetics.Net.leaves] at hN
  have hC3 : Phylogenetics.Net.leaf a' ≠ C := by rintro rfl; simp [Phylogenetics.Net.leaves] at hN
  have hCC : Net.punch C C = .leaf none := by cases C <;> simp [Net.punch]
  set K : PNet (Option X) :=
    .tree b (.tree p (.leaf (some a)) p' (.leaf (some a'))) c (.leaf none) with hK
  have hpunch : Net.punch C (.tree b (.tree p (.leaf a) p' (.leaf a')) c C) = K := by
    simp only [Net.punch, tree_ne_right, hC1, hC2, hC3, hCC, ↓reduceIte]
    exact hK.symm
  -- the context, with the leaf `none` replaced by a cherry of pendant edges `0`
  set f : Option X → PNet (Fin 4) := fun o =>
    o.elim (.tree 0 (.leaf 2) 0 (.leaf 3)) fun z => if z = a then .leaf 0 else .leaf 1 with hf
  have hbind : K.bind f = (quartetTree .internal b (b + c) ![p, p', 0, 0]).toPhylo := by
    simp [hK, hf, quartetTree, Net.toPhylo, Phylogenetics.Net.bind, Ne.symm hne]
  have hctx : K.forestDistOf (rootInput a a') =
      (quartetTree .internal b (b + c) ![p, p', 0, 0]).toPhylo.forestDist ![0, 1, 2, 3] := by
    rw [← hbind, Phylogenetics.Net.forestDist_eq, Phylogenetics.Net.forestDistOf_bind]
    refine Net.forestDistOf_congr K fun o ho => ?_
    simp [hK, Phylogenetics.Net.leaves] at ho
    rw [rootInput_eq]
    rcases ho with rfl | rfl | rfl
    · simp only [hf, Option.elim, ite_true, Phylogenetics.Net.forestDistOf, sampledInput]
      congr 1
      ext F
      simp only [rootForest, hne, ite_true, ite_false, Finset.union_empty, Finset.image_singleton,
        Finset.mem_singleton, Phylogenetics.sampledAt, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro rfl; exact ⟨0, rfl, rfl⟩
      · rintro ⟨l, hl, rfl⟩; fin_cases l <;> simp_all
    · simp only [hf, Option.elim, Ne.symm hne, ite_false, Phylogenetics.Net.forestDistOf,
        sampledInput]
      congr 1
      ext F
      simp only [rootForest, Ne.symm hne, ite_true, ite_false, Finset.empty_union,
        Finset.image_singleton, Finset.mem_singleton, Phylogenetics.sampledAt, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro rfl; exact ⟨1, rfl, rfl⟩
      · rintro ⟨l, hl, rfl⟩; fin_cases l <;> simp_all
    · simp only [hf, Option.elim, Phylogenetics.Net.forestDistOf, sampledInput,
        kingmanTransition_zero, Matrix.vecMul_one, Phylogenetics.forestUnion_single_single]
      congr 1
  have hq := (quartetTree_quartetCF_all .internal b (b + c) ![p, p', 0, 0]).1
  rw [Net.quartetCF_toPhylo] at hq
  unfold rootPairSep
  rw [hpunch, hctx]
  change 3 / 2 *
    (1 - (quartetTree .internal b (b + c) ![p, p', 0, 0]).toPhylo.quartetCF 0 1 2 3) = _
  rw [hq]
  ring

end Snaq
