module

public import Phylogenetics.NMSC.Level1.Context
import all Phylogenetics.NMSC.Level1.Context

/-! # The argument of Allman, Degnan and Rhodes for quartet probabilities, on network terms

Allman, Degnan and Rhodes (2011, Section 4.1) compute the probability of an unrooted quartet gene
tree by following pairs of lineages: before three of the four lineages are together, only two can
coalesce, along a path of length `t` with probability `1 - e^{-t}`; once three are together and
uncoalesced, the coalescent treats them alike and each of the three quartets has probability `1/3`.

This module states that argument for the network multispecies coalescent on the terms
`Phylogenetics.Net` of `lean4-phylogenetics`:

* `quartetCF_eq_escore`: the quartet CF of four taxa is the expected score
  (`Phylogenetics.quartetScore`) of the forest of gene lineages at the root of any subnetwork `C`
  below which at least three of the four taxa lie. The rest of the network acts on that forest by a
  kernel that treats the uncoalesced lineages alike (`Phylogenetics.NiceKernel`).

The library proves this for `C` the top node of a cycle (`Phylogenetics.quartetCF_eq_sum_top`);
the proof is the same for every subnetwork.

The proof of `quartetCF_eq_escore` is adapted from that of `Phylogenetics.quartetCF_eq_sum_top`
(lean4-phylogenetics, `Phylogenetics/NMSC/Level1/Context.lean`, commit `4daee15`, Apache-2.0),
and uses that module's private lemmas through `import all`. -/

@[expose] public noncomputable section

namespace External.AllmanDegnanRhodes2011

open Phylogenetics Finset Matrix

universe u

/-- The expected score of a distribution `μ` of forests of the four lineages `0, 1, 2, 3`: the
probability of the split `{0, 1} | {2, 3}` when every forest with at least three lineages is
completed by a kernel that treats its uncoalesced lineages alike. -/
def escore (μ : Finset (Finset (Fin 4)) → ℝ) : ℝ := ∑ F, μ F * quartetScore F

/-- **Quartet CFs from any subnetwork.** If at least three of the four sampled taxa lie below the
root of the subnetwork `C` of `N`, the quartet CF is the expected score of the forest of gene
lineages at the root of `C`. -/
theorem quartetCF_eq_escore {X : Type u} [DecidableEq X] (N : Net X) (hN : N.leaves.Nodup)
    (C : Net X) (hCmem : C ∈ N.subnets) (s : Fin 4 → X) (hsN : ∀ l, s l ∈ N.taxa)
    (h3 : 3 ≤ #(univ.filter fun l => s l ∈ C.taxa)) :
    N.quartetCF (s 0) (s 1) (s 2) (s 3) = escore (C.forestDist s) := by
  unfold escore
  -- the context `K` of `C` in `N`, and its kernel `M`
  obtain ⟨K, hK, hNK⟩ := ns_net_context C N hCmem
  obtain ⟨hKnd, hCnd, hKC⟩ := ns_context_nodup hN hK hNK
  obtain ⟨M, hM⟩ := ns_net_linear (sampledInput s) K (List.count_eq_one_of_mem hKnd hK)
  have hMF : ∀ F G, M F G =
      K.forestDistOf (fun o => o.elim (Pi.single F 1) (sampledInput s)) G := by
    intro F G
    rw [hM]
    simp
  set S := univ.filter fun l => some (s l) ∈ K.leaves with hS
  have hniceK : NiceKernel S M := ns_context_nice K hKnd hK s M hMF
  set P : Matrix (Finset (Finset (Fin 4))) (Finset (Finset (Fin 4))) ℝ :=
    M * kingmanAbsorption with hP
  have hnice : NiceKernel S P := by
    have := hniceK.mul niceKernel_kingmanAbsorption (disjoint_empty_right _)
    rwa [union_empty] at this
  -- the forest at the root of `N`
  have htop : N.forestDist s = C.forestDist s ᵥ* M := by
    rw [Net.forestDist_eq, Net.forestDist_eq, hNK, Net.forestDistOf_bind, ← hM]
    congr 1
    funext o
    cases o <;> rfl
  -- the forests at the top of `C`: at least three lineages, the others are added by `M`
  have hsupp : ∀ F, C.forestDist s F ≠ 0 → IsGoodForest F ∧ Disjoint (lineages F) S ∧
      3 ≤ #(lineages F) ∧ lineages F ∪ S = univ := by
    intro F hF
    rw [Net.forestDist_eq] at hF
    obtain ⟨hFg, -, hFl⟩ := Net.forestDistOf_single_support C hCnd (sampledAt s)
      (fun x _ => isGoodForest_singletons _) (fun x _ y _ hxy => by
        rw [ns_lineages_sampledAt, ns_lineages_sampledAt]
        exact disjoint_filter.2 fun l _ h1 h2 => hxy (h1.symm.trans h2)) hF
    have hlin : lineages F = univ.filter fun l => s l ∈ C.taxa := by
      rw [hFl]
      ext l
      simp [ns_lineages_sampledAt, Net.taxa]
    refine ⟨hFg, ?_, by rwa [hlin], ?_⟩
    · rw [hlin, hS]
      exact disjoint_filter.2 fun l _ hl hlK => hKC _ hlK (by simpa [Net.taxa] using hl)
    · rw [hlin, hS, ← filter_or]
      refine eq_univ_of_forall fun l => mem_filter.2 ⟨mem_univ _, ?_⟩
      have hl := hsN l
      simp only [Net.taxa, List.mem_toFinset] at hl ⊢
      exact ns_context_cover hNK hl
  -- the gene trees: complete good trees on the four lineages
  have hfinal : ∀ F G, IsGoodForest F → Disjoint (lineages F) S →
      lineages F ∪ S = univ → P F G ≠ 0 →
        IsGoodForest G ∧ (univ : Finset (Fin 4)) ∈ G := by
    intro F G hFg hFS hFu hG
    rw [hP, Matrix.mul_apply] at hG
    obtain ⟨H, -, hH⟩ := Finset.exists_ne_zero_of_sum_ne_zero hG
    obtain ⟨hHg, -, hHl⟩ := hniceK.support F hFg hFS H (left_ne_zero_of_mul hH)
    obtain ⟨hGg, -, hGl, hroot⟩ := kingmanAbsorption_support_good hHg (right_ne_zero_of_mul hH)
    rw [hFu] at hHl
    have hHne : H.Nonempty := by
      rw [ne_empty_iff_nonempty.symm]
      rintro rfl
      rw [lineages_empty] at hHl
      exact Finset.univ_nonempty.ne_empty hHl.symm
    refine ⟨hGg, ?_⟩
    have := lineages_mem_of_card_roots_eq_one (hroot hHne)
    rwa [hGl, hHl] at this
  -- the quartet CF
  have hvec : ![s 0, s 1, s 2, s 3] = s := by
    funext i
    fin_cases i <;> rfl
  have hterm : ∀ G, (if ({0, 1} : Finset (Fin 4)) ∈ unroot G then
      (C.forestDist s ᵥ* P) G else 0) =
        ∑ F, C.forestDist s F * (P F G *
          if ({0, 1} : Finset (Fin 4)) ∈ unroot G then 1 else 0) := by
    intro G
    rw [← mul_boole]
    simp only [vecMul, dotProduct, Finset.sum_mul, mul_assoc]
  unfold Net.quartetCF Net.geneTreeDist
  rw [hvec, htop, vecMul_vecMul, ← hP, Finset.sum_congr rfl fun G _ => hterm G, Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [← Finset.mul_sum]
  by_cases hF : C.forestDist s F = 0
  · rw [hF, zero_mul, zero_mul]
  obtain ⟨hFg, hFS, hF3, hFu⟩ := hsupp F hF
  rw [← hnice.score hFg hFS hF3]
  congr 1
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases hG : P F G = 0
  · rw [hG, zero_mul, zero_mul]
  obtain ⟨hGg, hGu⟩ := hfinal F G hFg hFS hFu hG
  rw [quartetScore_eq_of_univ_mem hGg hGu]

/-- `quartetCF_eq_escore` for the taxa `a, b, c, e`. -/
theorem quartetCF_eq_escore' {X : Type u} [DecidableEq X] (N : Net X) (hN : N.leaves.Nodup)
    (C : Net X) (hCmem : C ∈ N.subnets) (a b c e : X)
    (hsN : ∀ l, ![a, b, c, e] l ∈ N.taxa)
    (h3 : 3 ≤ #(univ.filter fun l => ![a, b, c, e] l ∈ C.taxa)) :
    N.quartetCF a b c e = escore (C.forestDist ![a, b, c, e]) :=
  quartetCF_eq_escore N hN C hCmem ![a, b, c, e] hsN h3

end External.AllmanDegnanRhodes2011
