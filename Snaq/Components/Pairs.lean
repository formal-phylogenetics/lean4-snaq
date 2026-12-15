module

public import Snaq.Components.Defs
public import Snaq.Components.Context
public import Snaq.Components.Root
import Phylogenetics.NMSC.Level1.Context
import Phylogenetics.NMSC.Level1.Cycle

/-! # The quartet CFs of a cycle's components, with up to two taxa per component

The quartet CF of four taxa of a level-1 network, taken from the components of a cycle `Ω`, at
most two from each, is `Snaq.pairCycleCF` (`Snaq.quartetCF_eq_pairCycleCF`): a function of the
inheritance probability and the edge lengths of `Ω` and, for each component holding two of the
taxa, of the probability that their lineages reach the cycle apart (`Snaq.cyclePairSep`). It
holds for every rooted network, wherever its root is: in particular the CFs depend on the rooting
only through these quantities. With one taxon per component it is `Phylogenetics.nmsc_quartetCF`
(Baños 2019).

S1 Text, §2.2: "the CFs resulting from choosing three taxa from one subtree and one taxon from
another subtree yield no information about the hybridization event of interest"
(`snaq:idnReduce`). If three of the four taxa lie in a subnetwork `C` of `N` (a subnetwork attached
to the cycle, or any other), the CF is the expected score of the forest at the root of `C`, which
depends on `C` alone (`Snaq.quartetCF_eq_sum_subnet`); if three lie in the component of the root,
above the cycle's top node, the CF is that of the network in which the top node's subnetwork is
replaced by the fourth taxon (`Snaq.quartetCF_eq_punch_leaf`). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

universe u

local notation "PNet" => Phylogenetics.Net

variable {X : Type u} [DecidableEq X]

/-- **The quartet CFs of the components of a cycle, at most two taxa per component**
(`snaq:idnReduce`; S1 Text, §2.2 and §3.2). Let `Ω` be a cycle of a network `N` with distinct leaf
labels, of size `d`, and `x` four distinct taxa, `x l` in the component at position `pos l`, at
most two per component. If `π i` is the separation of the two taxa of each component that holds
two (`Snaq.cyclePairSep`), then `CF(x₀ x₁ | x₂ x₃) = pairCycleCF d γ w π pos`, with the
inheritance probability `γ = Ω.γ` and the edge lengths `w = Ω.edgeLen` of the cycle. The identity
holds for all real parameters.

Departure from the paper: S1 Text removes the hybridizations of a subnetwork that holds two of the
taxa as cycles of type 1 (Subnetworks 1, 2 and 4), with a transformed length of the edge to the
subnetwork. For the component of the root no transformed length `≥ 0` exists
(`Snaq.rootPairSep_gt_one`), so that step fails there; the formalization replaces every subnetwork,
the root's component included, by the separation of its pair. -/
theorem quartetCF_eq_pairCycleCF (N : PNet X) (hN : N.leaves.Nodup) (Ω : N.Cycle)
    (x : Fin 4 → X) (hx : Function.Injective x) (pos : Fin 4 → ℕ)
    (hpos : ∀ l, pos l < Ω.size) (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) (π : ℕ → ℝ)
    (hπ : ∀ l l', l < l' → pos l = pos l' → π (pos l) = cyclePairSep Ω (pos l) (x l) (x l')) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = pairCycleCF Ω.size Ω.γ Ω.edgeLen π pos := by
  classical
  set r := Ω.side₁.nodes.length + 1 with hr
  have hsN : ∀ l, x l ∈ N.taxa := fun l => Net.Cycle.component_subset Ω _ (hmem l)
  have hcomp : ∀ l h, x l ∈ Ω.component h ↔ pos l = h := fun l h =>
    ⟨fun hm => by
      by_contra hne
      exact disjoint_left.1 (Net.Cycle.component_disjoint Ω hN hne) (hmem l) hm,
     fun he => he ▸ hmem l⟩
  -- the taxa outside the top of the cycle are those of the component of the root
  have hout : ∀ l, x l ∉ Ω.top.taxa ↔ (Ω.top ≠ N ∧ pos l = r) := by
    intro l
    constructor
    · intro h
      by_contra hc
      exact h (Net.Cycle.component_subset_top Ω (by tauto) (hmem l))
    · rintro ⟨h1, h2⟩
      have := hmem l
      rw [h2, Net.Cycle.component_root Ω h1] at this
      exact (mem_sdiff.1 this).2
  by_cases hB : Ω.top ≠ N ∧ #(univ.filter fun l => pos l = r) = 2
  · -- two taxa in the component of the root
    obtain ⟨u, u', huu, hat⟩ := exists_lt_of_card_eq_two hB.2
    have hpu : ∀ l, pos l = r ↔ (l = u ∨ l = u') := fun l => by
      have : l ∈ (univ.filter fun l => pos l = r) ↔ l ∈ ({u, u'} : Finset (Fin 4)) := by rw [hat]
      simpa using this
    have hout' : ∀ l, x l ∉ Ω.top.taxa ↔ (l = u ∨ l = u') := fun l => by
      rw [hout, ← hpu]
      exact ⟨fun h => h.2, fun h => ⟨hB.1, h⟩⟩
    rw [quartetCF_eq_root_pair N hN Ω.top Ω.mem x hx hsN huu.ne hout']
    have hcore := sum_top_eq_pairCycleCF Ω hN x pos hpos hmem htwo (Function.update π r 1)
      (fun l l' hll hpp hr' => by
        have hne : pos l ≠ r := hr'.resolve_left hB.1
        rw [Function.update_of_ne hne]
        exact hπ l l' hll hpp)
      (fun _ _ => Function.update_self _ _ _)
    have hR : posForest pos r = apartF u u' := by
      unfold posForest
      rw [hat]
    rw [ite_eq_right hB.1, hR] at hcore
    rw [hcore, pairCycleCF_update Ω.size Ω.γ Ω.edgeLen π pos r hB.2, hat]
    have hρ : π r = rootPairSep N Ω.top (x u) (x u') := by
      have h1 := hπ u u' huu (((hpu u).2 (Or.inl rfl)).trans ((hpu u').2 (Or.inr rfl)).symm)
      rw [(hpu u).2 (Or.inl rfl)] at h1
      rw [h1]
      unfold cyclePairSep
      rw [cyclePendants_root Ω hB.1]
    rw [hρ]
  · -- at most one taxon in the component of the root: three below the top node
    have hle1 : Ω.top = N ∨ #(univ.filter fun l => pos l = r) ≤ 1 := by
      by_cases ht : Ω.top = N
      · exact Or.inl ht
      · refine Or.inr ?_
        have := htwo r
        have : #(univ.filter fun l => pos l = r) ≠ 2 := fun h => hB ⟨ht, h⟩
        omega
    have h3 : 3 ≤ #(univ.filter fun l => x l ∈ Ω.top.taxa) := by
      have hnot : #(univ.filter fun l => ¬ x l ∈ Ω.top.taxa) ≤ 1 := by
        rcases hle1 with ht | h1
        · have h0 : (univ.filter fun l => ¬ x l ∈ Ω.top.taxa) = ∅ :=
            filter_false_of_mem fun l _ h => ((hout l).1 h).1 ht
          rw [h0, card_empty]
          exact zero_le_one
        · refine (card_le_card fun l hl => ?_).trans h1
          simp only [mem_filter, mem_univ, true_and, hout] at hl ⊢
          exact hl.2
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4)))
        (fun l => x l ∈ Ω.top.taxa)
      rw [card_univ, Fintype.card_fin] at this
      omega
    rw [quartetCF_eq_sum_top N hN Ω x hsN h3]
    have hcore := sum_top_eq_pairCycleCF Ω hN x pos hpos hmem htwo π
      (fun l l' hll hpp _ => hπ l l' hll hpp) (fun h1 h2 => absurd ⟨h1, h2⟩ hB)
    rw [← hcore, sum_forestUnion_single]
    refine Finset.sum_congr rfl fun F _ => ?_
    congr 1
    split_ifs
    · rw [union_empty]
    · exact (quartetScore_union_sing fun D hD => by
        obtain ⟨l, -, rfl⟩ := mem_image.1 hD
        exact card_singleton l).symm

/-- **Three taxa in a subnetwork carry no information on the rest** (`snaq:idnReduce`; S1 Text,
§2.2). If at least three of the four taxa lie in a subnetwork `C` of `N`, their quartet CF is the
expected score (`Phylogenetics.quartetScore`) of the forest at the root of `C`: it depends on `C`
alone, not on the cycle that `C` hangs from or on anything else outside `C`. -/
theorem quartetCF_eq_sum_subnet (N : PNet X) (hN : N.leaves.Nodup) (C : PNet X)
    (hC : C ∈ N.subnets) (x : Fin 4 → X) (hxN : ∀ l, x l ∈ N.taxa)
    (h3 : 3 ≤ #(univ.filter fun l => x l ∈ C.taxa)) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = ∑ F, C.forestDist x F * quartetScore F :=
  Phylogenetics.quartetCF_eq_sum_subnet N hN hC x hxN h3

/-- **Three taxa above a subnetwork** (`snaq:idnReduce`; S1 Text, §2.2). If at most one of four taxa
of `N` lies in the subnetwork `C` of `N`, their quartet CF is that of the network in which `C` is
replaced by a single leaf, labelled by that taxon if there is one: what lies below `C` does not
affect it. -/
theorem quartetCF_eq_punch_leaf (N : PNet X) (C : PNet X) (x : Fin 4 → X)
    (hx : Function.Injective x) (hxN : ∀ l, x l ∈ N.taxa) (y : X)
    (hy : ∀ l, x l ∈ C.taxa → x l = y) (hyN : y ∉ N.taxa ∨ y ∈ C.taxa) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) =
      ((Net.punch C N).bind fun o => o.elim (.leaf y) .leaf).quartetCF (x 0) (x 1) (x 2) (x 3) :=
  quartetCF_eq_punch_leaf_of_mem N C x hx hxN y hy hyN

end Snaq
