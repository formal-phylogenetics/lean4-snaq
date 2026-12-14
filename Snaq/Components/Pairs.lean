module

public import Snaq.Components.Defs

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
holds for all real parameters. -/
theorem quartetCF_eq_pairCycleCF (N : PNet X) (hN : N.leaves.Nodup) (Ω : N.Cycle)
    (x : Fin 4 → X) (hx : Function.Injective x) (pos : Fin 4 → ℕ)
    (hpos : ∀ l, pos l < Ω.size) (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) (π : ℕ → ℝ)
    (hπ : ∀ l l', l < l' → pos l = pos l' → π (pos l) = cyclePairSep Ω (pos l) (x l) (x l')) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = pairCycleCF Ω.size Ω.γ Ω.edgeLen π pos := by
  sorry

/-- **Three taxa in a subnetwork carry no information on the rest** (`snaq:idnReduce`; S1 Text,
§2.2). If at least three of the four taxa lie in a subnetwork `C` of `N`, their quartet CF is the
expected score (`Phylogenetics.quartetScore`) of the forest at the root of `C`: it depends on `C`
alone, not on the cycle that `C` hangs from or on anything else outside `C`. -/
theorem quartetCF_eq_sum_subnet (N : PNet X) (hN : N.leaves.Nodup) (C : PNet X)
    (hC : C ∈ N.subnets) (x : Fin 4 → X) (hxN : ∀ l, x l ∈ N.taxa)
    (h3 : 3 ≤ #(univ.filter fun l => x l ∈ C.taxa)) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = ∑ F, C.forestDist x F * quartetScore F := by
  sorry

/-- **Three taxa above a subnetwork** (`snaq:idnReduce`; S1 Text, §2.2). If at most one of the four
taxa lies in the subnetwork `C` of `N`, their quartet CF is that of the network in which `C` is
replaced by a single leaf, labelled by that taxon if there is one: what lies below `C` does not
affect it. -/
theorem quartetCF_eq_punch_leaf (N : PNet X) (hN : N.leaves.Nodup) (C : PNet X)
    (hC : C ∈ N.subnets) (x : Fin 4 → X) (hx : Function.Injective x) (y : X)
    (hy : ∀ l, x l ∈ C.taxa → x l = y) (hyN : y ∉ N.taxa ∨ y ∈ C.taxa) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) =
      ((Net.punch C N).bind fun o => o.elim (.leaf y) .leaf).quartetCF (x 0) (x 1) (x 2) (x 3) := by
  sorry

end Snaq
