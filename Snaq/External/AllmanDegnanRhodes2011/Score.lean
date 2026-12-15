module

public import Phylogenetics.NMSC.Level1.Arms
public import Phylogenetics.NMSC.Level1.Context

/-! # Quartet CFs as expected scores, on network terms

The computation of the paper's quartet CFs of networks: before three of the four sampled lineages
are together, only two can coalesce, along a path of length `t` with probability `1 - e^{-t}`; once
three are together and uncoalesced, the coalescent treats them alike and each of the three quartets
has probability `1/3` (`Phylogenetics.NiceKernel.score`).

* `quartetCF_eq_escore'`: the quartet CF of four taxa `a, b, c, e` is the expected score
  (`Phylogenetics.expectedScore`) of the forest of gene lineages at the root of any subnetwork `C`
  below which at least three of the four taxa lie. The rest of the network acts on that forest by a
  kernel that treats the uncoalesced lineages alike (`Phylogenetics.NiceKernel`). This is
  `Phylogenetics.quartetCF_eq_sum_subnet` (lean4-phylogenetics,
  `Phylogenetics/NMSC/Level1/Context.lean`) for the taxa listed. -/

@[expose] public noncomputable section

namespace External.AllmanDegnanRhodes2011

open Phylogenetics Finset Matrix

universe u

@[deprecated (since := "2026-12-14")] alias escore := expectedScore

/-- **Quartet CFs from any subnetwork.** If at least three of the four sampled taxa lie below the
root of the subnetwork `C` of `N`, the quartet CF is the expected score of the forest of gene
lineages at the root of `C`. -/
@[deprecated "Use `Phylogenetics.quartetCF_eq_sum_subnet`, where `C` is implicit"
  (since := "2026-12-14")]
theorem quartetCF_eq_escore {X : Type u} [DecidableEq X] (N : Net X) (hN : N.leaves.Nodup)
    (C : Net X) (hCmem : C ∈ N.subnets) (s : Fin 4 → X) (hsN : ∀ l, s l ∈ N.taxa)
    (h3 : 3 ≤ #(univ.filter fun l => s l ∈ C.taxa)) :
    N.quartetCF (s 0) (s 1) (s 2) (s 3) = expectedScore (C.forestDist s) :=
  quartetCF_eq_sum_subnet N hN hCmem s hsN h3

/-- `Phylogenetics.quartetCF_eq_sum_subnet` for the taxa `a, b, c, e`. -/
theorem quartetCF_eq_escore' {X : Type u} [DecidableEq X] (N : Net X) (hN : N.leaves.Nodup)
    (C : Net X) (hCmem : C ∈ N.subnets) (a b c e : X)
    (hsN : ∀ l, ![a, b, c, e] l ∈ N.taxa)
    (h3 : 3 ≤ #(univ.filter fun l => ![a, b, c, e] l ∈ C.taxa)) :
    N.quartetCF a b c e = expectedScore (C.forestDist ![a, b, c, e]) :=
  quartetCF_eq_sum_subnet N hN hCmem ![a, b, c, e] hsN h3

end External.AllmanDegnanRhodes2011
