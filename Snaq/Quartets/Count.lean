module

public import Snaq.Identifiability.Defs

/-! # The semi-directed 4-taxon networks with one hybridization (main text, "Quartet CF for a
4-taxon network under ILS")

The main text: "For `h = 1` there are 5 different semi-directed 4-taxon networks (up to tip
re-labelling)". A semi-directed network with one hybridization determines the number `k` of nodes
of its cycle and the number of taxa below its hybrid node; neither depends on the labels of the taxa
or on the placement of the root (`Phylogenetics.Net.Cycle.size` counts the nodes of the cycle of the
semi-directed network, `Phylogenetics.Net.Cycle.component 0` is the hybrid component). On four
taxa these pairs take six values (`Snaq.fourTaxon_cycleTypes`): `k = 4` (Network 3 of S1 Text),
`k = 3` with one or two taxa below the hybrid node (Networks 2 and 1), and `k = 2` with one, two or
three taxa below the hybrid node (Networks 5 and 4, and the 2-cycle on a pendant edge pointing
towards the other three taxa, which S1 Text does not list). There are at least six semi-directed
4-taxon networks with one hybridization (E2). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

local notation "PNet" => Phylogenetics.Net

/-- **E2: the types of the 4-taxon networks with one hybridization** (`snaq:five4`). The pairs
(number of nodes of the cycle, number of taxa below the hybrid node) of the 4-taxon networks under
A1 with one hybridization and a cycle of at least two nodes are the six pairs
`(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)`. -/
theorem fourTaxon_cycleTypes :
    {p : ℕ × ℕ | ∃ (N : PNet (Fin 4)) (Ω : N.Cycle), A1 N ∧ OneHybridization N Ω ∧
      N.taxa = univ ∧ 2 ≤ Ω.size ∧ (Ω.size, #(Ω.component 0)) = p} =
      {(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)} := by
  sorry

end Snaq
