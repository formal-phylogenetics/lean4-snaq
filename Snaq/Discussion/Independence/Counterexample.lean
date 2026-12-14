module

public import Snaq.Discussion.Independence.Defs
public import Phylogenetics.Network.Quartets

/-! # Quartets from two 4-taxon sets: the reading with the internal edges of the 4-taxon networks

The Discussion's hypothesis read as "no arc of the network lies on an internal edge of both induced
semidirected 4-taxon networks" (`IsQuarnetInternalArc`) does not give independence. On the binary
tree `indepCxNetwork`, with root children `L = ((a, e), (b, c))` and `R = ((d, f), (g, i))`, the sets
`{a, b, c, d}` and `{e, f, g, i}` are disjoint, and the internal edge of the first induced quartet
tree is the arc `L → (b, c)`, that of the second the arc `R → (g, i)`. The lineages of `a` and `e`
coalesce on the long arc `L → (a, e)`, which is pendant in both 4-taxon networks, those of `d` and `f`
on the long arc `R → (d, f)`, and a single coalescence of the two merged lineages then decides both
quartets. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

section Counterexample

/-- The tree of the counterexample, on the taxa `a, b, c, d, e, f, g, i` (`0, …, 7`): the root has
the children `L = ((a, e), (b, c))` and `R = ((d, f), (g, i))`. The vertices are the taxa `0, …, 7`,
the cherries `(a, e) = 8`, `(b, c) = 9`, `(d, f) = 10`, `(g, i) = 11`, then `L = 12`, `R = 13` and
the root `14`. The arcs are, in order: `14 → 12`, `14 → 13`, `12 → 8`, `12 → 9`, `13 → 10`,
`13 → 11`, and the arcs into the taxa `a, e, b, c, d, f, g, i`. -/
def indepCxNetwork : RootedNetwork (Fin 15) (Fin 14) (Fin 8) where
  graph :=
    { source := ![14, 14, 12, 12, 13, 13, 8, 8, 9, 9, 10, 10, 11, 11]
      target := ![12, 13, 8, 9, 10, 11, 0, 4, 1, 2, 3, 5, 6, 7] }
  root := 14
  leaf x := Fin.castLE (by norm_num) x

/-- The parameters of the counterexample: the arcs `L → (a, e)` and `R → (d, f)` above two cherries
have length `5`, the arcs into the taxa length `1`, and the other arcs length `1/100`. All arcs are
tree arcs. -/
def indepCxMetric : RootedNetwork.MetricData (Fin 14) where
  length := ![1 / 100, 1 / 100, 5, 1 / 100, 5, 1 / 100, 1, 1, 1, 1, 1, 1, 1, 1]
  inheritance _ := 1

/-- The quartet tree `ad|bc` of the counterexample. -/
def indepCxQ₁ : QuartetTree (Fin 8) := quartetTree 0 3 1 2 (by decide)

/-- The quartet tree `ef|gi` of the counterexample. -/
def indepCxQ₂ : QuartetTree (Fin 8) := quartetTree 4 5 6 7 (by decide)

/-- **The reading of `snaq:indep` with the internal edges of the 4-taxon networks fails**: on the
binary tree `indepCxNetwork` with the parameters `indepCxMetric`, the taxa of `ad|bc` and of
`ef|gi` are disjoint and no arc lies on an internal edge of both induced 4-taxon networks (the
internal edge of the first is the arc `L → (b, c)`, that of the second the arc `R → (g, i)`), but the
gene tree does not display `ad|bc` independently of `ef|gi`. Numerically, the probability of both is
about `0.164`, and each concordance factor is about `0.340`. -/
theorem quarnet_reading_fails :
    ∃ (hN : indepCxNetwork.IsPhylogenetic) (h₁ : (indepCxQ₁.taxa : Set (Fin 8)).Nontrivial)
      (h₂ : (indepCxQ₂.taxa : Set (Fin 8)).Nontrivial),
      indepCxNetwork.IsBinary ∧ indepCxNetwork.IsLevelOne ∧
      indepCxNetwork.IsMetric indepCxMetric ∧ indepCxQ₁.taxa ∩ indepCxQ₂.taxa = ∅ ∧
      (∀ e, ¬ (IsQuarnetInternalArc indepCxNetwork hN _ h₁ e ∧
        IsQuarnetInternalArc indepCxNetwork hN _ h₂ e)) ∧
      nmscJointCF indepCxNetwork indepCxMetric 0 indepCxQ₁ indepCxQ₂ ≠
        nmscCF indepCxNetwork indepCxMetric 0 indepCxQ₁ *
          nmscCF indepCxNetwork indepCxMetric 0 indepCxQ₂ := by
  sorry

end Counterexample

end Snaq
