module

public import Snaq.External.AllmanDegnanRhodes2011.Compute

/-! # Allman, Degnan, Rhodes 2011, Section 4.1: the unrooted gene trees of a 4-taxon species tree

E. S. Allman, J. H. Degnan, J. A. Rhodes, *Identifying the rooted species tree from the
distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011) 833–862
(arXiv:0912.4472v2, Section 4.1, "4-taxon trees", and Proposition 1).

Section 4.1 computes the distribution of the unrooted gene tree of one lineage from each of the
taxa `a, b, c, d` under the multispecies coalescent: for the balanced species tree
`((a,b):x,(c,d):y)`, `P(AB|CD) = 1 - (2/3) e^{-(x+y)}` and
`P(AC|BD) = P(AD|BC) = (1/3) e^{-(x+y)}`; for the caterpillar `(((a,b):x,c):y,d)`,
`P(AB|CD) = 1 - (2/3) e^{-x}` and `P(AC|BD) = P(AD|BC) = (1/3) e^{-x}`. Proposition 1 observes
that the five rooted species trees `(((a,b):x,c):y₁,d)`, `(((a,b):x,d):y₂,c)`,
`(((c,d):x,a):y₃,b)`, `(((c,d):x,b):y₄,a)` and `((a,b):z,(c,d):x−z)`, the rootings of the
unrooted species tree `ab|cd` with internal edge `x`, give the same distribution.

Here the species trees are network terms of `Phylogenetics` without cycles, on the taxa `Fin 4`
(`a = 0`, `b = 1`, `c = 2`, `d = 3`, as the source computes "for a single labeling"), with pendant
edges `p`; the order of the two children of a node carries no meaning. `proposition1` gives the
distribution for each of the five rooted trees.

The source computes these probabilities by enumerating coalescent histories. The proof here follows
the pair of lineages that can coalesce below the node where the third lineage joins, after which the
three splits are equally likely (`quartetCF_eq_escore`, `cf_prove`). -/

@[expose] public noncomputable section

namespace External.AllmanDegnanRhodes2011

open Phylogenetics

/-- The five rooted species trees of Proposition 1. -/
inductive RootedQuartet
  /-- `(((a,b):x,c):y₁,d)`: rooted on the pendant edge of `d` -/
  | catD
  /-- `(((a,b):x,d):y₂,c)`: rooted on the pendant edge of `c` -/
  | catC
  /-- `(((c,d):x,a):y₃,b)`: rooted on the pendant edge of `b` -/
  | catB
  /-- `(((c,d):x,b):y₄,a)`: rooted on the pendant edge of `a` -/
  | catA
  /-- `((a,b):z,(c,d):x−z)`: rooted on the internal edge -/
  | balanced

/-- The rooted species tree `r` with internal edge `x` of the unrooted tree, root edge `y` (`y₁`,
…, `y₄`, or `z` for the balanced tree) and pendant edges `p`. The root's own pendant edge, in a
caterpillar, is the edge from the root to the leaf of the outgroup, of length `p` of that leaf. -/
def rootedQuartet (r : RootedQuartet) (x y : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  let AB : Net (Fin 4) := .tree (p 0) (.leaf 0) (p 1) (.leaf 1)
  let CD : Net (Fin 4) := .tree (p 2) (.leaf 2) (p 3) (.leaf 3)
  match r with
  | .catD => .tree (p 3) (.leaf 3) y (.tree (p 2) (.leaf 2) x AB)
  | .catC => .tree (p 2) (.leaf 2) y (.tree (p 3) (.leaf 3) x AB)
  | .catB => .tree (p 1) (.leaf 1) y (.tree (p 0) (.leaf 0) x CD)
  | .catA => .tree (p 0) (.leaf 0) y (.tree (p 1) (.leaf 1) x CD)
  | .balanced => .tree y AB (x - y) CD

private theorem p1_catD (x y : ℝ) (p : Fin 4 → ℝ) :
    (rootedQuartet .catD x y p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-x) ∧
    (rootedQuartet .catD x y p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-x) ∧
    (rootedQuartet .catD x y p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-x) := by
  simp only [rootedQuartet]
  refine ⟨?_, ?_, ?_⟩ <;> cf_prove

private theorem p1_catC (x y : ℝ) (p : Fin 4 → ℝ) :
    (rootedQuartet .catC x y p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-x) ∧
    (rootedQuartet .catC x y p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-x) ∧
    (rootedQuartet .catC x y p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-x) := by
  simp only [rootedQuartet]
  refine ⟨?_, ?_, ?_⟩ <;> cf_prove

private theorem p1_catB (x y : ℝ) (p : Fin 4 → ℝ) :
    (rootedQuartet .catB x y p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-x) ∧
    (rootedQuartet .catB x y p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-x) ∧
    (rootedQuartet .catB x y p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-x) := by
  simp only [rootedQuartet]
  refine ⟨?_, ?_, ?_⟩ <;> cf_prove

private theorem p1_catA (x y : ℝ) (p : Fin 4 → ℝ) :
    (rootedQuartet .catA x y p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-x) ∧
    (rootedQuartet .catA x y p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-x) ∧
    (rootedQuartet .catA x y p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-x) := by
  simp only [rootedQuartet]
  refine ⟨?_, ?_, ?_⟩ <;> cf_prove

private theorem p1_balanced (x y : ℝ) (p : Fin 4 → ℝ) :
    (rootedQuartet .balanced x y p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-x) ∧
    (rootedQuartet .balanced x y p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-x) ∧
    (rootedQuartet .balanced x y p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-x) := by
  simp only [rootedQuartet]
  refine ⟨?_, ?_, ?_⟩ <;> cf_prove

/-- **Allman, Degnan, Rhodes 2011, Section 4.1 and Proposition 1** (`adr11:4taxa`). For each of
the five rooted species trees whose unrooted tree is `ab|cd` with internal edge `x`, the unrooted
gene tree of one lineage per taxon is `AB|CD` with probability `1 - (2/3) e^{-x}`, and `AC|BD`,
`AD|BC` with probability `(1/3) e^{-x}` each: the distribution does not depend on the root. The
identities hold for all real lengths. -/
theorem proposition1 (r : RootedQuartet) (x y : ℝ) (p : Fin 4 → ℝ) :
    (rootedQuartet r x y p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-x) ∧
    (rootedQuartet r x y p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-x) ∧
    (rootedQuartet r x y p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-x) := by
  cases r
  · exact p1_catD x y p
  · exact p1_catC x y p
  · exact p1_catB x y p
  · exact p1_catA x y p
  · exact p1_balanced x y p

end External.AllmanDegnanRhodes2011
