# Allman, Degnan, Rhodes 2011

E. S. Allman, J. H. Degnan, J. A. Rhodes, *Identifying the rooted species tree from the
distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011) 833–862,
<https://doi.org/10.1007/s00285-010-0355-7> (read in arXiv:0912.4472v2).

## What the paper uses

The paper cites it for the quartet CFs of a species tree (main text, "Pseudolikelihood on a
network"): "The theoretical CFs (CF_{q1}, CF_{q2}, CF_{q3}) expected under the coalescent model are
already known if the network is a species tree [16]. Interestingly, these CFs are independent of
the root placement in the species tree, and are given by (1-2/3e^{-t}, 1/3e^{-t}, 1/3e^{-t}) if the
unrooted species tree is q1 = ab|cd with an internal edge of length t coalescent units." Its
quartet CFs of networks are weighted averages of these.

## The statement, in the source's terms

Section 4.1 ("4-taxon trees") of the source computes the unrooted gene tree distribution for the
balanced species tree `((a,b):x,(c,d):y)` (`1 - (2/3)e^{-(x+y)}`, `(1/3)e^{-(x+y)}`,
`(1/3)e^{-(x+y)}`) and for the caterpillar `(((a,b):x,c):y,d)` (`1 - (2/3)e^{-x}`, `(1/3)e^{-x}`,
`(1/3)e^{-x}`), for one labelling of the leaves, "since permuting labels immediately gives the
distribution for other choices". Its Proposition 1 lists the five rooted trees `(((a,b):x,c):y₁,d)`,
`(((a,b):x,d):y₂,c)`, `(((c,d):x,a):y₃,b)`, `(((c,d):x,b):y₄,a)`, `((a,b):z,(c,d):x−z)` as giving
the same distribution.

| Lean | Statement |
| --- | --- |
| `External.AllmanDegnanRhodes2011.rootedQuartet` | the five rooted species trees of Proposition 1, as network terms of `Phylogenetics` on `Fin 4` |
| `External.AllmanDegnanRhodes2011.proposition1` | for each, with positive lengths, `P(AB|CD) = 1 - (2/3)e^{-x}`, `P(AC|BD) = P(AD|BC) = (1/3)e^{-x}` |

The paper's library applies `proposition1` to the rootings of the quartet tree `Snaq.quartetTree`
(`Snaq.quartetTree_quartetCF`), whose terms are those of Proposition 1 with the root's edge split.

## The argument

`lean4-phylogenetics` already proves the source's Section 4.1 for its species trees
(`Phylogenetics.Computation.unrootedDist_bal4`, `unrootedDist_cat4_0123`, `_0132`, `_2301`,
`_2310`, a verified computation of the multispecies coalescent on the five shapes).
`proposition1` is derived from them through a bridge from network terms without cycles to species
trees (`QuartetTrees.lean`): `SubtreeAt` relates a tree term to the part of a species tree below a
cluster, and `rootedDist_eq_geneTreeDist_of_subtreeAt` shows that the network multispecies
coalescent on the term is the species tree's multispecies coalescent; `quartetCF_of_subtreeAt`
then reads the three quartet CFs from the species tree's unrooted gene tree distribution. The
bridge is general (any species tree, any sampling) and could move to `lean4-phylogenetics`.

## The other modules of this directory

`Score.lean` and `Compute.lean` compute quartet CFs of network terms as expected scores: before
three of the four lineages are together, only two can coalesce; once three are together, the three
quartets are equally likely by symmetry (`Phylogenetics.NiceKernel.score`). The tactic `cf_prove`
proves with them the quartet CFs of the quartet tree for all real lengths
(`Snaq.quartetTree_quartetCF_all`), the 5-taxon CFs of S1 Text, and the direct computations of the
CFs of the networks with one hybridization (the theorems with the suffix `_direct`), which the
paper derives from displayed trees (`Snaq/Quartets/Displayed.lean`). `Symmetry.lean` adds
relabelling of the taxa and the symmetries of a quartet CF under the permutations that keep its
split.
