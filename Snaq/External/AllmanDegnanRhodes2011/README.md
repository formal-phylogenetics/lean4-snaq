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
distribution for other choices". It then lists the five rooted trees `(((a,b):x,c):y₁,d)`,
`(((a,b):x,d):y₂,c)`, `(((c,d):x,a):y₃,b)`, `(((c,d):x,b):y₄,a)`, `((a,b):z,(c,d):x−z)` as giving
the same distribution.

| Lean | Statement |
| --- | --- |
| [`External.AllmanDegnanRhodes2011.rootedQuartet`](QuartetTrees.lean#L72) | the five rooted species trees of Section 4.1, as network terms of `Phylogenetics` on `Fin 4` |
| [`External.AllmanDegnanRhodes2011.section4_1`](QuartetTrees.lean#L425) | for each, with positive lengths, `P(AB\|CD) = 1 - (2/3)e^{-x}`, `P(AC\|BD) = P(AD\|BC) = (1/3)e^{-x}` |

The paper's library applies [`section4_1`](QuartetTrees.lean#L425) to the rootings of the quartet tree [`Snaq.quartetTree`](../../../palomar/Snaq/Challenge.lean#L304)
([`Snaq.quartetTree_quartetCF`](../../Quartets/QuartetTree.lean#L52)), whose terms are those of Section 4.1 with the root's edge split.

## Where the proof comes from

Allman, Degnan and Rhodes 2011 is formalized in lean4-allman2011
(<https://github.com/formal-phylogenetics/lean4-allman2011>), on lean4-phylogenetics's
[`SpeciesTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Hierarchy/SpeciesTree.lean#L57), which this repository requires at its commit
[`d4ada2c`](https://github.com/formal-phylogenetics/lean4-allman2011/tree/d4ada2c6cbbb5b8629eb9740dc5d5a9984a06a78). [`section4_1`](QuartetTrees.lean#L425) is proved, rooting by rooting, from the
unrooted gene tree distribution of the species tree `speciesTree r x y p` of the rooted tree `r`
([`unrootedDist_speciesTree`](QuartetTrees.lean#L374)), which comes from these theorems of lean4-allman2011; they follow the
source's Section 4.1:

| Declaration | Theorem of lean4-allman2011 | Its statement | The source's argument |
| --- | --- | --- | --- |
| [`section4_1`](QuartetTrees.lean#L425) for `catD`, `(((a,b):x,c):y,d)` | [`Allman2011.fourTaxa_caterpillar`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/FourTaxa/Formulas.lean#L97) (`Allman2011/FourTaxa/Formulas.lean`) | For `σ` with the clusters of `(((a,b),c),d)` ([`caterpillar4`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/Small.lean#L104)): `σ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 - 2 / 3 * exp (-σ.length {0, 1})`, and `1 / 3 * exp (-σ.length {0, 1})` for `treeOfClusters {{0, 2}}` and `treeOfClusters {{0, 3}}`. | Section 4.1: for the rooted caterpillar `(((a,b):x,c):y,d)`, computed by the method of Section 3, `P(T_{AB\|CD}) = 1 - (2/3)e^{-x}` and `P(T_{AC\|BD}) = P(T_{AD\|BC}) = (1/3)e^{-x}`. |
| [`section4_1`](QuartetTrees.lean#L425) for `catC`, `catB`, `catA`, the caterpillars `(((a,b):x,d):y,c)`, `(((c,d):x,a):y,b)`, `(((c,d):x,b):y,a)` | [`Allman2011.fourTaxa_sameDistribution`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/FourTaxa/Formulas.lean#L112) (`Allman2011/FourTaxa/Formulas.lean`) | For `σ₁, …, σ₅` with the clusters of `(((a,b),c),d)`, `(((a,b),d),c)`, `(((c,d),a),b)`, `(((c,d),b),a)` and `((a,b),(c,d))`, where the edge above `{0, 1}` in `σ₂`, the edge above `{2, 3}` in `σ₃` and in `σ₄`, and the two edges below the root of `σ₅` together have the length of the edge above `{0, 1}` in `σ₁`: `σ₂`, `σ₃`, `σ₄` and `σ₅` have the unrooted gene tree distribution of `σ₁`. | Section 4.1: "for any x > 0, yᵢ > 0, and x > z > 0" the rooted trees `(((a,b):x,c):y₁,d)`, `(((a,b):x,d):y₂,c)`, `(((c,d):x,a):y₃,b)`, `(((c,d):x,b):y₄,a)` and `((a,b):z,(c,d):x−z)` "produce exactly the same unrooted gene tree distribution", by the formulas for the caterpillar and the balanced tree, since "permuting labels immediately gives the distribution for other choices". |
| [`section4_1`](QuartetTrees.lean#L425) for `balanced`, `((a,b):y,(c,d):x−y)` | [`Allman2011.fourTaxa_balanced`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/FourTaxa/Formulas.lean#L81) (`Allman2011/FourTaxa/Formulas.lean`) | For `σ` with the clusters of `((a,b),(c,d))` ([`balanced4`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/Small.lean#L100)): `σ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 - 2 / 3 * exp (-(σ.length {0, 1} + σ.length {2, 3}))`, and `1 / 3 * exp (-(σ.length {0, 1} + σ.length {2, 3}))` for `treeOfClusters {{0, 2}}` and `treeOfClusters {{0, 3}}`. | Section 4.1: for the balanced tree `((a,b):x,(c,d):y)`, `P(T_{AB\|CD}) = 1 - (2/3)e^{-(x+y)}` and `P(T_{AC\|BD}) = P(T_{AD\|BC}) = (1/3)e^{-(x+y)}`. The two edges below the root, of lengths `y` and `x − y` here, make up the internal edge of the unrooted tree. |
| [`section4_1`](QuartetTrees.lean#L425) for every rooting, the unrooted trees other than the three quartet trees ([`unrootedDist_eq_of_quartets`](QuartetTrees.lean#L354)) | [`Allman2011.unrootedDist_eq_zero_four`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/Rootings/Statements.lean#L33) (`Allman2011/Rootings/Statements.lean`) | On `Fin 4`, every unrooted tree other than `treeOfClusters {{0, 1}}`, `treeOfClusters {{0, 2}}` and `treeOfClusters {{0, 3}}` has probability `0`. | Section 4.1: with four taxa the unrooted gene trees are `T_{AB\|CD}`, `T_{AC\|BD}` and `T_{AD\|BC}`. |

[`Allman2011.fourTaxa_sameDistribution`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/FourTaxa/Formulas.lean#L112) is a statement about five species trees at once; for the
caterpillars `catC`, `catB`, `catA`, its fifth tree is the balanced tree `((a,b):x/2,(c,d):x/2)`.

lean4-allman2011 states these theorems for species trees, and [`section4_1`](QuartetTrees.lean#L425) for network terms
without cycles. A bridge ([`QuartetTrees.lean`](QuartetTrees.lean)) links the two: [`SubtreeAt`](QuartetTrees.lean#L92) relates a tree term to
the part of a species tree below a cluster, and [`rootedDist_eq_geneTreeDist_of_subtreeAt`](QuartetTrees.lean#L150) shows
that the network multispecies coalescent on the term is the species tree's multispecies
coalescent; [`quartetCF_of_subtreeAt`](QuartetTrees.lean#L226) then reads the three quartet CFs from the species tree's
unrooted gene tree distribution, and [`subtreeAt_rootedQuartet`](QuartetTrees.lean#L315) shows that `rootedQuartet r x y p`
is the tree term of `speciesTree r x y p`. The bridge is general (any species tree, any sampling)
and could move to `lean4-phylogenetics`.

## The other modules of this directory

[`Score.lean`](Score.lean) and [`Compute.lean`](Compute.lean) compute quartet CFs of network terms as expected scores: before
three of the four lineages are together, only two can coalesce; once three are together, the three
quartets are equally likely by symmetry ([`Phylogenetics.NiceKernel.score`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/NMSC/Level1/Symmetry.lean#L327)). The tactic `cf_prove`
proves with them the quartet CFs of the quartet tree for all real lengths
([`Snaq.quartetTree_quartetCF_all`](../../Quartets/QuartetTree.lean#L164)) and the direct computations of the CFs of the networks with one
hybridization and of the 5-taxon networks of S1 Text (the theorems with the suffix `_direct`), which
the paper derives from displayed trees ([`Snaq/Quartets/Displayed.lean`](../../Quartets/Displayed.lean)) and from the 4-taxon
networks induced on four taxa ([`Snaq/Quartets/Induced.lean`](../../Quartets/Induced.lean)). [`Symmetry.lean`](Symmetry.lean) adds
relabelling of the taxa and the symmetries of a quartet CF under the permutations that keep its
split.
