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
| `External.AllmanDegnanRhodes2011.proposition1` | for each, `P(AB|CD) = 1 - (2/3)e^{-x}`, `P(AC|BD) = P(AD|BC) = (1/3)e^{-x}`, for all real lengths |

The paper's library applies `proposition1` to the rootings of the quartet tree `Snaq.quartetTree`
(`Snaq.quartetTree_quartetCF`), whose terms are those of Proposition 1 with the root's edge split.

## The argument

The source enumerates coalescent histories, with Tavaré's `g_ij`. The proof here instead follows the
pair of lineages that can coalesce below the node where a third lineage joins them, after which the
three quartets are equally likely by symmetry: `Score.lean` (`quartetCF_eq_escore`, from the
library's `Phylogenetics.NiceKernel.score`) and `Compute.lean` (the step-by-step computation of the
forest of lineages, and the tactic `cf_prove`). The paper's own quartet CFs of networks are proved
with the same two modules.

`Symmetry.lean` adds relabelling of the taxa and the symmetries of a quartet CF under the
permutations that keep its split.
