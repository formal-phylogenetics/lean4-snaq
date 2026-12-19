# Audit of the paper and the formalization

Paper: C. Solís-Lemus, C. Ané, *Inferring Phylogenetic Networks with Maximum Pseudolikelihood under
Incomplete Lineage Sorting*, PLoS Genet. 12(3) (2016) e1005896,
<https://doi.org/10.1371/journal.pgen.1005896>, with its S1 Text; arXiv:1509.06075v3. The audit was
made against the arXiv LaTeX source of v3, which contains the main text and S1 Text. The paper has
no numbered theorems: its claims are labelled here `snaq:…` (the list is
[`paper_routes.tsv`](paper_routes.tsv)), and every Lean result names its label in its docstring.
TeX line numbers refer to the source file of v3.

Status of the formalization:

- Proved: every mathematical claim of the paper.
  - The quartet CFs of every 4-taxon network of the main text and of S1 Text, §1.1, for every
    placement of the root and all real parameters, and the equivalences of S1 Text, §1.2.
  - The reduction of 4-taxon networks with several hybridizations (main text; S1 Text, §1.3, Fig.
    S1).
  - Detection of a hybridization and identifiability of its parameters on four, five and `n` taxa
    (main text; S1 Text, §2 and §3), including the good triangle, the bad diamonds and the
    reduction to quartets with at most two taxa per subnetwork.
  - The independence of the CFs from the root on `n` taxa, the independence of quartets in the
    Discussion, the outgroups of Fig. 1, the count of 4-taxon networks, the networks of the
    simulations (Fig. S5) and the networks of S1 Text, §5.
  - The pseudolikelihood's form, the starting branch length, the count of 4-taxon sets, the search's
    limit `28`, and the count of internal edges.
- Not formalized: the algorithm beyond the arithmetic of its limits, the simulations and the data
  analyses (Section 9).
- The result from prior work that the proofs use, the quartet CFs of a species tree (Allman,
  Degnan, Rhodes 2011), is proved in `External/` from the theorems of `lean4-allman2011`, which
  formalizes that paper (Section 2). The root invariance of quartet CFs, which the paper states as
  known without a citation, is proved by the argument of Baños 2019, from `lean4-banos2019`.
- `lake build` succeeds; there is no `sorry` outside the Challenge, no `axiom` and no
  `native_decide`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the project and of the
  libraries it requires (`lean4-phylogenetics`, `lean4-phylo-network`, `lean4-allman2011`,
  `lean4-banos2019`) uses only [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). Comparator accepts the
  Solution of the Challenge's theorems ([`palomar/Snaq/`](../../palomar/Snaq)).
- Statements of the paper that are false are formalized with a counterexample and, where there is
  one, the correct version (Section 6). Obvious misprints (E9, E10, E17) are corrected in the
  statements.
- Most `n`-taxon claims rest in the paper on Macaulay2 computations that it does not show; their
  proofs here are the formalization's own. Where the paper gives an argument, the proofs follow it,
  except for the departures of Section 7.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: in Fig. 1 the taxa that cannot be outgroups are `C`, `D`, `F`, not `C`, `G`, `E` |
| | E2: there are six semi-directed 4-taxon networks with one hybridization, not five |
| | E3: 4-taxon networks with a 3-cycle above two taxa, and the networks of Fig. S1, are not always equivalent to a tree (main text; S1 Text, §1.2-1.3) |
| | E4: adding taxa can make a hybridization detectable without enlarging its cycle |
| | E5: the rule for 3-cycles with two one-taxon subtrees fails when the hybrid node is above the large subtree |
| | E6: the good triangle with `t₁₂ = 0` is not identifiable: its parameterization is at most 2-to-1, and 2-to-1 on an open set |
| | E7: the starting branch length `-log(1 - 3/2 CF̄)` does not invert the tree CF |
| | E11: not every 5-taxon network with a cycle of `k ≥ 3` nodes is identifiable from the tree (S1 Text, §2.1) |
| | E15: the bad diamond II gives five algebraically independent equations, as S1 Text says once, not six, as it says later |
| | E16: an unrooted binary tree on `n` taxa has `n - 3` internal edges, not `2n - 3` (S1 Text, §4) |
| Gaps | E8: the independence of quartets (Discussion) holds when the two 4-taxon subnetworks share no internal edge of the network, and fails when only the internal edges of the 4-taxon networks are disjoint |
| | E12: the reduction to subnetworks of at most two taxa removes hybridizations with a transformed length, which can be negative for the component of the root (S1 Text, §2.2, §3.3) |
| | E14: "finitely many solutions" is taken to give generic identifiability (S1 Text, §3) |
| Missing hypotheses | E13: the sufficient conditions for `k = 3` (S1 Text, §2.2) need two subtrees of two taxa or more |
| Redundant hypotheses | Section 5 |
| Use of cited results | Allman, Degnan, Rhodes 2011: correct. Cox, Little, O'Shea 2007: applied beyond what it gives (E14) |
| Misprints | E9, E10: the CFs of Network 3 and Subnetwork 3 (labels exchanged; a sign) |
| Typos | E17: table labels (Tables S1, S2), the headings of S1 Text, §5, the indices of Fig. 5's caption, the simulated networks, one rounded value |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| The unrooted gene tree distribution of a 4-taxon species tree: `1 - (2/3)e^{-t}`, `(1/3)e^{-t}`, `(1/3)e^{-t}`, whatever the root | main text, "Pseudolikelihood on a network" (`snaq:treeCF`), and every CF formula of a network | Allman, Degnan, Rhodes 2011, §4.1 | [`External.AllmanDegnanRhodes2011.section4_1`](../../Snaq/External/AllmanDegnanRhodes2011/QuartetTrees.lean#L425) | the theorems of `lean4-allman2011` for the source's §4.1 ([`Allman2011.fourTaxa_caterpillar`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d1e93f071ed26e8deb3360ac50a9c17e4c4fe21c/Allman2011/FourTaxa/Formulas.lean#L97), [`Allman2011.fourTaxa_sameDistribution`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d1e93f071ed26e8deb3360ac50a9c17e4c4fe21c/Allman2011/FourTaxa/Formulas.lean#L112), [`Allman2011.fourTaxa_balanced`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d1e93f071ed26e8deb3360ac50a9c17e4c4fe21c/Allman2011/FourTaxa/Formulas.lean#L81), [`Allman2011.unrootedDist_eq_zero_four`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d1e93f071ed26e8deb3360ac50a9c17e4c4fe21c/Allman2011/Rootings/Statements.lean#L33)), through a bridge from network terms without cycles to the species trees of `lean4-phylogenetics` ([README](../../Snaq/External/AllmanDegnanRhodes2011/README.md)) |

The paper uses this result as a statement. [`Snaq.quartetTree_quartetCF`](../../Snaq/Quartets/QuartetTree.lean#L52) applies it to every rooting
of the quartet tree with positive lengths. [`Snaq.quartetTree_quartetCF_all`](../../Snaq/Quartets/QuartetTree.lean#L164) gives the same formulas
for all real lengths, by the computation of the expected score of the four lineages
(the tactic `cf_prove` of `External/AllmanDegnanRhodes2011/Compute.lean`, from
[`Phylogenetics.quartetCF_eq_sum_subnet`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/NMSC/Level1/Context.lean#L459)): the
formulas of the networks hold for all real parameters, and their displayed trees can have edges of
length `0`.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The network multispecies coalescent with independent inheritance (Meng, Kubatko 2009; Yu, Degnan, Nakhleh 2012) | the model of every CF | [`Snaq.Net.forestDist`](../../palomar/Snaq/Challenge.lean#L174), equal to the library's [`Phylogenetics.Net.forestDist`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/NMSC/Level1/Defs.lean#L76) ([`Snaq.Net.forestDist_toPhylo`](../../Snaq/Model.lean#L143)) |
| Gene trees of unlinked loci are independent, so the probability of the observed quartets is a product | the pseudolikelihood, `eq:pseudolik` | [`Snaq.prob_quartets_eq`](../../Snaq/Pseudolikelihood.lean#L102), for independent gene trees with the law of the NMSC |
| Quartet CFs do not depend on the placement of the root ("We already know", l. 524) | the semi-directed networks of the identifiability study | [`Snaq.quartetCF_root_invariant`](../../Snaq/Identifiability/RootInvariance.lean#L569), by the argument of Baños 2019 (Theorem 2 and Proposition 5: the CFs of four taxa are those of the induced network, which depend only on its metric unrooted network), from `lean4-banos2019` |
| `C(n, 4) ~ n⁴/24` | Discussion | [`Snaq.choose_four_tendsto`](../../Snaq/Pseudolikelihood.lean#L169) |
| `exp` and `log` are inverse | the starting length | [`Snaq.initialLength`](../../Snaq/Pseudolikelihood.lean#L147), from Mathlib |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Allman, Degnan, Rhodes 2011 | the tree CFs and their independence of the root | correct |
| Cox, Little, O'Shea 2007 | S1 Text, §3: equal numbers of algebraically independent equations and unknowns give finitely many solutions | the citation gives finiteness of the fibres, which the paper takes for generic identifiability (E14) |
| Allman, Rhodes 2008, 2009 | the meaning of "generic" | a definition, used as defined |

The other citations give context: earlier methods and software (PhyloNet, BUCKy, TICR, MP-EST,
TreeMix), Huber et al. 2015 on the moves between level-1 networks, Feller's coupon collector behind
the search's limits, Yu and Nakhleh 2015 for the two networks of S1 Text, §5, and Pardi and
Scornavacca 2015.

## 3. Errors and gaps in the paper

### E1. Fig. 1: the taxa that cannot be outgroups (main text, caption of Fig. 1, TeX l. 307)

The caption says that "`C`, `G` or `E` cannot be outgroups". In the network of Fig. 1 the hybrid
nodes are above `{C, D}` and above `F`, so the root cannot be placed on the pendant edges of `C`,
`D` and `F`; rooting on the pendant edge of `E` or of `G` orients both hybrid nodes consistently.
[`Snaq.fig1_canBeOutgroup_iff`](../../Snaq/Figures/Fig1.lean#L619): a taxon can be an outgroup exactly when it is `A`, `B`, `E` or `G`.
Nothing depends on it.

### E2. The number of semi-directed 4-taxon networks with one hybridization (main text, l. 390)

"For `h = 1` hybridization, there are 5 different semi-directed 4-taxon networks (up to tip
re-labelling)". By the cycle's size and the number of taxa below its hybrid node there are six:
one network with `k = 4` (Network 3), two with `k = 3` (Networks 1 and 2), and with `k = 2` the
cycle on the internal edge (Network 4) and the cycle on a pendant edge in two orientations: towards
the leaf (Network 5) and towards the other three taxa. [`Snaq.fourTaxon_cycleTypes`](../../Snaq/Quartets/Count.lean#L74) proves that the
pairs (size of the cycle, taxa below the hybrid node) of the 4-taxon networks under A1 with one
hybridization are exactly `(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)`. The missing network is
tree-like (its two minor CFs are equal and at most `1/3`), so the conclusions on `k = 2` hold.

### E3. 4-taxon networks with a 3-cycle are not always equivalent to a tree (main text, l. 540-545; S1 Text, §1.2-1.3, l. 1983-2018 and Fig. S1)

The main text: "the same holds true for all 4-taxon networks with `k = 2` or `3` nodes in their
reticulation cycle: these reticulations cannot be detected". S1 Text calls Subnetwork 1 (Network 1,
the 3-cycle above the cherry `AB`) "of type 1 … equivalent to a subnetwork with no hybridization",
with `e^{-t̃₁} = 1 + γz₃ - γ²z₄ - γ²z₃ - (1-γ)²z₂`, and §1.3 reduces the two networks of Fig. S1 to
4-taxon trees through such equivalences.

The identity holds for all real lengths ([`Snaq.subnetwork1`](../../Snaq/Quartets/Subnetworks.lean#L41)), but `t₁ + t̃₁` can be negative.
With `γ = 1/2`, `t₁ = log(10/9)`,
`t₃ = log 2` and hybrid edges of length `log(100/99)`, all edges positive, Network 1 has the CFs
`41/125, 42/125, 42/125` for every placement of the root ([`Snaq.network1_not_treelike`](../../Snaq/Identifiability/FourTaxa.lean#L125)): two equal
CFs above `1/3`, which no quartet tree has; there `e^{-t̃₁} = 28/25`. [`Snaq.network1_treelike_iff`](../../Snaq/Identifiability/FourTaxa.lean#L182): Network 1 has the CFs of a quartet tree exactly when
`CF_{AB|CD} ≥ 1/3`, that is when `t₁ + t̃₁ ≥ 0`, so the set of parameters where it is not tree-like
is open and nonempty. Networks 2, 4 and 5 always have the CFs of a tree ([`Snaq.network2_treelike`](../../Snaq/Identifiability/FourTaxa.lean#L44),
[`Snaq.network4_treelike`](../../Snaq/Identifiability/FourTaxa.lean#L67), [`Snaq.network5_treelike`](../../Snaq/Identifiability/FourTaxa.lean#L103)).

Both networks of Fig. S1 have a 3-cycle above a pair of their taxa (Subnetwork 1), and are not
tree-like either. With inheritance probabilities `1/2`, hybrid edges of length `0`, the tree edge
of the cherry's own 3-cycle and the edges between the cherry and the top hybrid node of length
`log(100/99)`, the edge from the node of the third taxon to the top node of length `log 100` and
the other edges of length `1`, the CF of the split of the cherry is `1 - 499p/600 < 1/3`, with
`p = (199/200)(99/100)³` on the left and `p = (199/200)(99/100)` on the right
([`Snaq.figureS1Left_not_treelike`](../../Snaq/Identifiability/Reduction.lean#L1034), [`Snaq.figureS1Right_not_treelike`](../../Snaq/Identifiability/Reduction.lean#L1147)). Under A1 their CFs are those
of a quartet tree with a real internal length, possibly negative ([`Snaq.figureS1Left_treelike`](../../Snaq/Identifiability/Reduction.lean#L975),
[`Snaq.figureS1Right_treelike`](../../Snaq/Identifiability/Reduction.lean#L1100)), by the reduction of S1 Text, §1.3.

Baños (2019, after Prop. 7) notes that the claim of S1 Text "is not true in general"; Allman, Baños
and Rhodes (2019, NANUQ) give the tree-like region as `CF_{AB|CD} ≥ CF_{AC|BD}`, the condition of
[`Snaq.network1_treelike_iff`](../../Snaq/Identifiability/FourTaxa.lean#L182); every network with such a cycle (a `3₂`-cycle) is anomalous for some
parameters (Baños 2019; Ané et al. 2024, §3.3 and Thm. 8).

### E4. Taxon sampling and the size of the cycle (main text, l. 600-601)

"Increasing taxon sampling helps detect a hybridization only if the added taxa increase the size of
the reticulation cycle." The paper's own rule for `k = 3` (l. 604-609) contradicts it: a 3-cycle
whose hybrid node is above one taxon, next to a one-taxon subtree, is not detectable, and adding a
taxon to that one-taxon subtree gives two subtrees of two taxa, which makes it detectable without
changing the cycle. [`Snaq.taxonSampling_detects`](../../Snaq/Identifiability/Detection.lean#L385): a network on four taxa with such a 3-cycle (the
hybrid node above `0`, the taxon `1` next to the hybrid edge of `γ`, the cherry `{2, 3}` next to the
other) is not detectable, and the network with the taxon `4` added beside `1` has the same cycle,
the same parameters and the same CFs on the first four taxa, and is detectable.

### E5. 3-cycles with two subtrees of one taxon (main text, l. 604-608)

"If any two of the three subtrees defined by the hybridization cycle have only one taxon, then the
hybridization is not detectable." This holds when the hybrid node is above one of the one-taxon
subtrees: the network then has the quartet CFs of a network without the hybridization for all its
parameters ([`Snaq.threeCycle_hybridSingle_not_detectable`](../../Snaq/Identifiability/Detection.lean#L73), for all `n`). When the hybrid node is
above the third subtree, of `n - 2 ≥ 2` taxa, it fails. Write `π` for the probability that two
taxa `h, h'` of that subtree reach the hybrid node apart and
`Y = γ² e^{-t₂} + (1-γ)² e^{-t₁} + γ(1-γ)(3 - e^{-t₀})` ([`Snaq.threeCycleY`](../../Snaq/Identifiability/Detection.lean#L50)). The CF of
`hh' | u w` is then `1 - (2/3)πY`:

- if `πY > 1` the hybridization is detectable ([`Snaq.threeCycle_hybridLarge_detectable`](../../Snaq/Identifiability/Detection.lean#L87)), since a
  network without it gives that CF at least `1/3`. A cherry with a stem of length `log(100/99)`
  below a 3-cycle with `γ = 1/2` and edges of length `1` and `log(100/99)` has `πY ≈ 1.14`
  ([`Snaq.threeCycle_hybridLarge_instance`](../../Snaq/Bridge/Statements.lean#L309)), and the strict inequality holds on an open set around
  it;
- if `Y < e^{t₁₂}`, with `t₁₂` the edge below the hybrid node, it is not
  ([`Snaq.threeCycle_hybridLarge_not_detectable`](../../Snaq/Identifiability/Detection.lean#L130)).

Both conditions hold on open sets of parameters under A1, so the hybridization is neither
generically detectable nor generically undetectable. Allman, Baños, Garrote-López and Rhodes (2024,
Prop. 6) prove both statements. The same closed form gives the tree-like quartets of a 3-cycle above
a pair on any number of taxa: `hh' | u w` has the CFs of a quartet tree exactly when `πY ≤ 1`.
NANUQ's sufficient condition (Allman, Baños, Rhodes 2019, Prop. 10, edges of length at least
`log(5/4)` below hybrid nodes) is the case `π ≤ 4/5`, since `Y ≤ 1 + γ(1-γ) ≤ 5/4`.

### E6. The good triangle (main text, l. 686-703; Fig. 5)

For a 3-cycle whose three subtrees have at least two taxa, the paper sets `t₁₂ = 0` (the edge below
the hybrid node) "to make the other 6 parameters identifiable", and the caption of Fig. 5 says the
same. The paper gives no argument; S1 Text, §3.2, counts "6 algebraically independent equations and
7 parameters", which gives finitely many solutions (E14), not uniqueness.

False in the paper's sense of generic identifiability (l. 611-615): on the good triangle of six
taxa ([`Snaq.goodTriangle6`](../../Snaq/Identifiability/GoodTriangle.lean#L63)), every parameter near
`(γ, e^{-t₂}, e^{-t₀}, e^{-t₁}, e^{-t₁₀}, e^{-t₁₁}) = (67/100, 81/100, 69/100, 67/100, 3/4, 17/20)`
has a second parameter vector, also with `γ ∈ (0, 1)` and positive lengths, with the same quartet
CFs ([`Snaq.goodTriangle_not_identifiable`](../../Snaq/Identifiability/GoodTriangle.lean#L980)); at that point the second one has
`γ' = 72124591/94216300 ≈ 0.766`. The parameterization is at most 2-to-1: where the denominator
[`goodTriangleDen`](../../Snaq/Identifiability/GoodTriangle.lean#L71) does not vanish, two parameter vectors with the same CFs have the same `γ` or
`γ' = goodTriangleGamma(γ, …)` ([`Snaq.goodTriangle_two_to_one`](../../Snaq/Identifiability/GoodTriangle.lean#L996)), and with the same `γ` they are
equal ([`Snaq.goodTriangle_eq_of_gamma`](../../Snaq/Identifiability/GoodTriangle.lean#L1018)). The second vector always reproduces the CFs, but it is a
parameter vector (`γ' ∈ (0, 1)`, positive lengths) only on part of the space: for about 14% of
`(γ, e^{-t₂}, e^{-t₀}, e^{-t₁}, e^{-t₁₀}, e^{-t₁₁})` drawn uniformly from `(0, 1)⁶` (checked
numerically). So S1 Text's weaker statement, "6 of them are identifiable if the remaining parameter
is known", holds in its sense of finitely many solutions. Allman, Baños, Garrote-López and Rhodes
(2024, §6 of the published version) write that "our computations (not shown) indicate that this
parameterization of CFs is 2-to-1"; the formalization proves it at most 2-to-1, and 2-to-1 on an
open set, by elimination ([`Snaq.goodTriangle_resultant`](../../Snaq/Identifiability/GoodTriangle.lean#L584)).

### E7. The starting branch length (main text, l. 737-739; S1 Text, §4, l. 2495)

The search starts from branch lengths `t = -log(1 - (3/2)CF̄)`, presented as inverting the tree CF
`CF = 1 - (2/3)e^{-t}`. The inverse is `t = -log((3/2)(1 - CF̄))` ([`Snaq.initialLength`](../../Snaq/Pseudolikelihood.lean#L147)). The
printed formula gives `log 4` for `CF̄ = 1/2`, whose tree CF is `5/6`, and is undefined for
`CF̄ > 2/3` ([`Snaq.initialLength_printed`](../../Snaq/Pseudolikelihood.lean#L159)). It inverts `CF̄ = (2/3)(1 - e^{-t})`. Only the starting
point of the search is affected.

### E8. The independence of quartets (Discussion, l. 1377-1380)

"It can be shown, however, that quartets from two 4-taxon sets `s₁` and `s₂` are independent if
`s₁` and `s₂` overlap by at most one taxon and if the true 4-taxon subnetworks share no internal
edges." The paper gives no proof, and "share no internal edges" has two readings.

- The two subnetworks share no internal edge of the network: every edge on both is the pendant edge
  of a common taxon. Then the quartets are independent, on every binary network
  ([`Snaq.quartets_independent`](../../Snaq/Discussion/Independence.lean#L75)) and on the level-1 network terms ([`Snaq.net_quartets_independent`](../../Snaq/Discussion/Independence.lean#L114)).
- No edge of the network lies on an internal edge of both induced 4-taxon networks. Then the
  statement is false ([`Snaq.quarnet_reading_fails`](../../Snaq/Discussion/Independence/Counterexample.lean#L957)): on a tree with the cherries `(a, e)` and
  `(d, f)`, `s₁ = {a, b, c, d}` and `s₂ = {e, f, g, i}` are disjoint and the internal edges of their
  quartet trees are distinct edges, but `a` and `e` can coalesce on an edge that is pendant in both
  4-taxon networks, `d` and `f` on another, and the probability of both `ad|bc` and `ef|gi` is about
  `0.164`, against `0.334²` for independence.

### E9. Network 3 and Subnetwork 3: two CFs exchanged (S1 Text, l. 1924-1936 and 2044-2045)

In the figure of Network 3 the minor parent of the hybrid node `C` is on the pendant edge of `B`, so
the displayed tree of the minor hybrid edge has the split `AD|BC`, and
`CF_{AD|BC} = (1-γ)(1/3)e^{-t₁} + γ(1 - (2/3)e^{-t₂})`. S1 Text gives this formula to `CF_{AC|BD}`
and conversely, in §1.1 and in Subnetwork 3. Its own Table S1 (the 4-taxon set `ABCD` of the
5-taxon network, which is Network 3 relabelled) has them right. [`Snaq.network3_quartetCF`](../../Snaq/Quartets/Network3.lean#L36) and
[`Snaq.subnetwork3`](../../Snaq/Quartets/Subnetworks.lean#L79) state the corrected formulas.

### E10. Subnetwork 3: a sign (S1 Text, l. 2043)

`3CF_{AB|CD} = 1 - 2(1-γ)z₁ - γz₂` should be `1 + 2(1-γ)z₁ - γz₂`: the three printed CFs sum to
`1 - (4/3)(1-γ)z₁`. [`Snaq.subnetwork3`](../../Snaq/Quartets/Subnetworks.lean#L79) states the corrected formula.

### E11. Not every 5-taxon network with `k ≥ 3` is identifiable from the tree (S1 Text, §2.1, l. 2186-2190)

"A similar study was done to every possible 5-taxon network with one hybridization to conclude
that if `tᵢ > 0` for all tree edge `i` and if `γ ∈ (0,1)`, then the network is generically
identifiable from the tree (as long as the number of nodes in the hybridization cycle is `k ≥ 3`)."

False. In [`Snaq.threeCycle5`](../../Snaq/Defs.lean#L904), a 3-cycle whose hybrid node is the parent of `A`, with minor parent
the node of `B` and the other three taxa beyond the third node, the lineage of `A` reaches the
cycle's top node without coalescing with `B` with probability `X = 1 - γ + γe^{-t₀}`, and all 15
quartet CFs are those of the tree `((A, B), C, (D, E))` with `e^{-u₁} = e^{-t₁}X` and `u₂ = t₂`. For
every parameter with `γ ∈ (0, 1)` and positive tree edges, `u₁ > t₁ > 0`
([`Snaq.threeCycle5_not_identifiable`](../../Snaq/Identifiability/FiveTaxa.lean#L268)): the network is never identifiable from the tree. The main
text says the same of this case (E5), and [`Snaq.threeCycle_hybridSingle_not_detectable`](../../Snaq/Identifiability/Detection.lean#L73) proves it
for all `n`, as do Allman, Baños, Garrote-López and Rhodes (2024, Prop. 6). With the hybrid node
above the three-taxon subtree the statement fails on a set of positive measure (E5).

### E12. The reduction to subnetworks of at most two taxa (S1 Text, §2.2, l. 2195-2225; §3.3, l. 2460-2483)

S1 Text reduces an `n`-taxon network to the 4-taxon subsets with at most two taxa in each subtree of
the cycle: with one taxon of a subnetwork, "hybridizations in this subnetwork do not affect the
quartet CFs"; with two, "this hybridization has to be of type 1 … and can be removed without
affecting the CFs, using a transformed branch length leading to subnetwork `i`". §3.3 extends the
parameter results to level-1 networks with several cycles in the same way.

For a subnetwork attached to the cycle, two taxa `a, a'` of it reach the cycle apart with a
probability `π`, at most `e^{-t₁ᵢ}` ([`Snaq.pairSep_pos`](../../Snaq/Identifiability/Reduction.lean#L72), [`Snaq.pairSep_le_exp`](../../Snaq/Identifiability/Reduction.lean#L82)), and the subnetwork
acts on the CFs as a cherry at the top of an edge of length `-log π ≥ t₁ᵢ`: the transformed length
exists. For the component that contains the root it need not: there the CFs depend on the
subnetwork through a number that can exceed `1`, about `1.235` for the network of
[`Snaq.rootPairSep_gt_one`](../../Snaq/Identifiability/Reduction.lean#L208), whose root component holds a 3-cycle above a pair (Subnetwork 1, with
hybrid edges of length `0` as in the networks of Fig. S1 in E3). The transformed length is then
negative: no edge of length `≥ 0` gives these CFs. The paper's step fails there; its
conclusions do not, since the parameter results need only that the CFs depend on each component
through these numbers.

The formalization proves the reduction in that form: one taxon of a subnetwork can be replaced by a
leaf ([`Snaq.quartetCF_eq_punch_leaf`](../../Snaq/Components/Pairs.lean#L153)), three taxa of one subnetwork give CFs that do not depend on
the cycle ([`Snaq.quartetCF_eq_sum_subnet`](../../Snaq/Components/Pairs.lean#L143)), and with at most two per component the CF is a function
of `γ`, the lengths of the cycle and the separations of the pairs ([`Snaq.quartetCF_eq_pairCycleCF`](../../Snaq/Components/Pairs.lean#L52)),
for networks with any number of cycles. Baños (2019) addresses induced 4-taxon networks that do not
contain the root, "left unaddressed" by the paper; Allman, Baños, Garrote-López and Rhodes (2024,
App. A.1-A.2) note that the justification for several cycles given in Solís-Lemus, Coen, Ané (2020)
rests on a Lemma 3 that "is incorrect as stated".

### E13. The sufficient conditions for `k = 3` (S1 Text, §2.2, l. 2224-2242)

S1 Text gives conditions for an `n`-taxon network with a 3-cycle to be generically identifiable
from the tree that are conditions on the parameters only (`t₁₀, t₁₁, t₁₂ < ∞`, `t₀ > 0`,
`γ ∈ (0,1)`, two inequalities), and says just before that "we found the same sufficient conditions
as with `n = 5` … `t ∈ (0,∞)` for all tree branch lengths and `γ ∈ (0,1)`". Neither suffices: a
3-cycle with the hybrid node above one taxon, next to a one-taxon subtree, satisfies them and is
not detectable ([`Snaq.threeCycle_detectable_printed_false`](../../Snaq/Identifiability/Detection.lean#L332), E11). The missing hypothesis is that at
least two of the three subtrees have two taxa or more, as the main text says (l. 608-609). With it
the printed conditions suffice ([`Snaq.threeCycle_detectable`](../../Snaq/Identifiability/Detection.lean#L154)). With `eᵢ = (3/2)(1 - CFᵢ)` for six quartets, every network without the hybridization
satisfies three product relations, which the network breaks by `γ(1-γ)π₁π₂(1-x₁)²` when the two
large subtrees are beside the hybrid node, and by `γ(1-γ)π₀πᵢ(1-x₁)cⱼ`, with `cⱼ` the difference in
one of the two inequalities, when one of them is below it. So each inequality is needed in one
configuration: where it fails, a network without the hybridization has the same informative
quantities (checked numerically; not stated in Lean). The inequalities fail on a null set
([`Snaq.threeCycle_conditions_null`](../../Snaq/Identifiability/Detection.lean#L348)).

### E14. "Finitely many solutions" and generic identifiability (S1 Text, §3, l. 2360-2371)

"A system with the same number of algebraically independent equations as unknown parameters has
finitely many solutions. This does not imply that the parameters are identifiable, but it does imply
that the parameters are generically indentifiable [sic]." The paper adds that "proving uniqueness of
solution is a hard problem in algebraic geometry and is beyond the scope of the present work".
Finitely many solutions give a generically finite-to-one map (local identifiability), not the
injectivity outside a set of measure zero that the paper's definition of generic identifiability
(l. 611-615) asks for, so "generically identifiable" does not follow; the good triangle is a case
where it fails (E6). The parameter results of S1 Text, §3.2-3.3, rest on this step. Allman, Baños,
Garrote-López and Rhodes (2024, App. A.1) call the result "a local identifiability result", which the
paper "emphasized … leaves open the question of global identifiability".

The formalization proves the conclusions directly. On five taxa, the CFs of the bad diamond I are
functions of `x = γ(1 - e^{-t₀})`, `y = (1-γ)(1 - e^{-t₁})` and `t₁₁` ([`Snaq.badDiamond5_reparam`](../../Snaq/Identifiability/FiveTaxa.lean#L98)),
which they determine ([`Snaq.badDiamond5_reparam_identifiable`](../../Snaq/Identifiability/FiveTaxa.lean#L124)), and `(γ, t₀, t₁, t₁₁)` is not
identifiable ([`Snaq.badDiamond5_not_identifiable`](../../Snaq/Identifiability/FiveTaxa.lean#L140)). On `n` taxa every parameter of a cycle with
`k ≥ 5` is identifiable ([`Snaq.cycle_identifiable`](../../Snaq/Identifiability/Parameters.lean#L72)), and so are those of a good diamond, where the
paper's third case (large subtrees opposite each other) holds off a null set and fails on it
([`Snaq.fourCycle_identifiable`](../../Snaq/Identifiability/Parameters.lean#L186), [`Snaq.fourCycle_identifiable_of_opposite`](../../Snaq/Identifiability/Parameters.lean#L311), [`Snaq.diamondD_null`](../../Snaq/Identifiability/Parameters.lean#L446),
[`Snaq.fourCycle_not_identifiable_of_diamondD`](../../Snaq/Identifiability/Parameters.lean#L467)).

### E15. The bad diamond II: five equations or six (S1 Text, §3.2, l. 2423-2426 and 2436-2438)

For a bad diamond II, S1 Text says that "6 parameters are needed around the hybridization and we
found only 5 algebraically independent equations"; in the argument for `k = 5` it says that a bad
diamond II "originally provided 6 algebraically independent equations". Five is right: the CFs of a
bad diamond II are functions of five quantities of its parameters ([`Snaq.badDiamond2_reparam`](../../Snaq/Identifiability/Reparametrization.lean#L208)), and
with `t₁₃ = 0` the other five parameters are identifiable where `diamondD ≠ 0`
([`Snaq.badDiamond2_identifiable`](../../Snaq/Identifiability/Parameters.lean#L745)). The `k = 5` argument needs only these. With `t₁₃ = 0`, as the
main text fixes it for the search, parameters of the model reproduce the CFs of only about 9% of
the bad diamonds II drawn with uniform parameters (checked numerically, not formalized), as Allman,
Baños, Garrote-López and Rhodes (2024, §6) find about 7% for the good triangle with `t₁₂ = 0`.

### E16. Internal edges of a tree (S1 Text, §4, l. 2576)

"There are `2n - 3` internal tree edges on `n` taxa, so there are `N₄ = 2n - 3` ways to propose an
NNI". An unrooted binary tree on `n ≥ 3` taxa has `2n - 3` edges, of which `n - 3` are internal
([`Snaq.card_internal_sides`](../../Snaq/Search.lean#L63): its `2(n - 3)` sides of nontrivial splits, two per internal edge). Only
the search's limits are affected.

### E17. Typos

- Fig. 5's caption (l. 627) calls the subtrees of a good triangle `n₁, n₂, n₃`; the figure and the
  text (l. 695) use `n₀, n₁, n₂`.
- The simulated networks (main text, l. 858) are listed as `(n, h) = (6,1), (6,2), (10,1), (15,3)`;
  the network on 10 taxa has two hybridizations (Fig. S5(c), and l. 871, "On 10 and 15 taxa, both
  networks also had a diamond"; [`Snaq.simNet10_spec`](../../Snaq/Figures/SimulatedNetworks.lean#L280)).
- Table S1: the second block, labelled `ABDE`, is `ABCE`; the third block is `ABDE`, and its
  quartets are `AB|DE`, `AD|BE`, `AE|BD`; the quartets of the fifth block are `BC|DE`, `BD|CE`,
  `BE|CD`. Table S2: the second block, labelled `ABDE`, is `ABCE`. The formulas are right
  ([`Snaq.badDiamond5_quartetCF`](../../Snaq/FiveTaxa/BadDiamond5.lean#L1083), [`Snaq.fiveTaxonTree_quartetCF`](../../Snaq/FiveTaxa/FiveTaxonTree.lean#L822)), and so is the order
  `c₁, …, c₁₅` of S1 Text, §3.1 ([`Snaq.quartets15`](../../Snaq/Defs.lean#L618)).
- S1 Text, §5: the formulas headed `Ψ₁` are those of the network drawn as `Ψ₂`, and conversely;
  the numbers follow the figure ([`Snaq.psiAlpha_quartetCF`](../../Snaq/TriplesQuartets.lean#L64), [`Snaq.psiBeta_quartetCF`](../../Snaq/TriplesQuartets.lean#L91)). The value
  `0.914114` is `0.9141146` truncated. At the printed parameters the first four CFs of the two
  networks agree to within `10⁻⁶`, not exactly, since the parameters are rounded
  ([`Snaq.psiAlpha_psiBeta_values`](../../Snaq/TriplesQuartets.lean#L113)); the fifth differs.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| S1 Text, §2.2, sufficient conditions for `k = 3` (E13) | at least two of the cycle's subtrees have two taxa or more | the 3-cycle of [`Snaq.threeCycle_detectable_printed_false`](../../Snaq/Identifiability/Detection.lean#L332) | [`Snaq.threeCycle_detectable`](../../Snaq/Identifiability/Detection.lean#L154) (hypothesis `hbig`) |
| S1 Text, §1.2, Subnetwork 1 "type 1" (E3) | `CF_{AB\|CD} ≥ 1/3`, i.e. `t₁ + t̃₁ ≥ 0` | [`Snaq.network1_not_treelike`](../../Snaq/Identifiability/FourTaxa.lean#L125) | [`Snaq.network1_treelike_iff`](../../Snaq/Identifiability/FourTaxa.lean#L182) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| S1 Text, §2.1: the 5-taxon network is identifiable from the tree "provided that `t₀ > 0`, `t₁ > 0`, `t₁₁ < ∞` and `γ ∈ (0,1)`" | `t₁ > 0`, `t₁₁ < ∞`, `γ < 1`: the CFs of `ABCD` already differ when `γ > 0` and `t₀ > 0` | [`Snaq.badDiamond5_ne_fiveTaxonTree`](../../Snaq/Identifiability/FiveTaxa.lean#L48) assumes `γ > 0` and `t₀ > 0` only |
| S1 Text, §2.2, sufficient conditions for `k = 4` and `k = 5` | the inequality `γ(1-e^{-t₃}) ≠ (1-γ)((1-e^{-t₁})+(1-e^{-t₂}))` and its analogue for `k = 5`, and for `k = 5` the positivity of `t₂` | [`Snaq.fourCycle_detectable`](../../Snaq/Identifiability/Detection.lean#L408) and [`Snaq.fiveCycle_detectable`](../../Snaq/Identifiability/Detection.lean#L421) keep the paper's hypotheses; their argument, and that of [`Snaq.cycle_detectable`](../../Snaq/Identifiability/Detection.lean#L438) for every `k ≥ 4`, uses `γ ∈ (0, 1)` and `t₀, t₁ > 0` (`Ω.edgeLen 1`, `Ω.edgeLen 2`) only |
| S1 Text, §2.2: `t₁₀, t₁₁, t₁₂ < ∞` and the analogues for `k = 4, 5` | lengths are real numbers | always true in the formalization |

## 6. How the formalization reads the paper

- **Networks.** `Snaq.Net X` is a rooted binary level-1 network on the taxa `X`, built from its
  root: leaves, tree nodes with two child edges, and the top nodes of cycles, each with its two sides
  down to the hybrid node. The model is the library's ([`Phylogenetics.Net`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Network/Level1/Defs.lean#L45)), copied into
  [`Snaq/Defs.lean`](../../Snaq/Defs.lean) for the Challenge ([`Snaq.Net.toPhylo`](../../Snaq/Model.lean#L29) maps one to the other and keeps the CFs).
  The Challenge states the results on `n` taxa on these terms; [`Snaq/Bridge/`](../../Snaq/Bridge) carries the cycles,
  A1, detection and identifiability across [`Snaq.Net.toPhylo`](../../Snaq/Model.lean#L29), a bijection.
- **Cycles.** A cycle `Ω` of a network has `Ω.size` nodes; its components are the sets of taxa below
  each node, numbered from `0` (below the hybrid node) around the cycle through the hybrid edge of
  `γ`. The paper's Fig. 5 numbers them from the node of the hybrid edge of `γ`: its `nⱼ` is the
  component `j + 1`, its `n_{k-1}` the component `0`. Its tree edges `t₀, …, t_{k-3}` are
  `Ω.edgeLen 1, …, Ω.edgeLen (k-2)`, its hybrid edges `t_{k-2}` (of `1 - γ`) and `t_{k-1}` (of `γ`)
  are `Ω.edgeLen (k-1)` and `Ω.edgeLen 0`.
- **Semi-directed networks.** The paper's networks are semi-directed: the root's position is
  unknown. On four and five taxa each is the family of its rooted networks, one for each edge that
  can hold the root and each point of it, and the theorems hold for every member of the family. On
  `n` taxa the statements are about one rooted network; [`Snaq.quartetCF_root_invariant`](../../Snaq/Identifiability/RootInvariance.lean#L569) shows that
  the CFs depend only on the semi-directed network.
- **Parameters.** Lengths and `γ` are real numbers, so `t < ∞` always holds. The CF formulas hold
  for all real values. A1 ([`Snaq.A1`](../../Snaq/Identifiability/Defs.lean#L96)) is the paper's: `γ ∈ (0,1)` and positive tree edges, with
  hybrid edges of length `≥ 0`, distinct taxa, and the root not on two parallel hybrid edges (a
  2-cycle at the root has an empty component). [`Snaq.A1Pos`](../../Snaq/Identifiability/Defs.lean#L102) also asks hybrid edges to be positive:
  the non-identifiability of 2-cycles, of 3-cycles, of the bad diamond II and of the good diamond on
  the zero set of [`diamondD`](../../Snaq/Identifiability/Parameters.lean#L170) is stated there, where the curve of parameters with the same CFs stays in A1 near
  `γ`. For 3-cycles the two hybrid edges move in opposite directions along that curve, so with both
  of length `0` it leaves A1 on both sides; for the bad diamond II they move together, and the
  statement is expected under A1 alone. The
  sufficient conditions of S1 Text, §2.2, are stated for any parameters of the model that satisfy
  them ([`Snaq.Stochastic`](../../Snaq/Identifiability/Defs.lean#L116): lengths `≥ 0`, `γ ∈ [0, 1]`).
- **Detection and identifiability.** For a cycle `Ω` of `N`, the network without the hybridization,
  `N'`, is read as a network whose cycle has the same components and `γ ∈ {0, 1}`, with the other
  parameters in A1 ([`Snaq.A1Without`](../../Snaq/Identifiability/Defs.lean#L108)). `Snaq.Detectable N Ω`: no such network, of any shape, has the
  quartet CFs of `N` (on four distinct taxa, [`Snaq.SameCFs`](../../Snaq/Identifiability/Defs.lean#L142)); [`Snaq.Undetectable`](../../Snaq/Identifiability/Defs.lean#L157): one of the same
  shape as `N` has them. [`Snaq.NotIdentifiable`](../../Snaq/Identifiability/Defs.lean#L164): another network of the same shape, under A1, has the
  same CFs and another `γ`. The identifiability theorems say that any network under A1, of any
  shape, whose cycle has the same components and which has the same CFs has the same parameters of
  the cycle.
- **Generic statements.** Where the paper says "generically", the theorems hold for every
  parameter of A1, or off an explicit set of measure zero ([`Snaq.threeCycle_conditions_null`](../../Snaq/Identifiability/Detection.lean#L348),
  [`Snaq.diamondD_null`](../../Snaq/Identifiability/Parameters.lean#L446)); where a statement fails on a set of positive measure, the theorems give an
  open set. A good diamond with large opposite subtrees is identifiable exactly where
  `diamondD = (1-γ)((1-e^{-t₁})+(1-e^{-t₂})) - γ((1-e^{-t₃})+(1-e^{-t₀}))` (in the formalization,
  `(1-γ)((1-x₂)+(1-x₃)) - γ((1-x₀)+(1-x₁))` with `xₘ = e^{-Ω.edgeLen m}`) does not vanish: on its
  zero set a curve of parameters gives the same CFs ([`Snaq.fourCycle_not_identifiable_of_diamondD`](../../Snaq/Identifiability/Parameters.lean#L467)).
  A bad diamond II with `t₁₃ = 0` is identifiable where `diamondD ≠ 0`
  ([`Snaq.badDiamond2_identifiable`](../../Snaq/Identifiability/Parameters.lean#L745)); on the zero set it is not (checked numerically; not stated in
  Lean, where the witness of the good diamond changes `t₁₃`).
- **Infinite lengths.** `t_b = ∞` (main text, l. 592-594) is the limit `t → ∞`
  ([`Snaq.detect_infinite_branch`](../../Snaq/Identifiability/Detection.lean#L473)); `t_b = 0` is a length `0` ([`Snaq.detect_zero_branch`](../../Snaq/Identifiability/Detection.lean#L451)).
- **The pair separation.** The tool for the `n`-taxon results is the probability that two taxa of a
  component reach the cycle apart ([`Snaq.pairSep`](../../Snaq/Components/Defs.lean#L47)), and for the component of the root the number
  [`Snaq.rootPairSep`](../../Snaq/Components/Defs.lean#L81) that plays its role (E12). The quartet CFs with at most two taxa per component
  are a closed form in `γ`, the lengths of the cycle and these numbers ([`Snaq.pairCycleCF`](../../Snaq/Components/Defs.lean#L118),
  [`Snaq.quartetCF_eq_pairCycleCF`](../../Snaq/Components/Pairs.lean#L52)), proved from the library's CFs of the components of a cycle
  ([`Phylogenetics.nmsc_quartetCF`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/NMSC/Level1/Cycle.lean#L873)).
- **Quartet CFs.** `N.quartetCF a b c e` is the probability that the unrooted gene tree of one
  lineage from each of `a, b, c, e` has the split `ab|ce`. The taxa are `Fin 4` (`A, …, D`) or
  `Fin 5` (`A, …, E`) in the examples; [`Snaq.Net.cf15`](../../Snaq/Defs.lean#L624) lists the 15 CFs of five taxa in the order of
  S1 Text, §3.1.
- **Independence of quartets.** The Discussion's statement is read on rooted binary networks with
  the joint law of the two displayed quartets ([`Snaq.nmscJointCF`](../../Snaq/Discussion/Independence/Defs.lean#L69)), in its two readings (E8).
- **The pseudolikelihood.** [`Snaq.pseudolikelihood`](../../Snaq/Pseudolikelihood.lean#L49) is `∏ₛ CF_{q₁}^{X₁} CF_{q₂}^{X₂} CF_{q₃}^{X₃}`;
  [`Snaq.prob_quartets_eq`](../../Snaq/Pseudolikelihood.lean#L102) is the probability of the observed quartets of independent gene trees.
  [`Snaq.maxPseudolikelihood_mono`](../../Snaq/Pseudolikelihood.lean#L218) reads "the pseudolikelihood can only improve when hybridizations
  are added" as monotonicity of the maximum over nested classes of networks.
- **The search.** `Snaq.couponThreshold N = N Σᵢ₌₁ᴺ 1/i + √(π/6) N`; S1 Text rounds `f(8) = 27.53…`
  up to `28` ([`Snaq.couponThreshold_eight`](../../Snaq/Search.lean#L34)).

Corrections of statements of the paper (obvious misprints, formalized in their corrected form, and
the false statements, formalized with a counterexample and, where there is one, the correct
version):

- Network 3 and Subnetwork 3, the labels of two CFs (E9); Subnetwork 3, a sign (E10);
- Fig. 1's outgroups (E1) and the count of 4-taxon networks (E2): the correct sets;
- Subnetwork 1, Fig. S1 and the main text's claim on `k = 3` on four taxa (E3): the identity for all
  reals, the counterexamples, and the exact condition;
- taxon sampling (E4): the counterexample;
- 3-cycles with two one-taxon subtrees (E5): the case that holds, and both conditions of the case
  that fails;
- the good triangle (E6): the counterexample, and the statement that it is at most 2-to-1;
- the starting branch length (E7): [`Snaq.initialLength`](../../Snaq/Pseudolikelihood.lean#L147) proves the corrected inverse,
  [`Snaq.initialLength_printed`](../../Snaq/Pseudolikelihood.lean#L159) refutes the printed one;
- the independence of quartets (E8): both readings;
- the claim of S1 Text, §2.1, on all 5-taxon networks (E11): the counterexample, on `n` taxa too;
- the sufficient conditions for `k = 3` (E13): with the missing hypothesis, and the counterexample
  without it;
- the count of internal edges (E16): the correct count;
- Tables S1, S2 and S1 Text, §5 (E17): the right labels.

## 7. Departures from the paper's proofs

Where the paper gives an argument, the formal proof follows it; the route check
([`scripts/route_check.py`](../../scripts/route_check.py), run in CI) compares the results that each proof uses with those that the
paper's argument cites. The paper gives no argument for its claims on `n` taxa beyond the counts of
Macaulay2 computations, nor for the good triangle (E6), the root invariance on `n` taxa ("We already
know") or the independence of quartets ("It can be shown"): their proofs are the formalization's
own, or, for the root invariance, Baños 2019's. The departures:

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| `snaq:par5`: `x`, `y`, `t₁₁` of the 5-taxon bad diamond I are identifiable | counts algebraically independent equations with Macaulay2 and reads off generic identifiability | proves from CF differences that `x`, `y`, `t₁₁` are determined | the count gives finitely many solutions, not identifiability | E14 |
| `snaq:parK`: the parameters of an `n`-taxon cycle are identifiable (`k ≥ 5`, good diamonds) | counts algebraically independent equations with Macaulay2, then extracts subnetworks | inverts the CFs of the components ([`Snaq.cycle_identifiable`](../../Snaq/Identifiability/Parameters.lean#L72) and the diamonds) | the count gives finitely many solutions, not identifiability | E14 |
| `snaq:idnReduce`: hybridizations inside a subnetwork of two taxa | removes them as cycles of type 1 (Subnetworks 1, 2, 4) with a transformed length | replaces every subnetwork holding two of the taxa by the separation of its pair | for the component of the root the transformed length can be negative, so that no edge of length `≥ 0` gives the CFs, and the results for networks under A1 do not apply | E12 |

The non-identifiability halves of `snaq:par5` and `snaq:parK` (fewer independent equations than
parameters) and the sufficient conditions for detection of S1 Text, §2.2, rest on Macaulay2
computations that the paper does not show; their proofs (curves of parameters with the same CFs;
one quartet with a taxon in each of four components, for every `k ≥ 4`) are the formalization's
own.

Each is also recorded in the docstring of its result and in
[`route_differences.tsv`](route_differences.tsv).

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean). Every result depends only on the axioms [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
[`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| adr11:4taxa: Allman, Degnan, Rhodes 2011, Section 4.1 | [`External.AllmanDegnanRhodes2011.section4_1`](../../Snaq/External/AllmanDegnanRhodes2011/QuartetTrees.lean#L425) | none |
| snaq:multinomial: the probability of the quartets of independent gene trees | [`Snaq.prob_quartets_eq`](../../Snaq/Pseudolikelihood.lean#L102) | none |
| snaq:treeCF: quartet CFs of a species tree | [`Snaq.quartetTree_quartetCF`](../../Snaq/Quartets/QuartetTree.lean#L52) | [`External.AllmanDegnanRhodes2011.section4_1`](../../Snaq/External/AllmanDegnanRhodes2011/QuartetTrees.lean#L425) |
| snaq:treeCF, for all real lengths | [`Snaq.quartetTree_quartetCF_all`](../../Snaq/Quartets/QuartetTree.lean#L164) | none |
| snaq:fig2CF: Fig. 2 | [`Snaq.figure2_quartetCF`](../../Snaq/Quartets/MainText.lean#L104) | none |
| snaq:fig3CF: Fig. 3 | [`Snaq.figure3_quartetCF`](../../Snaq/Quartets/MainText.lean#L117) | none |
| snaq:fig2tree: Fig. 2 and the tree | [`Snaq.figure2_eq_quartetTree`](../../Snaq/Quartets/MainText.lean#L128) | none |
| snaq:fig1: the taxa that can be outgroups | [`Snaq.fig1_canBeOutgroup_iff`](../../Snaq/Figures/Fig1.lean#L619) | none |
| snaq:five4: the 4-taxon networks with one hybridization | [`Snaq.fourTaxon_cycleTypes`](../../Snaq/Quartets/Count.lean#L74) | none |
| snaq:reduce4: 4-taxon networks with more hybridizations | [`Snaq.reduce4`](../../Snaq/Identifiability/Reduction.lean#L734) | none |
| snaq:rootinv: quartet CFs do not depend on the root | [`Snaq.quartetCF_root_invariant`](../../Snaq/Identifiability/RootInvariance.lean#L569) | none |
| snaq:undetect4: Network 2 is tree-like | [`Snaq.network2_treelike`](../../Snaq/Identifiability/FourTaxa.lean#L44) | none |
| snaq:undetect4: Network 4 is tree-like | [`Snaq.network4_treelike`](../../Snaq/Identifiability/FourTaxa.lean#L67) | none |
| snaq:undetect4: Network 5 is tree-like | [`Snaq.network5_treelike`](../../Snaq/Identifiability/FourTaxa.lean#L103) | none |
| snaq:undetect4: Network 1, exactly when | [`Snaq.network1_treelike_iff`](../../Snaq/Identifiability/FourTaxa.lean#L182) | none |
| snaq:undetect4: Network 1, a counterexample | [`Snaq.network1_not_treelike`](../../Snaq/Identifiability/FourTaxa.lean#L125) | none |
| snaq:detect4: the 4-cycle is detectable | [`Snaq.network3_detectable`](../../Snaq/Identifiability/FourTaxa.lean#L233) | none |
| snaq:diamond4: the CFs of the diamonds | [`Snaq.diamond4_cf`](../../Snaq/Identifiability/FourTaxa.lean#L270) | none |
| snaq:diamond4: indistinguishable | [`Snaq.diamond4_indistinguishable`](../../Snaq/Identifiability/FourTaxa.lean#L327) | none |
| snaq:diamond4: x identifiable | [`Snaq.diamond4_x_identifiable`](../../Snaq/Identifiability/FourTaxa.lean#L342) | none |
| snaq:diamond4: (γ, t₁, t₂) not identifiable | [`Snaq.diamond4_not_identifiable`](../../Snaq/Identifiability/FourTaxa.lean#L353) | none |
| snaq:detectN: 2-cycles | [`Snaq.twoCycle_not_detectable`](../../Snaq/Identifiability/Detection.lean#L60) | none |
| snaq:detectN: 3-cycles with one taxon below the hybrid node | [`Snaq.threeCycle_hybridSingle_not_detectable`](../../Snaq/Identifiability/Detection.lean#L73) | none |
| snaq:detectN: 3-cycles with large hybrid component, detectable | [`Snaq.threeCycle_hybridLarge_detectable`](../../Snaq/Identifiability/Detection.lean#L87) | none |
| snaq:detectN: 3-cycles with large hybrid component, undetectable | [`Snaq.threeCycle_hybridLarge_not_detectable`](../../Snaq/Identifiability/Detection.lean#L130) | none |
| snaq:detectN: cycles of size 4 or more | [`Snaq.cycle_detectable`](../../Snaq/Identifiability/Detection.lean#L438) | none |
| snaq:detectN: taxon sampling | [`Snaq.taxonSampling_detects`](../../Snaq/Identifiability/Detection.lean#L385) | none |
| snaq:detectN: a zero branch length | [`Snaq.detect_zero_branch`](../../Snaq/Identifiability/Detection.lean#L451) | none |
| snaq:detectN: an infinite branch length | [`Snaq.detect_infinite_branch`](../../Snaq/Identifiability/Detection.lean#L473) | none |
| snaq:parK: cycles of size 5 or more | [`Snaq.cycle_identifiable`](../../Snaq/Identifiability/Parameters.lean#L72) | none |
| snaq:parK: the good diamond | [`Snaq.fourCycle_identifiable`](../../Snaq/Identifiability/Parameters.lean#L186) | none |
| snaq:parK: the good diamond, opposite components | [`Snaq.fourCycle_identifiable_of_opposite`](../../Snaq/Identifiability/Parameters.lean#L311) | none |
| snaq:parK: the zero set of diamondD is null | [`Snaq.diamondD_null`](../../Snaq/Identifiability/Parameters.lean#L446) | none |
| snaq:parK: the good diamond on the zero set of diamondD | [`Snaq.fourCycle_not_identifiable_of_diamondD`](../../Snaq/Identifiability/Parameters.lean#L467) | none |
| snaq:parK: bad diamond I | [`Snaq.badDiamond1_not_identifiable`](../../Snaq/Identifiability/Parameters.lean#L688) | none |
| snaq:parK: bad diamond II | [`Snaq.badDiamond2_not_identifiable`](../../Snaq/Identifiability/Parameters.lean#L725) | none |
| snaq:paramsN: 2-cycles | [`Snaq.twoCycle_not_identifiable`](../../Snaq/Identifiability/Parameters.lean#L815) | none |
| snaq:parK: 3-cycles | [`Snaq.threeCycle_not_identifiable`](../../Snaq/Identifiability/Parameters.lean#L825) | none |
| snaq:practical: the good triangle with t₁₂ = 0 is not identifiable | [`Snaq.goodTriangle_not_identifiable`](../../Snaq/Identifiability/GoodTriangle.lean#L980) | none |
| snaq:practical: the good triangle with t₁₂ = 0 is at most 2-to-1 | [`Snaq.goodTriangle_two_to_one`](../../Snaq/Identifiability/GoodTriangle.lean#L996) | none |
| snaq:practical: the good triangle with t₁₂ = 0 and γ known | [`Snaq.goodTriangle_eq_of_gamma`](../../Snaq/Identifiability/GoodTriangle.lean#L1018) | none |
| snaq:practical: bad diamond I, identifiable | [`Snaq.badDiamond1_identifiable`](../../Snaq/Identifiability/Parameters.lean#L575) | none |
| snaq:practical: bad diamond II with t₁₃ = 0 | [`Snaq.badDiamond2_identifiable`](../../Snaq/Identifiability/Parameters.lean#L745) | none |
| snaq:simnets: Fig. S5 (a) | [`Snaq.simNet6a_spec`](../../Snaq/Figures/SimulatedNetworks.lean#L202) | none |
| snaq:simnets: Fig. S5 (b) | [`Snaq.simNet6b_spec`](../../Snaq/Figures/SimulatedNetworks.lean#L233) | none |
| snaq:simnets: the network of 10 taxa | [`Snaq.simNet10_spec`](../../Snaq/Figures/SimulatedNetworks.lean#L280) | none |
| snaq:simnets: the network of 15 taxa | [`Snaq.simNet15_spec`](../../Snaq/Figures/SimulatedNetworks.lean#L328) | none |
| snaq:direction: the good diamond on five taxa | [`Snaq.goodDiamond5_quartetCF`](../../Snaq/FiveTaxa/GoodDiamond5.lean#L622) | none |
| snaq:direction: the direction is identifiable | [`Snaq.goodDiamond5_ne_badDiamond5`](../../Snaq/Identifiability/FiveTaxa.lean#L194) | none |
| snaq:init: the starting length | [`Snaq.initialLength`](../../Snaq/Pseudolikelihood.lean#L147) | none |
| snaq:init: the printed formula | [`Snaq.initialLength_printed`](../../Snaq/Pseudolikelihood.lean#L159) | none |
| snaq:hmono: more hybridizations | [`Snaq.maxPseudolikelihood_mono`](../../Snaq/Pseudolikelihood.lean#L218) | none |
| snaq:bucky: BUCKy's prior | [`Snaq.bucky_prior_one`](../../Snaq/Pseudolikelihood.lean#L231) | none |
| snaq:count4: C(n,4) ~ n⁴/24 | [`Snaq.choose_four_tendsto`](../../Snaq/Pseudolikelihood.lean#L169) | none |
| snaq:indep: quartets of two sets sharing at most one taxon, rooted networks | [`Snaq.quartets_independent`](../../Snaq/Discussion/Independence.lean#L75) | none |
| snaq:indep: quartets of two sets sharing at most one taxon | [`Snaq.net_quartets_independent`](../../Snaq/Discussion/Independence.lean#L114) | none |
| snaq:indep: the reading with the 4-taxon networks' internal edges fails | [`Snaq.quarnet_reading_fails`](../../Snaq/Discussion/Independence/Counterexample.lean#L957) | none |
| snaq:net1: Network 1 | [`Snaq.network1_quartetCF`](../../Snaq/Quartets/Network1.lean#L32) | none |
| snaq:net2: Network 2 | [`Snaq.network2_quartetCF`](../../Snaq/Quartets/Network2.lean#L30) | none |
| snaq:net3: Network 3 | [`Snaq.network3_quartetCF`](../../Snaq/Quartets/Network3.lean#L36) | none |
| snaq:net4: Network 4 | [`Snaq.network4_quartetCF`](../../Snaq/Quartets/Network4.lean#L31) | none |
| snaq:net5: Network 5 | [`Snaq.network5_quartetCF`](../../Snaq/Quartets/Network5.lean#L29) | none |
| snaq:sub1: Subnetwork 1 | [`Snaq.subnetwork1`](../../Snaq/Quartets/Subnetworks.lean#L41) | none |
| snaq:sub2: Subnetwork 2 | [`Snaq.subnetwork2`](../../Snaq/Quartets/Subnetworks.lean#L61) | none |
| snaq:sub3: Subnetwork 3 | [`Snaq.subnetwork3`](../../Snaq/Quartets/Subnetworks.lean#L79) | none |
| snaq:sub4: Subnetwork 4 | [`Snaq.subnetwork4`](../../Snaq/Quartets/Subnetworks.lean#L92) | none |
| snaq:sub1: Subnetwork 1 in a larger network, the pair below the hybrid node | [`Snaq.pairCycleCF_hybridPair`](../../Snaq/Components/TypeOne.lean#L129) | none |
| snaq:sub1: Subnetwork 1 in a larger network, as a quartet tree | [`Snaq.net1_treeCFs`](../../Snaq/Identifiability/Reduction.lean#L137) | none |
| snaq:sub2: Subnetwork 2 in a larger network | [`Snaq.pairSep_hybridLeaf`](../../Snaq/Components/Transformed.lean#L157) | none |
| snaq:sub2: Subnetwork 2 on a cycle of any size | [`Snaq.pairCycleCF_hybridSingle`](../../Snaq/Components/TypeOne.lean#L156) | none |
| snaq:sub2: Subnetwork 2 on a cycle of any size, the other side | [`Snaq.pairCycleCF_hybridSingle'`](../../Snaq/Components/TypeOne.lean#L172) | none |
| snaq:sub4: Subnetwork 4 in a larger network | [`Snaq.pairSep_twoCycle`](../../Snaq/Components/Transformed.lean#L137) | none |
| snaq:sub4: Subnetwork 4 on a cycle of any size | [`Snaq.pairCycleCF_twoPairs_hybrid`](../../Snaq/Components/TypeOne.lean#L209) | none |
| snaq:sub4: Subnetwork 4 on a cycle of any size, the other side | [`Snaq.pairCycleCF_twoPairs_hybrid'`](../../Snaq/Components/TypeOne.lean#L228) | none |
| snaq:morehyb: Fig. S1 (left) is tree-like | [`Snaq.figureS1Left_treelike`](../../Snaq/Identifiability/Reduction.lean#L975) | none |
| snaq:morehyb: Fig. S1 (left), not tree-like for some lengths | [`Snaq.figureS1Left_not_treelike`](../../Snaq/Identifiability/Reduction.lean#L1034) | none |
| snaq:morehyb: Fig. S1 (right) is tree-like | [`Snaq.figureS1Right_treelike`](../../Snaq/Identifiability/Reduction.lean#L1100) | none |
| snaq:morehyb: Fig. S1 (right), not tree-like for some lengths | [`Snaq.figureS1Right_not_treelike`](../../Snaq/Identifiability/Reduction.lean#L1147) | none |
| snaq:morehyb: a quartet of the network of 15 taxa | [`Snaq.simNet15_quartetCF`](../../Snaq/Figures/ExtractedQuartet.lean#L142) | none |
| snaq:net5taxa: Table S1 | [`Snaq.badDiamond5_quartetCF`](../../Snaq/FiveTaxa/BadDiamond5.lean#L1083) | none |
| snaq:net5taxa: Table S2 | [`Snaq.fiveTaxonTree_quartetCF`](../../Snaq/FiveTaxa/FiveTaxonTree.lean#L822) | none |
| snaq:id5: the network is identifiable from the tree | [`Snaq.badDiamond5_ne_fiveTaxonTree`](../../Snaq/Identifiability/FiveTaxa.lean#L48) | none |
| snaq:id5all: the CFs of a 3-cycle on five taxa | [`Snaq.threeCycle5_quartetCF`](../../Snaq/FiveTaxa/ThreeCycle5.lean#L1113) | none |
| snaq:id5all: a 3-cycle with the CFs of a tree | [`Snaq.threeCycle5_eq_fiveTaxonTree`](../../Snaq/Identifiability/FiveTaxa.lean#L238) | none |
| snaq:id5all: a 3-cycle not identifiable from the tree | [`Snaq.threeCycle5_not_identifiable`](../../Snaq/Identifiability/FiveTaxa.lean#L268) | none |
| snaq:inv: invariants of the tree | [`Snaq.fiveTaxonTree_invariants`](../../Snaq/Identifiability/FiveTaxa.lean#L65) | none |
| snaq:inv: invariants of the network | [`Snaq.badDiamond5_invariants`](../../Snaq/Identifiability/FiveTaxa.lean#L85) | none |
| snaq:par5: the reparametrization | [`Snaq.badDiamond5_reparam`](../../Snaq/Identifiability/FiveTaxa.lean#L98) | none |
| snaq:par5: (x, y, t₁₁) identifiable | [`Snaq.badDiamond5_reparam_identifiable`](../../Snaq/Identifiability/FiveTaxa.lean#L124) | none |
| snaq:par5: (γ, t₀, t₁, t₁₁) not identifiable | [`Snaq.badDiamond5_not_identifiable`](../../Snaq/Identifiability/FiveTaxa.lean#L140) | none |
| snaq:idnReduce: the CFs through the pair separations | [`Snaq.quartetCF_eq_pairCycleCF`](../../Snaq/Components/Pairs.lean#L52) | none |
| snaq:idnReduce: the CFs through the subnetworks | [`Snaq.quartetCF_eq_sum_subnet`](../../Snaq/Components/Pairs.lean#L143) | none |
| snaq:idnReduce: one taxon of a subnetwork | [`Snaq.quartetCF_eq_punch_leaf`](../../Snaq/Components/Pairs.lean#L153) | none |
| snaq:idnReduce: the separation is positive | [`Snaq.pairSep_pos`](../../Snaq/Identifiability/Reduction.lean#L72) | none |
| snaq:idnReduce: the separation is at most the stem's | [`Snaq.pairSep_le_exp`](../../Snaq/Identifiability/Reduction.lean#L82) | none |
| snaq:idnReduce: the separation of the root's component can exceed 1 | [`Snaq.rootPairSep_gt_one`](../../Snaq/Identifiability/Reduction.lean#L208) | none |
| snaq:idnK: k = 3 | [`Snaq.threeCycle_detectable`](../../Snaq/Identifiability/Detection.lean#L154) | none |
| snaq:idnK: k = 3, the printed conditions | [`Snaq.threeCycle_detectable_printed_false`](../../Snaq/Identifiability/Detection.lean#L332) | none |
| snaq:idnK: k = 3, the conditions hold almost everywhere | [`Snaq.threeCycle_conditions_null`](../../Snaq/Identifiability/Detection.lean#L348) | none |
| snaq:idnK: k = 4 | [`Snaq.fourCycle_detectable`](../../Snaq/Identifiability/Detection.lean#L408) | none |
| snaq:idnK: k = 5 | [`Snaq.fiveCycle_detectable`](../../Snaq/Identifiability/Detection.lean#L421) | none |
| snaq:parK: 3-cycles, six quantities | [`Snaq.threeCycle_reparam`](../../Snaq/Identifiability/Reparametrization.lean#L87) | none |
| snaq:parK: bad diamond II, five quantities | [`Snaq.badDiamond2_reparam`](../../Snaq/Identifiability/Reparametrization.lean#L208) | none |
| snaq:parK: bad diamond I, three quantities | [`Snaq.badDiamond1_reparam`](../../Snaq/Identifiability/Parameters.lean#L492) | none |
| snaq:parLevel1: the separation across a tree node | [`Snaq.pairSep_tree`](../../Snaq/Identifiability/Parameters.lean#L882) | none |
| snaq:parLevel1: the stem of a subnetwork | [`Snaq.stem_eq_of_cyclePairSep`](../../Snaq/Identifiability/Parameters.lean#L947) | none |
| snaq:parLevel1: the results apply to the untransformed length | [`Snaq.cycle_stem_identifiable`](../../Snaq/Identifiability/Parameters.lean#L967) | none |
| snaq:irrelevant: the lengths next to single taxa | [`Snaq.irrelevant_lengths`](../../Snaq/Identifiability/Parameters.lean#L841) | none |
| snaq:irrelevant: bad diamond I | [`Snaq.badDiamond1_irrelevant`](../../Snaq/Identifiability/Reparametrization.lean#L261) | none |
| snaq:search: the limit for N = 8 | [`Snaq.couponThreshold_eight`](../../Snaq/Search.lean#L34) | none |
| snaq:search: n - 3 internal edges | [`Snaq.card_internal_sides`](../../Snaq/Search.lean#L63) | none |
| snaq:yu: Ψ₁ | [`Snaq.psiAlpha_quartetCF`](../../Snaq/TriplesQuartets.lean#L64) | none |
| snaq:yu: Ψ₂ | [`Snaq.psiBeta_quartetCF`](../../Snaq/TriplesQuartets.lean#L91) | none |
| snaq:yu: the values | [`Snaq.psiAlpha_psiBeta_values`](../../Snaq/TriplesQuartets.lean#L113) | none |

The route check passes: every proof uses the results that the paper's proof cites, except the
differences recorded in [`route_differences.tsv`](route_differences.tsv), each with its reason.

## 9. Not formalized

- **The method.** The heuristic search (moves, their neighbourhoods, the stopping rule) beyond the
  arithmetic of its limits; the use of BUCKy's concordance factors beyond the arithmetic of its
  prior; the software.
- **Experiments.** The simulations and the analysis of the swordtail and platyfish data. The
  networks of the simulations are formalized (Fig. S5, `snaq:simnets`).
- **Context.** The citations listed at the end of Section 2.

## 10. The paper in the literature

The search was made on 2026-11-24: the works the paper cites, citation searches on the paper and on
the later identifiability papers, arXiv, PubMed and Crossref, the PLOS article page (for
corrections) and C. Ané's publication list. The works below were read in full where they bear on the
paper's claims (Baños 2019; Allman, Baños, Garrote-López, Rhodes 2024, both its arXiv v1 and the
published version; Ané et al. 2024; Allman, Baños, Rhodes 2019; Xu, Ané 2023; Solís-Lemus, Coen,
Ané 2020), and otherwise from their abstracts. The paper has no erratum: none on its PLOS page,
none in Crossref, none on the authors' pages.

### Before the paper

- Quartet CFs of species trees under the coalescent: Allman, Degnan, Rhodes 2011 (J. Math. Biol.
  62:833, <https://doi.org/10.1007/s00285-010-0355-7>), which the paper cites for them (Section 2).
- Gene trees within networks: Meng and Kubatko 2009 (Theor. Popul. Biol. 75:35,
  <https://doi.org/10.1016/j.tpb.2008.10.004>) model hybridization with incomplete lineage sorting;
  Yu, Degnan and Nakhleh 2012 (PLoS Genet. 8:e1002660,
  <https://doi.org/10.1371/journal.pgen.1002660>) compute the probabilities of rooted gene trees on a
  network. The paper's model is theirs, with unrooted quartets in place of rooted gene trees.
- Likelihood methods: Yu, Dong, Liu and Nakhleh 2014 (PNAS 111:16448,
  <https://doi.org/10.1073/pnas.1407950111>), full likelihood of networks in PhyloNet; Strimmer and
  Moulton 2000 (Mol. Biol. Evol. 17:875), without incomplete lineage sorting. Pseudolikelihood for
  species trees: MP-EST, Liu, Yu and Edwards 2010 (BMC Evol. Biol. 10:302,
  <https://doi.org/10.1186/1471-2148-10-302>), from rooted triples.
- Combinatorial work on level-1 networks and quartets: Gambette, Berry and Paul 2012 (J. Bioinform.
  Comput. Biol. 10:1250004); Keijsper and Pendavingh 2014 (Bull. Math. Biol. 76:2517,
  <https://doi.org/10.1007/s11538-014-0022-z>), which reconstructs a level-1 network from its
  quartets and which the paper does not cite; Huber, Linz, Moulton and Wu, "Spaces of phylogenetic
  networks from generalized nearest-neighbor interchange operations" (J. Math. Biol. 72:699, online
  2015-06-03, <https://doi.org/10.1007/s00285-015-0899-7>), on the moves that connect level-1
  networks, which the paper cites for its search; Pardi and Scornavacca 2015 (PLoS Comput. Biol.
  11:e1004135), on networks that no tree-based score distinguishes.
- No derivation of the quartet CFs of 4-taxon networks earlier than the paper's was found; earlier
  computations concern rooted gene trees or site patterns.

### Concurrent work

- Yu and Nakhleh 2015, "A maximum pseudo-likelihood approach for phylogenetic networks" (BMC
  Genomics 16(Suppl 10):S10, online 2015-10-02, <https://doi.org/10.1186/1471-2164-16-S10-S10>): a
  pseudolikelihood of rooted networks from rooted triples, which "are not always uniquely encoded by
  a set of rooted triples". The paper learned of it after submission and compares the two in S1
  Text, §5, with two of its networks.
- Solís-Lemus, Yang and Ané 2016 (Syst. Biol. 65:843, <https://doi.org/10.1093/sysbio/syw030>), with
  both of the paper's authors: species tree methods can be inconsistent under gene flow.
- Other network methods of 2016 (TriLoNet, Oldman et al., Mol. Biol. Evol. 33:2151; Bayesian
  inference, Wen, Yu and Nakhleh, PLoS Genet. 12:e1006006) use other data or models. No other
  quartet-based pseudolikelihood method of 2015-2016 was found.

### Since the paper

- **Implementation.** PhyloNetworks, Solís-Lemus, Bastide and Ané 2017 (Mol. Biol. Evol. 34:3292,
  <https://doi.org/10.1093/molbev/msx235>), and SNaQ.jl, Kolbow et al. 2026 (Bioinformatics
  42(6):btag289, <https://doi.org/10.1093/bioinformatics/btag289>), which makes the method faster
  without changing its model.
- **Topology.** Baños 2019 (Bull. Math. Biol. 81:494, <https://doi.org/10.1007/s11538-018-0485-4>)
  gives formal arguments for the reduction to induced 4-taxon networks, including networks whose
  induced 4-taxon networks do not contain the root, which the paper leaves unaddressed; proves that
  quartet CFs do not depend on the root; proves that, for generic parameters, quartet CFs identify
  the semi-directed topology of a level-1 network with its 2- and 3-cycles contracted and its
  4-cycles undirected; and shows that the CFs of a 4-taxon network with a `3₂`-cycle need not be
  those of a tree (E3). Allman, Baños, Garrote-López and Rhodes 2024 (Bull. Math. Biol. 86:110,
  <https://doi.org/10.1007/s11538-024-01339-4>; arXiv:2401.06290), Thm. 19, identify the rest of
  the topology for generic parameters, with exceptions: 2-cycles; a 3-cycle with subtrees of sizes
  `(1, 1, n-2)` (never identifiable with the hybrid node above one taxon, E11; identifiable on one
  set of positive measure and not on another with the hybrid above the `n - 2` taxa, E5); the hybrid
  node of a 3-cycle with two subtrees of two taxa or more, which is identifiable only on part of the
  parameter space; and the hybrid node of a 4-cycle with four one-taxon subtrees. Their proof of
  Prop. 6(1) is the argument of [`Snaq.threeCycle5_quartetCF`](../../Snaq/FiveTaxa/ThreeCycle5.lean#L1113), for all `n`: the two one-taxon
  lineages fail to coalesce in the cycle with some probability `p`, and the cycle can be replaced by
  a tree whose edge towards the other taxa has that probability. Tiley, Liu and Solís-Lemus 2025
  (Evol. J. Linn. Soc. 4:kzaf019, <https://doi.org/10.1093/evolinnean/kzaf019>) prove that the
  hybrid node of a 4-cycle is generically identifiable for `n > 5` taxa and one hybridization, and
  extend it to more taxa through the reduction of Solís-Lemus, Coen and Ané (2020); they leave
  `n = 5` aside.
- **The paper's claims that later work confirms.** 2-cycles are never detectable (Allman, Baños,
  Garrote-López, Rhodes 2024, Lemma 4 and Cor. 5, "essentially given in" the paper; Ané et al. 2024,
  Thm. 4, for 2-blobs); the hybrid node of a 4-cycle is not identifiable from four taxa (Allman,
  Baños, Garrote-López, Rhodes 2024, Lemma 3) and is identifiable in large enough networks; the root
  is not identifiable from quartet CFs (Baños 2019; Ané et al. 2024, Prop. 3, for networks of any
  level).
- **Parameters.** Allman, Baños, Garrote-López and Rhodes 2024 (Thm. 30, Prop. 29) determine which
  numerical parameters are identifiable: all but the pendant edges, the inheritance probability and
  six edge lengths at each 3-cycle, and some lengths at 4-cycles, none in the two bad diamonds. They
  find the good triangle's parameterization 2-to-1 (E6), call the paper's parameter results local
  (E14), and note that the paper's arguments do not cover edges not adjacent to a cycle ("this
  omission is easily overcome") and that identifiable functions of non-identifiable parameters were
  "not explored".
- **Anomalies and tree-like CFs.** NANUQ, Allman, Baños and Rhodes 2019 (Algorithms Mol. Biol. 14:24,
  <https://doi.org/10.1186/s13015-019-0159-2>), gives the tree-like region of a `3₂`-cycle on four
  taxa, `CF_{AB|CD} ≥ CF_{AC|BD}` (E3), finds it to contain all but about 0.5% of random parameters,
  shows that all induced quartet CFs except those of 4-cycles are tree-like when every edge below a
  hybrid node with several descendants has length at least `log(5/4)` (Prop. 10), and gives a
  statistically consistent estimate of the topology of the larger cycles without a network search.
  Ané, Fogg, Allman, Baños and Rhodes 2024 (J. Math. Biol. 88:29,
  <https://doi.org/10.1007/s00285-024-02050-7>) prove that every 4-taxon network with a `3₂`-cycle is
  anomalous for some parameters (Thm. 8), and that its CFs are then those of a tree with a negative
  internal length (E3).
- **Beyond level 1.** Allman, Ané, Baños and Rhodes, "Beyond Level-1: Identifiability of a Class of
  Galled Tree-Child Networks" (Bull. Math. Biol. 87:166, 2025,
  <https://doi.org/10.1007/s11538-025-01545-8>), prove identifiability from quartet CFs for classes of
  networks of higher level.
- **Other methods.** Xu and Ané 2023 (J. Math. Biol. 86:12) study identifiability from average
  distances; PhyNEST (Kong, Swofford, Kubatko 2025, Syst. Biol. 74:53) uses site patterns; Wu and
  Solís-Lemus 2024 (Bioinform. Adv. 4:vbae014) detect 4-cycles with CF invariants.
- **Preprints.** Solís-Lemus, Coen and Ané (arXiv:2010.01758, 2020, not published) claim proofs of
  the paper's detectability and parameter statements; its Lemma 3, on which the extension to
  several cycles rests, is incorrect as stated (Allman, Baños, Garrote-López, Rhodes 2024, App. A).
  Cummings et al. (arXiv:2608.03544, 2026) claim that quintet CFs resolve part of what quartet CFs
  leave unidentified.

### Formalizations

No formalization of the paper or of quartet CFs of networks in another system (Coq/Rocq, Isabelle)
was found. In Lean, `lean4-phylogenetics`, the library this project builds on, formalizes the network
multispecies coalescent, the quartet CFs of species trees and the CFs of the components of a cycle;
`lean4-allman2011` formalizes Allman, Degnan, Rhodes 2011, and `lean4-banos2019` formalizes Baños
2019; this project uses both (Section 2).

## 11. What's next

### Open directions

- **The good triangle.** With `t₁₂ = 0` the parameterization is at most 2-to-1 (E6), with an explicit
  involution in `γ` ([`Snaq.goodTriangleGamma`](../../Snaq/Identifiability/GoodTriangle.lean#L80)). Allman, Baños, Garrote-López and Rhodes (2024, §6)
  state as open how to restrict the search to a space that is lower-dimensional and gives only CFs of
  stochastic parameters; their Prop. 37 gives a one-to-one complex parameterization once one length
  is fixed. The second preimage is a parameter vector only on part of the space (E6); a description
  of that part, or a choice of one of the two preimages by a sign condition that the involution
  exchanges, would give an identifiable parameterization like the paper's `(x, y, t₁₁)` for the bad
  diamond I.
- **Identifiable functions at the exceptional sets.** On the zero set of [`diamondD`](../../Snaq/Identifiability/Parameters.lean#L170) the good
  diamond with large opposite subtrees loses identifiability along a curve, and so does the bad
  diamond II with `t₁₃ = 0` (numerically). Which functions of the parameters stay identifiable there, and which estimates the
  search returns near that set, is open.
- **Independence of quartets.** The Discussion's suggestion, hypothesis tests from the independent
  quartets, needs the independence of more than two sets at once, and its reading (E8) decides which
  sets qualify.

### Simpler proofs

- **One computation for every CF formula.** The paper derives each network's CFs from its displayed
  trees and the tree CFs, and the 5-taxon CFs from the 4-taxon formulas, as the formalization does.
  One uniform computation gives them all at once: follow the four lineages from the leaves; until
  three of them are in one population only pairs can coalesce, and once three are together the
  three splits are equally likely by symmetry ([`Phylogenetics.quartetCF_eq_sum_subnet`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/NMSC/Level1/Context.lean#L459); the tactic
  `cf_prove`). It needs no list of displayed trees, no induced
  subnetworks and no transformed lengths. Checked in Lean, for every rooting of every network of the
  paper. For the networks with one hybridization, the theorems with the suffix `_direct`
  ([`Snaq.network1_quartetCF_direct`](../../Snaq/Quartets/Network1.lean#L175) to [`Snaq.network5_quartetCF_direct`](../../Snaq/Quartets/Network5.lean#L172),
  [`Snaq.figure2_quartetCF_direct`](../../Snaq/Quartets/MainText.lean#L271), [`Snaq.figure3_quartetCF_direct`](../../Snaq/Quartets/MainText.lean#L327),
  [`Snaq.psiAlpha_quartetCF_direct`](../../Snaq/TriplesQuartets.lean#L178), [`Snaq.psiBeta_quartetCF_direct`](../../Snaq/TriplesQuartets.lean#L233)) state the paper's CFs with this
  proof, outside the chain of the paper's proofs, which goes through the displayed trees
  ([`Snaq.quartetCF_eq_displayed`](../../Snaq/Quartets/Displayed.lean#L747), [`Snaq.quartetCF_eq_displayed₂`](../../Snaq/Quartets/Displayed.lean#L838)). So do, for the 5-taxon networks,
  [`Snaq.badDiamond5_quartetCF_direct`](../../Snaq/FiveTaxa/BadDiamond5.lean#L1996), [`Snaq.fiveTaxonTree_quartetCF_direct`](../../Snaq/FiveTaxa/FiveTaxonTree.lean#L1541),
  [`Snaq.threeCycle5_quartetCF_direct`](../../Snaq/FiveTaxa/ThreeCycle5.lean#L2026) and [`Snaq.goodDiamond5_quartetCF_direct`](../../Snaq/FiveTaxa/GoodDiamond5.lean#L1069), outside the chain
  of the paper's proofs, which goes through the 4-taxon networks induced on the 4-taxon sets
  ([`Snaq.quartetCF_of_induced`](../../Snaq/Quartets/Induced.lean#L382)).
- **Identifiability on five taxa from single differences.** The paper decides the 5-taxon cases with
  Macaulay2. Single CFs decide them: the bad diamond I differs from the tree in
  `CF_{AD|BC} - CF_{AC|BD} = γ(1 - e^{-t₀})` ([`Snaq.badDiamond5_ne_fiveTaxonTree`](../../Snaq/Identifiability/FiveTaxa.lean#L48)), and the good
  diamond and the bad diamond I on five taxa have the same CFs only if `γ(1 - γ)z₂² = 0`
  ([`Snaq.goodDiamond5_ne_badDiamond5`](../../Snaq/Identifiability/FiveTaxa.lean#L194)). The composite parameters `x` and `y` of the bad diamond I are
  the paper's, and Allman, Baños, Garrote-López and Rhodes (2024, App. A.1) credit it with the
  4-taxon differences of the same kind. Checked in Lean.
- **Detection on `n` taxa from one quartet.** For `k ≥ 4`, the quartet with one taxon in each of
  the hybrid component and the next three components gives
  `CF(ha|bc) - CF(hb|ac) = γ(1 - e^{-w₁})` and `CF(hc|ab) - CF(hb|ac) = (1-γ)(1 - e^{-w₂})`, which
  no network without the hybridization makes both nonzero ([`Snaq.cycle_detectable`](../../Snaq/Identifiability/Detection.lean#L438)). It replaces the
  Macaulay2 computation and the sufficient conditions of S1 Text, §2.2, for every `k ≥ 4`. Checked
  in Lean.
- **The bad diamond I on `n` taxa without the 5-taxon network.** The paper's route to the `n`-taxon
  bad diamond I goes through the 5-taxon network of S1 Text, §3.1, and so do [`Snaq.badDiamond1_reparam`](../../Snaq/Identifiability/Parameters.lean#L492),
  [`Snaq.badDiamond1_identifiable`](../../Snaq/Identifiability/Parameters.lean#L575) and [`Snaq.badDiamond1_not_identifiable`](../../Snaq/Identifiability/Parameters.lean#L688): each quartet is reduced to
  that network with a stem of the pair's separation. Evaluating the closed form of the CFs of the
  cycle's components directly gives the same results without the 5-taxon network. Checked in Lean as
  [`Snaq.badDiamond1_reparam_direct`](../../Snaq/Identifiability/Parameters.lean#L525), [`Snaq.badDiamond1_identifiable_direct`](../../Snaq/Identifiability/Parameters.lean#L646) and
  [`Snaq.badDiamond1_not_identifiable_direct`](../../Snaq/Identifiability/Parameters.lean#L712), outside the chain of the paper's proofs.
- **Four taxa of a level-1 network by exchangeability.** The paper reduces a 4-taxon network cycle
  by cycle to one with a single hybridization or none, with transformed lengths
  ([`Snaq.reduce4`](../../Snaq/Identifiability/Reduction.lean#L734), through [`Snaq.cycle_or_typeOne`](../../Snaq/Identifiability/Reduction.lean#L530)). A shorter argument gives the same result: a
  subnetwork that holds exactly two of the four taxa sends them to its root apart or coalesced, the
  rest of the network does not tell them apart ([`Snaq.forestDist_swap_of_pair`](../../Snaq/Components/Swap.lean#L102)), so the two splits
  that separate them have equal CFs; if no subnetwork holds exactly two of the taxa, a cycle has
  them in four distinct components ([`Snaq.pair_or_cycle`](../../Snaq/Identifiability/Reduction.lean#L294)). Checked in Lean as
  [`Snaq.reduce4_direct`](../../Snaq/Identifiability/Reduction.lean#L752), outside the chain of the paper's proofs.

### The formalization

- The bridge of `External/AllmanDegnanRhodes2011/QuartetTrees.lean` from network terms without
  cycles to the library's species trees is general (any species tree, any sampling) and belongs in
  `lean4-phylogenetics`. So do the pair separation and the closed form of the CFs of a cycle with at
  most two taxa per component ([`Snaq/Components/`](../../Snaq/Components)), which every identifiability result on level-1
  networks uses.
- The representation of a semi-directed network as the family of its rootings is the paper's on
  four and five taxa. With [`Snaq.quartetCF_root_invariant`](../../Snaq/Identifiability/RootInvariance.lean#L569), the 4- and 5-taxon formulas could be
  stated once per semi-directed network.
- The independence of quartets is proved for rooted networks; a statement on semi-directed
  networks would also cover the case of a root whose child is a taxon common to both sets, which the
  rooted condition leaves out and in which the quartets are independent numerically.
