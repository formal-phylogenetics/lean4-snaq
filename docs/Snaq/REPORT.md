# Audit of the paper and the formalization

Paper: C. Solís-Lemus, C. Ané, *Inferring Phylogenetic Networks with Maximum Pseudolikelihood under
Incomplete Lineage Sorting*, PLoS Genet. 12(3) (2016) e1005896,
<https://doi.org/10.1371/journal.pgen.1005896>, with its S1 Text; arXiv:1509.06075v3. The audit was
made against the arXiv LaTeX source of v3, which contains the main text and S1 Text. The paper has
no numbered theorems: its claims are labelled here `snaq:…` (the list is
[`paper_routes.tsv`](paper_routes.tsv)), and every Lean result names its label in its docstring.
TeX line numbers refer to the source file of v3.

Status of the formalization:

- Proved: the quartet CFs of every 4-taxon network of the main text and of S1 Text, §1.1, for every
  placement of the root and all real parameters; the equivalences of S1 Text, §1.2; detection of a
  hybridization from four taxa (main text) and from five taxa (S1 Text, §2.1), with the diamonds of
  Fig. 4; the 5-taxon parameter study of S1 Text, §3.1; the quartet CFs of the networks of S1
  Text, §5, and the numbers that compare them; the pseudolikelihood's form, the starting branch
  length, the count of 4-taxon sets, the search's limit `28`, and the count of internal edges.
- Not formalized: the general `n`-taxon identifiability claims (main text, "Detecting the presence
  of a hybridization" for `n ≥ 5` and the identifiability of parameters; S1 Text, §2.2, §3.2,
  §3.3), which the paper establishes with Macaulay2 computations it does not give, and the
  algorithm, the simulations and the data analyses (Section 9).
- The one result from prior work that the proofs use, the quartet CFs of a species tree (Allman,
  Degnan, Rhodes 2011), is proved in `External/` from the theorems of `lean4-allman2011`, which
  formalizes that paper (Section 2).
- `lake build` succeeds; there is no `sorry` outside the Challenge, no `axiom` and no
  `native_decide`. `scripts/Audit.lean` checks that every declaration of the project and of the
  libraries it requires (`lean4-phylogenetics`, `lean4-phylo-network`, `lean4-allman2011`) uses
  only `propext`, `Classical.choice` and `Quot.sound`. Comparator accepts the Solution of the
  Challenge's theorems (`palomar/Snaq/`).
- Statements of the paper that are false are formalized with a counterexample and, where there is
  one, the correct version: the 3-cycles on four taxa (E3), the starting length (E6), the 5-taxon
  networks with a 3-cycle (E9, which also settles the case of E4 and E10 that it covers) and the
  count of internal edges (E13). Obvious misprints (E7, E8, E14) are corrected in the statements.
- Proofs and the paper's arguments: Section 7.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E3: 4-taxon networks with a 3-cycle above two taxa are not always equivalent to a tree (main text; S1 Text, §1.2) |
| | E4: the main text's rule for 3-cycles with two one-taxon subtrees fails when the hybrid node is above the large subtree |
| | E6: the starting branch length `-log(1 - 3/2 CF̄)` does not invert the tree CF |
| | E9: not every 5-taxon network with a cycle of `k ≥ 3` nodes is identifiable from the tree (S1 Text, §2.1) |
| | E13: an unrooted binary tree on `n` taxa has `n - 3` internal edges, not `2n - 3` (S1 Text, §4) |
| | E1: in Fig. 1 the taxa that cannot be outgroups are `C`, `D`, `F`, not `C`, `G`, `E` |
| | E2: there are six semi-directed 4-taxon networks with one hybridization, not five |
| | E7, E8: the CFs of Network 3 and Subnetwork 3 (labels exchanged; a sign) |
| Gaps | E11: "finitely many solutions" is taken to give generic identifiability (S1 Text, §3) |
| | E12: the reduction of `n`-taxon networks to 4-taxon subnetworks and to one cycle (S1 Text, §2.2, §3.3), as later work points out |
| | E5: the good triangle with `t₁₂ = 0` (main text), which later work finds 2-to-1 |
| Missing hypotheses | E10: the sufficient conditions for `k = 3` (S1 Text, §2.2) need a condition on the subtrees' sizes |
| Redundant hypotheses | Section 5 |
| Use of cited results | Allman, Degnan, Rhodes 2011: correct. Cox, Little, O'Shea 2007: applied beyond what it gives (E11) |
| Typos | E14: table labels (Tables S1, S2), the headings of S1 Text, §5, the indices of Fig. 5's caption, one rounded value |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| The unrooted gene tree distribution of a 4-taxon species tree: `1 - (2/3)e^{-t}`, `(1/3)e^{-t}`, `(1/3)e^{-t}`, whatever the root | main text, "Pseudolikelihood on a network" (`snaq:treeCF`), and every CF formula of a network | Allman, Degnan, Rhodes 2011, §4.1 | `External.AllmanDegnanRhodes2011.section4_1` | the theorems of `lean4-allman2011` for the source's §4.1 (`Allman2011.fourTaxa_caterpillar`, `Allman2011.fourTaxa_sameDistribution`, `Allman2011.fourTaxa_balanced`, `Allman2011.unrootedDist_eq_zero_four`), through a bridge from network terms without cycles to the species trees of `lean4-phylogenetics` ([README](../../Snaq/External/AllmanDegnanRhodes2011/README.md)) |

The paper uses this result as a statement. `Snaq.quartetTree_quartetCF` applies it to every rooting
of the quartet tree with positive lengths. `Snaq.quartetTree_quartetCF_all` gives the same formulas
for all real lengths, by the computation of the expected score of the four lineages
(`External.AllmanDegnanRhodes2011.cf_prove`, from `Phylogenetics.quartetCF_eq_sum_top`): the
formulas of the networks hold for all real parameters, and their displayed trees can have edges of
length `0`.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The network multispecies coalescent with independent inheritance (Meng, Kubatko 2009; Yu, Degnan, Nakhleh 2012) | the model of every CF | `Snaq.Net.forestDist`, equal to the library's `Phylogenetics.Net.forestDist` (`Snaq.Net.forestDist_toPhylo`) |
| Gene trees of unlinked loci are independent, so the probability of the observed quartets is a product | the pseudolikelihood, `eq:pseudolik` | `Snaq.prob_quartets_eq`, for independent gene trees with the law of the NMSC |
| `C(n, 4) ~ n⁴/24` | Discussion | `Snaq.choose_four_tendsto` |
| `exp` and `log` are inverse | the starting length | `Snaq.initialLength`, from Mathlib |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Allman, Degnan, Rhodes 2011 | the tree CFs and their independence of the root | correct |
| Cox, Little, O'Shea 2007 | S1 Text, §3: equal numbers of algebraically independent equations and unknowns give finitely many solutions | the citation gives finiteness of the fibres, which the paper takes for generic identifiability (E11) |
| Allman, Rhodes 2008, 2009 | the meaning of "generic" | a definition, used as defined |

The other citations give context: earlier methods and software (PhyloNet, BUCKy, TICR, MP-EST,
TreeMix), Huber et al. 2015 on the moves between level-1 networks, Feller's coupon collector behind
the search's limits, Yu and Nakhleh 2015 for the two networks of S1 Text, §5, and Pardi and
Scornavacca 2015.

## 3. Errors and gaps in the paper

### E1. Fig. 1: the taxa that cannot be outgroups (main text, TeX l. 307)

The text says that "`C`, `G` or `E` cannot be outgroups". In the network of Fig. 1 the hybrid
nodes are above `{C, D}` and above `F`, so the root cannot be placed on the pendant edges of `C`,
`D` and `F`; rooting on the pendant edge of `E` or of `G` orients both hybrid nodes consistently.
The taxa that cannot be outgroups are `C`, `D` and `F`. Nothing depends on it. Not formalized (a
remark on a figure).

### E2. The number of semi-directed 4-taxon networks with one hybridization (main text, l. 390)

"For `h = 1` there are 5 different semi-directed 4-taxon networks (up to tip re-labelling)". By the
cycle's size and the subtrees' sizes: one network with `k = 4` (Network 3), two with `k = 3`
(Networks 1 and 2), and with `k = 2` the cycle on the internal edge (Network 4) and the cycle on a
pendant edge in two orientations: towards the leaf (Network 5) and towards the other three taxa. The
last one is missing; it is a valid semi-directed network (the root on the pendant edge or a hybrid
edge). Its two minor CFs are equal and at most `1/3`, so it is tree-like, and the conclusions on
`k = 2` hold. Not formalized (it needs a classification of semi-directed networks).

### E3. 4-taxon networks with a 3-cycle are not always equivalent to a tree (main text, l. 540-545; S1 Text, §1.2, l. 1983-2018)

The main text: "the same holds true for all 4-taxon networks with `k = 2` or `3` nodes in their
reticulation cycle: these reticulations cannot be detected". S1 Text calls Subnetwork 1 (Network 1,
the 3-cycle above the cherry `AB`) "of type 1 … equivalent to a subnetwork with no hybridization",
with `e^{-t̃₁} = 1 + γz₃ - γ²z₄ - γ²z₃ - (1-γ)²z₂`.

The identity holds for all real lengths (`Snaq.subnetwork1`), but `t₁ + t̃₁` can be negative. With
`γ = 1/2`, `t₁ = log(10/9)`, `t₃ = log 2` and hybrid edges of length `0`, Network 1 has the CFs
`13/40, 27/80, 27/80` (`Snaq.network1_not_treelike`); with hybrid edges of length `log(100/99)`
they are `41/125, 42/125, 42/125`. Both have two equal CFs above `1/3`, which no quartet tree has.
`Snaq.network1_treelike_iff`: Network 1 has the CFs of a quartet tree exactly when
`CF_{AB|CD} ≥ 1/3`, that is when `t₁ + t̃₁ ≥ 0`. Networks 2, 4 and 5 always have the CFs of a tree
(`Snaq.network2_treelike`, `Snaq.network4_treelike`, `Snaq.network5_treelike`).

The claim holds in the generic sense in which the paper uses "detectable" only in part: the set of
parameters where Network 1 is not tree-like is open and nonempty. Baños (2019, after Prop. 7) notes
that the claim of S1 Text "is not true in general"; Allman, Baños and Rhodes (2019, NANUQ) give the
tree-like region as `CF_{AB|CD} ≥ CF_{AC|BD}`, the condition of `Snaq.network1_treelike_iff`; every
network with such a cycle (a `3₂`-cycle) is anomalous for some parameters (Baños 2019; Ané et al.
2024, §3.3 and Thm. 8). The same transformed length is used
in S1 Text, §2.2 and §3.3, to remove hybridizations within subnetworks of two taxa, where it can be
negative too.

### E4. 3-cycles with two subtrees of one taxon (main text, l. 604-608)

"If any two of the three subtrees defined by the hybridization cycle have only one taxon, then the
hybridization is not detectable." This holds when the hybrid node is above one of the one-taxon
subtrees: then the network has the quartet CFs of a tree for all its parameters (on five taxa,
`Snaq.threeCycle5_not_identifiable`). When the hybrid node is above the third subtree, of
`n - 2 ≥ 2` taxa, every 4-taxon subset with two of its taxa induces Network 1, which is not tree-like
on an open set of parameters (E3): the hybridization is detectable on a set of positive measure and
not detectable on another, so it is neither generically detectable nor generically undetectable.
Allman, Baños, Garrote-López and Rhodes (2024, Prop. 6) prove both statements. The case of the hybrid
above the large subtree is not formalized.

### E5. The good triangle (main text, l. 686-703; Fig. 5)

For a 3-cycle whose three subtrees have at least two taxa, the paper sets `t₁₂ = 0` (the edge below
the hybrid node) "to make the other 6 parameters identifiable". Allman, Baños, Garrote-López and
Rhodes (2024, §6 of the published version) write that "our computations (not shown) indicate that
this parameterization of CFs is 2-to-1", and that for one 6-taxon network, in 93.4% of 40,000 random
parameter sets, no stochastic parameters (nonnegative lengths, `γ ∈ [0, 1]`) with `t₁₂ = 0` give the
same CFs. They add that the hybrid node of a 3-cycle is identifiable only on part of the parameter
space (Thm. 19). Not checked here: it concerns `n ≥ 6` taxa (Section 9).

### E6. The starting branch length (main text, l. 737-739; S1 Text, §4, l. 2495)

The search starts from branch lengths `t = -log(1 - (3/2)CF̄)`, presented as inverting the tree CF
`CF = 1 - (2/3)e^{-t}`. The inverse is `t = -log((3/2)(1 - CF̄))` (`Snaq.initialLength`). The
printed formula gives `log 4` for `CF̄ = 1/2`, whose tree CF is `5/6`, and is undefined for
`CF̄ > 2/3` (`Snaq.initialLength_printed`). It inverts `CF̄ = (2/3)(1 - e^{-t})`. Only the starting
point of the search is affected.

### E7. Network 3 and Subnetwork 3: two CFs exchanged (S1 Text, l. 1924-1936 and 2044-2045)

In the figure of Network 3 the minor parent of the hybrid node `C` is on the pendant edge of `B`, so
the displayed tree of the minor hybrid edge has the split `AD|BC`, and
`CF_{AD|BC} = (1-γ)(1/3)e^{-t₁} + γ(1 - (2/3)e^{-t₂})`. S1 Text gives this formula to `CF_{AC|BD}`
and conversely, in §1.1 and in Subnetwork 3. Its own Table S1 (the 4-taxon set `ABCD` of the
5-taxon network, which is Network 3 relabelled) has them right. `Snaq.network3_quartetCF` and
`Snaq.subnetwork3` state the corrected formulas.

### E8. Subnetwork 3: a sign (S1 Text, l. 2043)

`3CF_{AB|CD} = 1 - 2(1-γ)z₁ - γz₂` should be `1 + 2(1-γ)z₁ - γz₂`: the three printed CFs sum to
`1 - (4/3)(1-γ)z₁`. `Snaq.subnetwork3` states the corrected formula.

### E9. Not every 5-taxon network with `k ≥ 3` is identifiable from the tree (S1 Text, §2.1, l. 2186-2190)

"A similar study was done to every possible 5-taxon network with one hybridization to conclude
that if `tᵢ > 0` for all tree edge `i` and if `γ ∈ (0,1)`, then the network is generically
identifiable from the tree (as long as the number of nodes in the hybridization cycle is `k ≥ 3`)."

False. In `Snaq.threeCycle5`, a 3-cycle whose hybrid node is the parent of `A`, with minor parent
the node of `B` and the other three taxa beyond the third node, the lineage of `A` reaches the
cycle's top node without coalescing with `B` with probability `X = 1 - γ + γe^{-t₀}`, and all 15
quartet CFs are those of the tree `((A, B), C, (D, E))` with `e^{-u₁} = e^{-t₁}X` and `u₂ = t₂`. For
every parameter with `γ ∈ (0, 1)` and positive tree edges, `u₁ > t₁ > 0`
(`Snaq.threeCycle5_not_identifiable`): the network is never identifiable from the tree. The main
text says the same of this case (E4), and Allman, Baños, Garrote-López and Rhodes (2024, Prop. 6)
prove it for all `n`. With the hybrid node above the three-taxon subtree the statement fails on a
set of positive measure (E4). For `k ≥ 4`, and for 3-cycles with two subtrees of two taxa or more,
later work proves it (Allman, Baños, Garrote-López, Rhodes 2024, Thm. 19).

### E10. The sufficient conditions for `k = 3` (S1 Text, §2.2, l. 2238-2242)

The conditions given for an `n`-taxon network with a 3-cycle to be generically identifiable from
the tree are conditions on the parameters only (`t₁₀, t₁₁, t₁₂ < ∞`, `t₀ > 0`, `γ ∈ (0,1)`, two
inequalities). For a 3-cycle with the hybrid above a one-taxon subtree next to another one-taxon
subtree, no condition on the parameters suffices (E9). The missing hypothesis is that at least two
of the three subtrees have two taxa or more, as the main text says (l. 608-609).

### E11. "Finitely many solutions" and generic identifiability (S1 Text, §3, l. 2361-2367)

"A system with the same number of algebraically independent equations as unknown parameters has
finitely many solutions. This does not imply that the parameters are identifiable, but it does imply
that the parameters are generically identifiable." The paper adds that "proving uniqueness of
solution is a hard problem in algebraic geometry and is beyond the scope of the present work".
Finitely many solutions give a generically finite-to-one map (local identifiability), not the
injectivity outside a set of measure zero that the paper's definition of generic identifiability
(l. 611-615) asks for, so "generically identifiable" does not follow. The parameter results of S1
Text, §3.2-3.3, rest on this step. Allman, Baños, Garrote-López and Rhodes (2024, App. A.1) call
the result "a local identifiability result", which the paper "emphasized … leaves open the question
of global identifiability". For the 5-taxon bad diamond I of S1 Text, §3.1, the formalization proves the
conclusions directly: the CFs are functions of `x = γ(1 - e^{-t₀})`, `y = (1-γ)(1 - e^{-t₁})` and
`t₁₁` (`Snaq.badDiamond5_reparam`), which they determine (`Snaq.badDiamond5_reparam_identifiable`),
and `(γ, t₀, t₁, t₁₁)` is not identifiable (`Snaq.badDiamond5_not_identifiable`).

### E12. The reduction to 4-taxon subnetworks and to one cycle (S1 Text, §2.2, §3.3)

S1 Text reduces an `n`-taxon network to the 4-taxon subsets with at most two taxa in each subtree,
removes the hybridizations inside the subtrees with a transformed branch length, and extends the
results to level-1 networks with several cycles. Later work points to gaps: Baños (2019) addresses
induced 4-taxon networks that do not contain the root, "left unaddressed"; Allman, Baños,
Garrote-López and Rhodes (2024, App. A.1-A.2) note that a justification for networks with many
cycles was given only in Solís-Lemus, Coen, Ané (2020), whose Lemma 3 "is incorrect as stated", with a
counterexample; and the transformed length can be negative (E3). The conclusions on detectability
are proved by these later works by other arguments. Not formalized (Section 9).

### E13. Internal edges of a tree (S1 Text, §4, l. 2576)

"There are `2n - 3` internal tree edges on `n` taxa, so there are `N₄ = 2n - 3` ways to propose an
NNI". An unrooted binary tree on `n ≥ 3` taxa has `2n - 3` edges, of which `n - 3` are internal
(`Snaq.card_internal_sides`: its `2(n - 3)` sides of nontrivial splits, two per internal edge). Only
the search's limits are affected.

### E14. Typos

- Fig. 5's caption (l. 627) calls the subtrees of a good triangle `n₁, n₂, n₃`; the figure and the
  text (l. 695) use `n₀, n₁, n₂`.
- Table S1: the second block, labelled `ABDE`, is `ABCE`; the third block is `ABDE`, and its
  quartets are `AB|DE`, `AD|BE`, `AE|BD`; the quartets of the fifth block are `BC|DE`, `BD|CE`,
  `BE|CD`. Table S2: the second block, labelled `ABDE`, is `ABCE`. The formulas are right
  (`Snaq.badDiamond5_quartetCF`, `Snaq.fiveTaxonTree_quartetCF`), and so is the order
  `c₁, …, c₁₅` of S1 Text, §3.1 (`Snaq.quartets15`).
- S1 Text, §5: the formulas headed `Ψ₁` are those of the network drawn as `Ψ₂`, and conversely;
  the numbers follow the figure (`Snaq.psiAlpha_quartetCF`, `Snaq.psiBeta_quartetCF`). The value
  `0.914114` is `0.9141146` truncated. At the printed parameters the first four CFs of the two
  networks agree to within `10⁻⁶`, not exactly, since the parameters are rounded
  (`Snaq.psiAlpha_psiBeta_values`); the fifth differs.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| S1 Text, §2.2, sufficient conditions for `k = 3` (E10) | at least two of the cycle's subtrees have two taxa or more | `Snaq.threeCycle5`, for all its parameters | `Snaq.threeCycle5_not_identifiable` |
| S1 Text, §1.2, Subnetwork 1 "type 1" (E3) | `CF_{AB\|CD} ≥ 1/3`, i.e. `t₁ + t̃₁ ≥ 0` | `γ = 1/2`, `t₁ = log(10/9)`, `t₃ = log 2`, `t₂ = t₄ = 0` | `Snaq.network1_treelike_iff`, `Snaq.network1_not_treelike` |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| S1 Text, §2.1: the 5-taxon network is identifiable from the tree "provided that `t₀ > 0`, `t₁ > 0`, `t₁₁ < ∞` and `γ ∈ (0,1)`" | `t₁ > 0`, `t₁₁ < ∞`, `γ < 1`: the CFs of `ABCD` already differ when `γ > 0` and `t₀ > 0` | `Snaq.badDiamond5_ne_fiveTaxonTree` assumes `γ > 0` and `t₀ > 0` only |

## 6. How the formalization reads the paper

- **Networks.** `Snaq.Net X` is a rooted binary level-1 network on the taxa `X`, built from its
  root: leaves, tree nodes with two child edges, and the top nodes of cycles, each with its two sides
  down to the hybrid node. The model is the library's (`Phylogenetics.Net`), copied into
  `Snaq/Defs.lean` for the Challenge (`Snaq.Net.toPhylo` maps one to the other and keeps the CFs).
  The Challenge states the results on `n` taxa on these terms; `Snaq/Bridge/` carries the cycles,
  A1, detection and identifiability across `Snaq.Net.toPhylo`, a bijection.
- **Semi-directed networks.** The paper's networks are semi-directed: the root's position is
  unknown. Each is the family of its rooted networks, one for each edge that can hold the root (an
  edge not below the hybrid node) and each point `s` of it. The theorems hold for every member of
  the family, which is the paper's statement that the CFs do not depend on the root.
- **Parameters.** Lengths and `γ` are real numbers. The CF formulas hold for all real values; the
  identifiability statements carry the paper's assumption A1 (`t ∈ (0,∞)` on tree edges,
  `γ ∈ (0,1)`), and hybrid edges may have length `0`, as the paper allows.
- **Quartet CFs.** `N.quartetCF a b c e` is the probability that the unrooted gene tree of one
  lineage from each of `a, b, c, e` has the split `ab|ce`. The taxa are `Fin 4` (`A, …, D`) or
  `Fin 5` (`A, …, E`); `Snaq.Net.cf15` lists the 15 CFs of five taxa in the order of S1 Text, §3.1.
- **Identifiability.** "Identifiable from the tree" is read as: no parameters of the tree give the
  network's CFs (for detection), and "not identifiable" as the existence of other parameters, within
  A1, with the same CFs. The generic statements are proved for all parameters in A1 where the paper
  says "generically", or with the explicit exceptional set.
- **The pseudolikelihood.** `Snaq.pseudolikelihood` is `∏ₛ CF_{q₁}^{X₁} CF_{q₂}^{X₂} CF_{q₃}^{X₃}`;
  `Snaq.prob_quartets_eq` is the probability of the observed quartets of independent gene trees.
  `Snaq.maxPseudolikelihood_mono` reads "the pseudolikelihood can only improve when hybridizations
  are added" as monotonicity of the maximum over nested classes of networks.
- **The search.** `Snaq.couponThreshold N = N Σᵢ₌₁ᴺ 1/i + √(π/6) N`; S1 Text rounds `f(8) = 27.53…`
  up to `28` (`Snaq.couponThreshold_eight`).

Corrections of statements of the paper (obvious misprints, formalized in their corrected form, and
the false statements, formalized with a counterexample):

- Network 3 and Subnetwork 3, the labels of two CFs (E7); Subnetwork 3, a sign (E8);
- the starting branch length (E6): `Snaq.initialLength` proves the corrected inverse,
  `Snaq.initialLength_printed` refutes the printed one;
- Subnetwork 1 and the main text's claim on `k = 3` on four taxa (E3): the identity for all reals,
  the counterexample, and the exact condition;
- the claim of S1 Text, §2.1, on all 5-taxon networks (E9): the counterexample;
- the count of internal edges (E13): the correct count;
- Tables S1, S2 and S1 Text, §5 (E14): the right labels.

## 7. Departures from the paper's proofs

(Written after the route rework.)

## 8. What each result depends on

(Written after the route rework.)

## 9. Not formalized

- **The `n`-taxon claims.** Detection of a hybridization for `n ≥ 5` with `k ≥ 4` and for 3-cycles
  with two subtrees of two taxa (main text; S1 Text, §2.2), the identifiability of parameters for
  `k ≥ 4` (good and bad diamonds), `k ≥ 5`, and the good triangle (main text; S1 Text, §3.2), the
  extension to level-1 networks with several cycles (S1 Text, §3.3), the parameters that do not
  affect the CFs (S1 Text, §3.2), the reduction of 4-taxon networks with several hybridizations
  (main text; S1 Text, §1.3, Fig. S1), and the independence of quartets in the Discussion. The paper
  establishes most of them with Macaulay2 computations that it does not give; later work proves
  most of them by other arguments (Section 10).
- **Counts and figures.** The count of semi-directed 4-taxon networks (E2), the outgroups of Fig. 1
  (E1), the networks of the simulations (Fig. S5).
- **The method.** The heuristic search (moves, their neighbourhoods, the stopping rule) beyond the
  arithmetic of its limits; the use of BUCKy's concordance factors beyond the arithmetic of its
  prior; the software.
- **Experiments.** The simulations and the analysis of the swordtail and platyfish data.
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
  induced 4-taxon networks do not contain the root, which the paper leaves unaddressed; proves that,
  for generic parameters, quartet CFs identify the semi-directed topology of a level-1 network with
  its 2- and 3-cycles contracted and its 4-cycles undirected; and shows that the CFs of a 4-taxon
  network with a `3₂`-cycle need not be those of a tree (E3). Allman, Baños, Garrote-López and
  Rhodes 2024 (Bull. Math. Biol. 86:110, <https://doi.org/10.1007/s11538-024-01339-4>;
  arXiv:2401.06290), Thm. 19, identify the rest of the topology for generic parameters, with
  exceptions: 2-cycles; a 3-cycle with subtrees of sizes `(1, 1, n-2)` (never identifiable with the
  hybrid node above one taxon, E9; identifiable on one set of positive measure and not on another
  with the hybrid above the `n - 2` taxa, E4); the hybrid node of a 3-cycle with two subtrees of two
  taxa or more, which is identifiable only on part of the parameter space; and the hybrid node of a
  4-cycle with four one-taxon subtrees. Their proof of Prop. 6(1) is the argument of
  `Snaq.threeCycle5_quartetCF`, for all `n`: the two one-taxon lineages fail to coalesce in the
  cycle with some probability `p`, and the cycle can be replaced by a tree whose edge towards the
  other taxa has that probability. Tiley, Liu and Solís-Lemus 2025 (Evol. J. Linn. Soc.
  4:kzaf019, <https://doi.org/10.1093/evolinnean/kzaf019>) prove that the hybrid node of a 4-cycle is
  generically identifiable for `n > 5` taxa and one hybridization, and extend it to more taxa
  through the reduction of Solís-Lemus, Coen and Ané (2020); they leave `n = 5` aside.
- **The paper's claims that later work confirms.** 2-cycles are never detectable (Allman, Baños,
  Garrote-López, Rhodes 2024, Lemma 4 and Cor. 5, "essentially given in" the paper; Ané et al. 2024,
  Thm. 4, for 2-blobs); the hybrid node of a 4-cycle is not identifiable from four taxa (Allman,
  Baños, Garrote-López, Rhodes 2024, Lemma 3) and is identifiable in large enough networks; the root
  is not identifiable from quartet CFs (Baños 2019; Ané et al. 2024, Prop. 3, for networks of any
  level).
- **Parameters.** Allman, Baños, Garrote-López and Rhodes 2024 (Thm. 30, Prop. 29) determine which
  numerical parameters are identifiable: all but the pendant edges, the inheritance probability and
  six edge lengths at each 3-cycle, and some lengths at 4-cycles, none in the two bad diamonds. They
  find the good triangle's parameterization 2-to-1 (E5), call the paper's parameter results local
  (E11), and note that the paper's arguments do not cover edges not adjacent to a cycle ("this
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
multispecies coalescent, the quartet CFs of species trees and the CFs of the components of a cycle
(Baños 2019); it has no result of this paper.

## 11. What's next

Plans for follow-up papers are kept in `NEXT.md`, which is not published.

### Open directions

- **The tree-like region of `3₂`-cycles in large networks.** On four taxa the region is known
  (`Snaq.network1_treelike_iff`; NANUQ; Baños 2019, Prop. 7), and NANUQ, Prop. 10, gives a
  sufficient condition on `n` taxa. An exact description of the parameters of an `n`-taxon network
  for which every `3₂`-subnetwork is tree-like, with the transformed lengths of the paper's "type 1"
  reduction (E3, E12), was not found; it is what would make that reduction exact.
- **The good triangle.** With `t₁₂ = 0` the parameterization is 2-to-1 and misses most CF vectors
  (E5). Allman, Baños, Garrote-López and Rhodes (2024, §6) state as open how to restrict the search
  to a space that is lower-dimensional and gives only CFs of stochastic parameters; their Prop. 37
  gives a one-to-one complex parameterization once one length is fixed. An identifiable
  reparameterization of the good triangle, like the paper's `(x, y, t₁₁)` for the bad diamond I, would
  answer it.
- **The reduction to subtrees of at most two taxa.** Baños (2019) proves the reduction to induced
  4-taxon networks, and Ané et al. (2024, Thm. 4) the removal of 2-cycles with possibly negative
  lengths. The paper's further step, that quartets with three taxa in one subtree can be ignored and
  that hybridizations inside two-taxon subtrees can be replaced by a transformed length (S1 Text,
  §2.2), and the step to several cycles (§3.3) still lack a correct published proof (E12);
  Allman, Baños, Garrote-López and Rhodes (2024, App. A.1) find the latter "might be possible … but
  seems unnecessary" for their results.

### Simpler proofs

- **One computation for every CF formula.** The paper derives each network's CFs from its displayed
  trees and the tree CFs, and the 5-taxon CFs from the 4-taxon formulas, as the formalization does.
  One uniform computation gives them all at once: follow the four lineages from the leaves; until
  three of them are in one population only pairs can coalesce, and once three are together the
  three splits are equally likely by symmetry (`Phylogenetics.quartetCF_eq_sum_top`; the tactic
  `External.AllmanDegnanRhodes2011.cf_prove`). It needs no list of displayed trees, no induced
  subnetworks and no transformed lengths. Checked in Lean, for every rooting of every network of the
  paper. For the networks with one hybridization, the theorems with the suffix `_direct`
  (`Snaq.network1_quartetCF_direct` to `Snaq.network5_quartetCF_direct`,
  `Snaq.figure2_quartetCF_direct`, `Snaq.figure3_quartetCF_direct`,
  `Snaq.psiAlpha_quartetCF_direct`, `Snaq.psiBeta_quartetCF_direct`) state the paper's CFs with this
  proof, outside the chain of the paper's proofs, which goes through the displayed trees
  (`Snaq.quartetCF_eq_displayed`, `Snaq.quartetCF_eq_displayed₂`). So do, for the 5-taxon networks,
  `Snaq.badDiamond5_quartetCF_direct`, `Snaq.fiveTaxonTree_quartetCF_direct`,
  `Snaq.threeCycle5_quartetCF_direct` and `Snaq.goodDiamond5_quartetCF_direct`, outside the chain
  of the paper's proofs, which goes through the 4-taxon networks induced on the 4-taxon sets
  (`Snaq.quartetCF_of_induced`).
- **Identifiability on five taxa from single differences.** The paper decides the 5-taxon cases with
  Macaulay2. Single CFs decide them: the bad diamond I differs from the tree in
  `CF_{AD|BC} - CF_{AC|BD} = γ(1 - e^{-t₀})` (`Snaq.badDiamond5_ne_fiveTaxonTree`), and the good
  diamond and the bad diamond I on five taxa have the same CFs only if `γ(1 - γ)z₂² = 0`
  (`Snaq.goodDiamond5_ne_badDiamond5`). The composite parameters `x` and `y` of the bad diamond I are
  the paper's, and Allman, Baños, Garrote-López and Rhodes (2024, App. A.1) credit it with the
  4-taxon differences of the same kind. Checked in Lean.
- **Four taxa of a level-1 network by exchangeability.** The paper reduces a 4-taxon network cycle
  by cycle to one with a single hybridization or none, with transformed lengths
  (`Snaq.reduce4`, through `Snaq.cycle_or_typeOne`). A shorter argument gives the same result: a
  subnetwork that holds exactly two of the four taxa sends them to its root apart or coalesced, the
  rest of the network does not tell them apart (`Snaq.forestDist_swap_of_pair`), so the two splits
  that separate them have equal CFs; if no subnetwork holds exactly two of the taxa, a cycle has
  them in four distinct components (`Snaq.pair_or_cycle`). Checked in Lean as
  `Snaq.reduce4_direct`, outside the chain of the paper's proofs.

### The formalization

- The `n`-taxon claims of Section 9. Their statements need semi-directed networks with any number
  of taxa and cycles, the induced 4-taxon network and its CFs (`lean4-phylogenetics` has the induced
  network, `Phylogenetics.NMSC.nmscCF_inducedNetwork`, and sampling consistency for network terms,
  `Phylogenetics.Net.geneTreeDist_restrict`), and the CFs of a cycle's components
  (`Phylogenetics.nmsc_quartetCF`). Their proofs need the reduction of E12 and, in place of
  Macaulay2, hand algebra on the 4- and 5-taxon formulas.
- The bridge of `External/AllmanDegnanRhodes2011/QuartetTrees.lean` from network terms without
  cycles to the library's species trees is general (any species tree, any sampling) and belongs in
  `lean4-phylogenetics`.
- The representation of a semi-directed network as the family of its rootings is the paper's; a
  statement for every rooting is a statement about the semi-directed network. A theorem of root
  invariance for level-1 network terms would let the CF formulas be stated once per network.
