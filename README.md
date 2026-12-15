# SNaQ (Solís-Lemus, Ané 2016), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-snaq/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-snaq/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Claudia Solís-Lemus and Cécile Ané (2016), "Inferring Phylogenetic
Networks with Maximum Pseudolikelihood under Incomplete Lineage Sorting",
[PLoS Genet. 12(3) (2016), e1005896](https://doi.org/10.1371/journal.pgen.1005896)
(arXiv:1509.06075v3), with its S1 Text. The paper estimates level-1 phylogenetic networks from the
quartet concordance factors (CFs) of gene trees: it derives the CFs of 4-taxon networks under the
network multispecies coalescent, and studies which hybridizations and which parameters the CFs
identify, on four, five and `n` taxa.

The formalization proves, with Mathlib, every mathematical claim of the paper: the CF
formulas of 4-taxon networks for every placement of the root, their reductions to trees, the
detection of a hybridization and the identifiability of its parameters on four, five and `n` taxa,
the independence of quartets, and the numbers of the method. The result the paper cites, the CFs of
species trees, is proved from `lean4-allman2011`. The paper rests its `n`-taxon claims on Macaulay2
computations that it does not show; their proofs here are the formalization's own. Several of the
paper's claims are false (E1-E7, E11, E15, E16), hold only in one reading or with a corrected
argument or hypothesis (E8, E12-E14), or carry misprints (E9, E10, E17).

## Status

| Part of the paper | Status |
| --- | --- |
| Main text, quartet CFs of 4-taxon networks (Figs. 2, 3); S1 Text, §1.1 (Networks 1-5) | proved, for every rooting and all real parameters (Network 3 with two labels corrected) |
| S1 Text, §1.2-1.3, equivalent subnetworks and Fig. S1 | proved (Subnetwork 3 corrected); Subnetwork 1 and Fig. S1 hold only with a possibly negative length |
| Main text, Fig. 1, the count of 4-taxon networks, root invariance | proved (the outgroups and the count corrected) |
| Main text, detecting a hybridization; S1 Text, §2 (four, five and `n` taxa) | proved, with the claims on 3-cycles, on all 5-taxon networks and on taxon sampling corrected |
| Main text, identifiability of parameters and its practical consequences; S1 Text, §3 | proved, with the good triangle refuted (at most 2-to-1, and 2-to-1 on an open set) and the generic claims made explicit |
| Discussion, independence of quartets | proved in one reading, refuted in the other |
| Main text, the pseudolikelihood and the search; S1 Text, §4 | the formulas and numbers proved (starting length and edge count corrected); the algorithm not formalized |
| Simulations (Fig. S5); S1 Text, §5, quartets versus triples | the networks of Fig. S5 and the CFs of S1 Text, §5, proved (headings corrected) |
| Simulation results, data, software | not formalized |

## Main results

Theorems marked ★ are in the Challenge ([`palomar/Snaq/Challenge.lean`](palomar/Snaq/Challenge.lean)); those on `n` taxa are
restated there on its networks ([`Snaq/Bridge/Statements.lean`](Snaq/Bridge/Statements.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| main text (Allman, Degnan, Rhodes 2011) | [`Snaq.quartetTree_quartetCF_all`](Snaq/Quartets/QuartetTree.lean#L164) ★ | the CFs of a quartet tree are `1 - ⅔e^{-t}`, `⅓e^{-t}`, `⅓e^{-t}`, wherever the root is |
| S1 §1.1 | [`Snaq.network1_quartetCF`](Snaq/Quartets/Network1.lean#L32), [`Snaq.network3_quartetCF`](Snaq/Quartets/Network3.lean#L36) ★ | the CFs of Networks 1 and 3 of S1 Text (a 3-cycle and a 4-cycle), for every rooting |
| main text; S1 §1.2 (refuted) | [`Snaq.network1_not_treelike`](Snaq/Identifiability/FourTaxa.lean#L125) ★, [`Snaq.network1_treelike_iff`](Snaq/Identifiability/FourTaxa.lean#L182) ★ | Network 1 under A1 can have CFs that no quartet tree has, exactly when `CF_{AB\|CD} < 1/3` (E3) |
| main text; S1 §1.3 | [`Snaq.reduce4`](Snaq/Identifiability/Reduction.lean#L734) | a 4-taxon level-1 network has the CFs of a 4-cycle, or the tree formulas with a real, possibly negative, internal length |
| main text | [`Snaq.quartetCF_root_invariant`](Snaq/Identifiability/RootInvariance.lean#L569) | quartet CFs depend only on the semi-directed network |
| main text, Fig. 4 | [`Snaq.diamond4_indistinguishable`](Snaq/Identifiability/FourTaxa.lean#L327), [`Snaq.diamond4_not_identifiable`](Snaq/Identifiability/FourTaxa.lean#L353) | on four taxa the two diamonds have the same CFs, and only `γᵢ(1 - e^{-tᵢ})` are identifiable |
| main text; S1 §2 | [`Snaq.twoCycle_not_detectable`](Snaq/Identifiability/Detection.lean#L60) ★, [`Snaq.threeCycle_hybridSingle_not_detectable`](Snaq/Identifiability/Detection.lean#L73) ★, [`Snaq.threeCycle_hybridLarge_detectable`](Snaq/Identifiability/Detection.lean#L87) ★, [`Snaq.threeCycle_detectable`](Snaq/Identifiability/Detection.lean#L154) ★, [`Snaq.cycle_detectable`](Snaq/Identifiability/Detection.lean#L438) ★ | on `n` taxa: 2-cycles are never detectable, 3-cycles depending on their subtrees (E5, E13), cycles with `k ≥ 4` always |
| main text; S1 §3 | [`Snaq.cycle_identifiable`](Snaq/Identifiability/Parameters.lean#L72) ★, [`Snaq.fourCycle_identifiable`](Snaq/Identifiability/Parameters.lean#L186) ★, [`Snaq.fourCycle_identifiable_of_opposite`](Snaq/Identifiability/Parameters.lean#L311) ★, [`Snaq.fourCycle_not_identifiable_of_diamondD`](Snaq/Identifiability/Parameters.lean#L467) ★, [`Snaq.threeCycle_not_identifiable`](Snaq/Identifiability/Parameters.lean#L825) ★, [`Snaq.badDiamond1_not_identifiable`](Snaq/Identifiability/Parameters.lean#L688) ★, [`Snaq.badDiamond2_not_identifiable`](Snaq/Identifiability/Parameters.lean#L725) ★ | on `n` taxa: the parameters of a cycle are identifiable for `k ≥ 5` and for good diamonds (with large opposite components, off the null zero set of [`diamondD`](Snaq/Identifiability/Parameters.lean#L170)), not for `k ≤ 3` and bad diamonds |
| main text (refuted) | [`Snaq.goodTriangle_not_identifiable`](Snaq/Identifiability/GoodTriangle.lean#L980) ★, [`Snaq.goodTriangle_two_to_one`](Snaq/Identifiability/GoodTriangle.lean#L996) | the good triangle with `t₁₂ = 0` is not identifiable: it is at most 2-to-1, and 2-to-1 on an open set (E6) |
| main text | [`Snaq.badDiamond1_identifiable`](Snaq/Identifiability/Parameters.lean#L575) ★, [`Snaq.badDiamond2_identifiable`](Snaq/Identifiability/Parameters.lean#L745) | the paper's reparametrizations of the bad diamonds are identifiable (the second generically) |
| S1 §2.1 (refuted) | [`Snaq.threeCycle5_not_identifiable`](Snaq/Identifiability/FiveTaxa.lean#L268) | a 5-taxon network with a 3-cycle that has the CFs of a tree for all its parameters (E11) |
| S1 §3.1 | [`Snaq.badDiamond5_reparam_identifiable`](Snaq/Identifiability/FiveTaxa.lean#L124), [`Snaq.badDiamond5_not_identifiable`](Snaq/Identifiability/FiveTaxa.lean#L140) | the 5-taxon CFs determine `γ(1 - e^{-t₀})`, `(1-γ)(1 - e^{-t₁})`, `t₁₁`, not `(γ, t₀, t₁, t₁₁)` |
| Discussion | [`Snaq.quartets_independent`](Snaq/Discussion/Independence.lean#L75), [`Snaq.quarnet_reading_fails`](Snaq/Discussion/Independence/Counterexample.lean#L965) | quartets of two sets are independent when their subnetworks share no internal edge of the network, not when only their quarnets' internal edges are disjoint (E8) |
| main text; S1 §4 | [`Snaq.prob_quartets_eq`](Snaq/Pseudolikelihood.lean#L102), [`Snaq.initialLength`](Snaq/Pseudolikelihood.lean#L147), [`Snaq.couponThreshold_eight`](Snaq/Search.lean#L34), [`Snaq.card_internal_sides`](Snaq/Search.lean#L63) | the pseudolikelihood's product, the starting length, the limit `28`, the `n - 3` internal edges |

## What the audit found

| | Finding |
| --- | --- |
| E3 | 4-taxon networks with a 3-cycle above two taxa, and the networks of Fig. S1, need not have the CFs of a tree |
| E5 | the rule for 3-cycles with two one-taxon subtrees fails when the hybrid node is above the large subtree |
| E6 | the good triangle with `t₁₂ = 0` is not identifiable: two parameter vectors give the same CFs |
| E11 | not every 5-taxon network with a cycle of `k ≥ 3` nodes is identifiable from the tree |
| E4 | adding taxa can make a hybridization detectable without enlarging its cycle |
| E12 | the transformed length that removes hybridizations inside a subnetwork can be negative for the component of the root |
| E13 | the sufficient conditions for `k = 3` need two subtrees of two taxa or more |
| E8 | the independence of quartets holds in one reading of "share no internal edges", not in the other |
| E14 | "finitely many solutions" is taken for generic identifiability in the parameter study |
| E7 | the starting branch length `-log(1 - 3/2 CF̄)` does not invert the tree CF |
| E1, E2 | Fig. 1's outgroups are `A, B, E, G`; there are six semi-directed 4-taxon networks with one hybridization, not five |

The full list, with the misprints and the paper's place in the literature:
[the report](docs/Snaq/REPORT.md), Section 3. Where the paper gives an argument, the proofs follow
it, except for the departures listed in the report's
[Section 7](docs/Snaq/REPORT.md#7-departures-from-the-papers-proofs).

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge, no `axiom` and no `native_decide`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of this project and of the libraries it
  requires depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) compares the results each proof uses with those the paper's proof cites
  ([`docs/Snaq/paper_routes.tsv`](docs/Snaq/paper_routes.tsv)).
- Comparator checks the Solution against the Challenge's statements.
- The statements, the Challenge and the findings were checked against the TeX source and the
  figures by AI agents independent of their writers. No person has reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) (`Phylogenetics`) | the network multispecies coalescent on level-1 network terms and on rooted networks, Kingman's coalescent, the CFs of the components of a cycle, the expected-score computation of CFs |
| [lean4-phylo-network](https://github.com/formal-phylogenetics/lean4-phylo-network) (`PhyloNetwork`) | the library of the hub of network estimation |
| [lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011) (`Allman2011`) | Allman, Degnan, Rhodes 2011: the quartet CFs of species trees |
| [lean4-banos2019](https://github.com/formal-phylogenetics/lean4-banos2019) (`Banos2019`) | Baños 2019: the CFs of four taxa depend only on the metric semi-directed network |
| Mathlib `v4.37.0-rc1` | everything general |

## Palomar

The submission is in [`palomar/Snaq/`](palomar/Snaq/): the Challenge (the statements, with the
definitions copied from [`Snaq/Defs.lean`](Snaq/Defs.lean) by [`scripts/sync_challenge_defs.py`](scripts/sync_challenge_defs.py)), the
Solution (the same statements, proved from the library; both generated by
[`scripts/gen_palomar.py`](scripts/gen_palomar.py)), [`comparator.json`](palomar/Snaq/comparator.json) and [`formalization.yaml`](palomar/Snaq/formalization.yaml). Run Comparator with

```sh
lake env lake comparator --config palomar/Snaq/comparator.json
```

## Building

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/Snaq/paper_routes.tsv --accept docs/Snaq/route_differences.tsv
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Directory | Contents |
| --- | --- |
| [`Snaq/`](Snaq/) | the paper's library: the definitions of the Challenge (`Defs.lean`), the bridge to `Phylogenetics` (`Model.lean`, `Bridge/`), the 4-taxon CFs (`Quartets/`), the 5-taxon CFs (`FiveTaxa/`), the CFs of the components of a cycle (`Components/`), detection and identifiability (`Identifiability/`), the figures (`Figures/`), the independence of quartets (`Discussion/`), the pseudolikelihood, the search, S1 Text, §5 |
| [`Snaq/External/`](Snaq/External/) | the cited result: the quartet CFs of species trees (Allman, Degnan, Rhodes 2011), and the computation of CFs as expected scores |
| [`palomar/Snaq/`](palomar/Snaq/) | the Palomar submission |
| [`docs/Snaq/`](docs/Snaq/) | the report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts/) | the audit, the route check, the generators of the Palomar files, the checks of the documents |

## Related work and credits

- Later work on the paper's questions: Baños 2019; Allman, Baños, Garrote-López, Rhodes 2024; Ané
  et al. 2024 ([the report](docs/Snaq/REPORT.md), Section 10). No other formalization of the paper
  was found.
- This repository is part of the collection rooted at
  [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics), under its hub
  [lean4-phylo-network](https://github.com/formal-phylogenetics/lean4-phylo-network).
- The formalization was written by Claude (Anthropic), at the request of The-Anh Vu-Le, with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) procedure
  ([`docs/Snaq/CREDITS.md`](docs/Snaq/CREDITS.md)). No person has reviewed the proofs.

## License

Apache-2.0: [LICENSE](LICENSE).
