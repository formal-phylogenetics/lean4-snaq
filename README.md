# SNaQ (Solís-Lemus, Ané 2016), in Lean

[![Lean Action CI](https://github.com/vltanh/lean4-snaq/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-snaq/actions/workflows/lean_action_ci.yml)

C. Solís-Lemus and C. Ané, *Inferring Phylogenetic Networks with Maximum Pseudolikelihood under
Incomplete Lineage Sorting*, PLoS Genet. 12(3) (2016) e1005896,
<https://doi.org/10.1371/journal.pgen.1005896> (arXiv:1509.06075v3, with its S1 Text), estimate
level-1 phylogenetic networks from the quartet concordance factors (CFs) of gene trees. They derive
the CFs of 4-taxon networks under the network multispecies coalescent, and study which
hybridizations and which parameters the CFs identify.

This repository formalizes, in Lean 4 with Mathlib, the paper's mathematical content on four and
five taxa: the CF formulas of every 4-taxon network with one hybridization, for every placement of
the root; their reductions to trees; the detection of a hybridization and the identifiability of
parameters on four and five taxa; and the numbers of the method (the pseudolikelihood, the starting
branch lengths, the search's limits). Nothing is assumed. The general `n`-taxon identifiability
claims, which the paper establishes with Macaulay2 computations it does not give, are not
formalized. Three of the paper's claims on 3-cycles are false (on four taxa, E3; on five taxa,
E4 and E9), and so is its formula for the starting branch lengths (E6).

## Status

| Part of the paper | Status |
| --- | --- |
| Main text, quartet CFs of 4-taxon networks (Figs. 2, 3); S1 Text, §1.1 (Networks 1-5) | proved, for every rooting and all real parameters (Network 3 with two labels corrected) |
| S1 Text, §1.2, equivalent subnetworks | proved (Subnetwork 3 corrected); Subnetwork 1 holds only with a possibly negative length |
| Main text, detecting a hybridization from four taxa; Fig. 4 on four taxa | proved, with the 3-cycle claim corrected |
| S1 Text, §2.1 and §3.1, five taxa (Tables S1, S2; the bad and the good diamond) | proved (table labels corrected); the closing claim on all 5-taxon networks refuted |
| S1 Text, §2.2, §3.2, §3.3, and the main text on `n ≥ 5` taxa | not formalized |
| Main text, the pseudolikelihood and the search; S1 Text, §4 | the formulas and numbers proved (starting length and edge count corrected); the algorithm not formalized |
| S1 Text, §5, quartets versus triples | proved (headings corrected) |
| Simulations, data, software | not formalized |

## Main results

Theorems marked ★ are in the Challenge (`palomar/Snaq/Challenge.lean`); those on `n` taxa are
restated there on its networks (`Snaq/Bridge/Statements.lean`).

| Paper | Lean | Statement |
| --- | --- | --- |
| main text (Allman, Degnan, Rhodes 2011) | `Snaq.quartetTree_quartetCF_all` ★ | the CFs of a quartet tree are `1 - ⅔e^{-t}`, `⅓e^{-t}`, `⅓e^{-t}`, wherever the root is |
| S1 §1.1 | `Snaq.network1_quartetCF`, `Snaq.network3_quartetCF` ★ | the CFs of Networks 1 and 3 of S1 Text (a 3-cycle and a 4-cycle), for every rooting |
| S1 §1.1 | `Snaq.network2_quartetCF`, `Snaq.network4_quartetCF`, `Snaq.network5_quartetCF` | the CFs of Networks 2, 4 and 5, for every rooting |
| main text, Figs. 2, 3 | `Snaq.figure2_quartetCF`, `Snaq.figure3_quartetCF` | the CFs of the networks of Figs. 2 and 3 |
| S1 §1.2 | `Snaq.subnetwork1` … `Snaq.subnetwork4` | each cycle is equivalent to an edge of transformed length, or has the CFs of S1 Text in `zᵢ = 1 - e^{-tᵢ}` |
| main text | `Snaq.network2_treelike`, `Snaq.network4_treelike`, `Snaq.network5_treelike` | Networks 2, 4, 5 have the CFs of a quartet tree |
| main text | `Snaq.network1_treelike_iff` | Network 1 has them exactly when `CF_{AB\|CD} ≥ 1/3` |
| main text (refuted) | `Snaq.network1_not_treelike` ★ | Network 1 under A1 can have CFs that no quartet tree has (E3) |
| main text | `Snaq.network3_detectable` | the 4-cycle is detectable from four taxa |
| main text, Fig. 4 | `Snaq.diamond4_indistinguishable`, `Snaq.diamond4_x_identifiable`, `Snaq.diamond4_not_identifiable` | the two diamonds have the same CFs on four taxa; only `γᵢ(1 - e^{-tᵢ})` are identifiable |
| S1 §2.1 | `Snaq.badDiamond5_ne_fiveTaxonTree` | the 5-taxon network of S1 Text is identifiable from the tree |
| S1 §3.1 | `Snaq.badDiamond5_reparam_identifiable`, `Snaq.badDiamond5_not_identifiable` | its CFs determine `γ(1 - e^{-t₀})`, `(1-γ)(1 - e^{-t₁})`, `t₁₁`, not `(γ, t₀, t₁, t₁₁)` |
| main text | `Snaq.goodDiamond5_ne_badDiamond5` | on five taxa the good and the bad diamond have different CFs |
| S1 §2.1 (refuted) | `Snaq.threeCycle5_not_identifiable` | a 5-taxon network with a 3-cycle that has the CFs of a tree for all its parameters |
| main text; S1 §2.2 | `Snaq.twoCycle_not_detectable`, `Snaq.threeCycle_hybridSingle_not_detectable`, `Snaq.threeCycle_hybridLarge_detectable`, `Snaq.threeCycle_detectable`, `Snaq.cycle_detectable` ★ | on `n` taxa: 2-cycles are never detectable, 3-cycles depending on their subtrees (E4, E10), cycles with `k ≥ 4` always |
| main text; S1 §3.2 | `Snaq.cycle_identifiable`, `Snaq.fourCycle_identifiable`, `Snaq.threeCycle_not_identifiable`, `Snaq.badDiamond1_not_identifiable`, `Snaq.badDiamond2_not_identifiable`, `Snaq.goodTriangle_not_identifiable` ★ | on `n` taxa: the parameters of a cycle are identifiable for `k ≥ 5` and for good diamonds, not for `k = 3`, bad diamonds and the good triangle with `t₁₂ = 0` (E5) |
| S1 §5 | `Snaq.psiAlpha_psiBeta_values` | the two networks of Yu and Nakhleh agree on four CFs and differ on `CF_{AB\|CD}` |
| main text | `Snaq.prob_quartets_eq`, `Snaq.initialLength`, `Snaq.couponThreshold_eight`, `Snaq.card_internal_sides` | the pseudolikelihood's product, the starting length, the limit `28`, the `n - 3` internal edges |

## What the audit found

| | Finding |
| --- | --- |
| E3 | 4-taxon networks with a 3-cycle above two taxa need not have the CFs of a tree (main text; S1 Text, §1.2), as Baños (2019) and Ané et al. (2024) also note |
| E9 | the claim that every 5-taxon network with a cycle of `k ≥ 3` nodes is identifiable from the tree is false: `Snaq.threeCycle5` never is |
| E4 | the main text's rule for 3-cycles with two one-taxon subtrees fails when the hybrid node is above the large subtree |
| E6 | the starting branch length `-log(1 - 3/2 CF̄)` does not invert the tree CF; the inverse is `-log(3/2 (1 - CF̄))` |
| E11 | "finitely many solutions" is taken for generic identifiability in the parameter study |
| E10 | the sufficient conditions for `k = 3` need a condition on the subtrees' sizes |
| E7, E8 | Network 3 and Subnetwork 3: two CFs exchanged, a sign |
| E13 | a binary tree on `n` taxa has `n - 3` internal edges, not `2n - 3` |

Fourteen findings in all, with the figures, typos and the gaps that later work points out:
[the report](docs/Snaq/REPORT.md), Section 3.

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge, no `axiom` and no `native_decide`.
- `scripts/Audit.lean` checks that every declaration of this project and of the libraries it
  requires depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `scripts/route_check.py` compares the results each proof uses with those the paper's proof cites
  ([`docs/Snaq/paper_routes.tsv`](docs/Snaq/paper_routes.tsv)).
- Comparator checks the Solution against the Challenge's statements.
- The statements and the findings were checked against the TeX source and the figures by an AI agent
  independent of their writer. No person has reviewed the proofs.

## Dependencies

- [lean4-phylogenetics](https://github.com/vltanh/lean4-phylogenetics) (`Phylogenetics`): the
  network multispecies coalescent on level-1 network terms, Kingman's coalescent, the quartet CFs of
  species trees, the expected-score computation of CFs.
- [lean4-phylo-network](https://github.com/vltanh/lean4-phylo-network) (`PhyloNetwork`), the hub of
  this paper.
- Mathlib `v4.37.0-rc1`.

## Palomar

The submission is in [`palomar/Snaq/`](palomar/Snaq/): the Challenge (the statements, with the
definitions copied from [`Snaq/Defs.lean`](Snaq/Defs.lean) by `scripts/sync_challenge_defs.py`), the
Solution (the same statements, proved from the library; both generated by
`scripts/gen_palomar.py`), and `comparator.json`. Run Comparator with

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
| [`Snaq/`](Snaq/) | the paper's library: the definitions of the Challenge (`Defs.lean`), the bridge to `Phylogenetics` (`Model.lean`, `Bridge/`), the 4-taxon CFs (`Quartets/`), the 5-taxon CFs (`FiveTaxa/`), detection and identifiability (`Identifiability/`), the pseudolikelihood, the search, S1 Text, §5 |
| [`Snaq/External/`](Snaq/External/) | the cited result: the quartet CFs of species trees (Allman, Degnan, Rhodes 2011), and the computation of CFs as expected scores |
| [`palomar/Snaq/`](palomar/Snaq/) | the Palomar submission |
| [`docs/Snaq/`](docs/Snaq/) | the report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts/) | the audit, the route check, the generators of the Palomar files, the checks of the documents |

## Related work and credits

- Later work on the paper's questions: Baños 2019; Allman, Baños, Garrote-López, Rhodes 2024; Ané
  et al. 2024 ([the report](docs/Snaq/REPORT.md), Section 10). No other formalization of the paper
  was found.
- This repository is part of the collection rooted at
  [lean4-phylogenetics](https://github.com/vltanh/lean4-phylogenetics), under its hub
  [lean4-phylo-network](https://github.com/vltanh/lean4-phylo-network).
- The formalization was written by Claude (Anthropic), at the request of The-Anh Vu-Le, with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) procedure
  ([`docs/Snaq/CREDITS.md`](docs/Snaq/CREDITS.md)). No person has reviewed the proofs.

## License

Apache-2.0: [LICENSE](LICENSE).
