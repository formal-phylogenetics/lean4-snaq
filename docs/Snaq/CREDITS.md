# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who chose the paper and its scope, and asked for its
  formalization and then for it to be finished.
- Formalization: Claude Opus 5.5 (`claude-opus-5-5`, Anthropic), in Claude Code (VS Code
  extension), version 2.1.327 in round 1 and 2.1.346 in round 2. Every sub-agent ran the
  same model. One session per round.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.6.3 in round 1 and 4.8.1 in round 2, under the conventions of
  [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).
- Review: no person has reviewed the proofs. Independent agents (`claude-opus-5-5`), which did not
  write what they checked, reviewed the Challenge and the findings in round 1, and the statements of
  the `n`-taxon results, the Challenge and the report in round 2.

## Round 1 (2026-11-24 to 2026-11-29)

The first formalization: the paper's results on four and five taxa.

How it was made:

- The main session read the paper (TeX of arXiv v3), wrote the inventory, the statements, the
  Challenge and the CF formulas of the 4- and 5-taxon networks, and found the false statements on
  3-cycles (E3, E5, E11) and the starting branch length (E7).
- Sub-agents: one derived the cited quartet CFs of species trees from `lean4-phylogenetics`
  (later from `lean4-allman2011`); one proved the numerics of S1 Text, §5; one searched the
  literature and one checked the report's account of it; one reviewed the Challenge's definitions
  and statements against the paper and its figures; one re-proved the 4-taxon CFs along the paper's
  route (displayed trees); one explored directions for further work.

Figures: the run log records the start, 2026-11-24 18:38:56 CST, the end of its entries at 21:04
the same day, and the commit that closed the round, d502d24, on 2026-11-29; it records seven
sub-agents. The session's transcript no longer exists, so tool calls and tokens are not known for
this round.

## Round 2 (2026-12-13 to 2026-12-14)

The maintainer asked to finish the formalization, and decided that everything in the paper be
formalized: the `n`-taxon results, the independence of quartets in the Discussion, the outgroups
of Fig. 1, the root invariance on `n` taxa, infinite branch lengths, and the networks of the
simulations (Figs. S1 and S5).

How it was made:

- The main session moved the project to the collection's current libraries and to
  `lean4-allman2011` and `lean4-banos2019`, worked out the closed form of the CFs of a cycle with at
  most two taxa per component and the algebra of the `n`-taxon claims (checked numerically against
  a brute-force computation of the coalescent), wrote the statements of the `n`-taxon results,
  integrated the sub-agents' work, settled the routes of the proofs, and wrote the report.
- Sub-agents, by task:
  - the 4- and 5-taxon CFs along the paper's routes (displayed trees, induced 4-taxon networks),
    with the direct proofs kept;
  - the cited result from `lean4-allman2011`;
  - the closed form of the CFs of a cycle's components ([`Snaq/Components/`](../../Snaq/Components));
  - positive detection and identifiability, and the null sets;
  - the witnesses of non-detection and non-identifiability (curves of parameters), and the
    irrelevant lengths;
  - the reductions ([`reduce4`](../../Snaq/Identifiability/Reduction.lean#L733) by the paper's reduction, Fig. S1, the separations, E12) and the
    count of 4-taxon networks;
  - the good triangle (E6);
  - the root invariance from `lean4-banos2019`;
  - Fig. 1, Fig. S5 and Fig. S1 as a restriction of Fig. S5;
  - the independence of quartets and its failing reading (E8);
  - the reparametrizations of 3-cycles and bad diamonds II;
  - the 5-taxon route of the `n`-taxon bad diamond I;
  - the Challenge on `n` taxa and its bridge;
  - independent reviews of the statements, of the Challenge and of the report.
- Comparator's first run on the complete Solution ended when both of its kernels ran out of memory
  (32 GB for nanoda, 82 GB with swap for Lean's checker). The kernels replay the proofs with every
  definition and proof visible, where the module build sees only what each module exports, and
  under full visibility three proofs took a costly path in the kernel. The main session found them
  by exporting each Challenge theorem on its own and by re-checking every declaration of [`Snaq`](../../Snaq)
  in the kernel under full visibility, and rewrote their mechanics
  ([`rootPairSep_stretch`](../../Snaq/Components/ReparamCF.lean#L99), [`reparam_forestDist_of_le_one`](../../Snaq/Components/ReparamCF.lean#L318),
  [`prob_quartets_eq`](../../Snaq/Pseudolikelihood.lean#L102)); Comparator then accepted the Solution in 100 s.

Figures, from the session's transcript, from 2026-12-13 19:05 PST to the commit that completes
[`REPORT.md`](REPORT.md), 52ff5a4 (2026-12-14 07:24 PST):

| Figure | Value |
| --- | --- |
| Elapsed | 12.3 h, of which about 6 h the Comparator run that ran out of memory |
| Model | `claude-opus-5-5`: 645 API calls by the main session, 2,340 by sub-agents |
| Sub-agents | 19 (18 launched by the main session), at most 7 at once, 4 resumptions |
| Sub-agents' work | 13.6 h of working time, 2,419 tool calls |
| Sub-agents' tokens | 4.61M output, 11.25M input, 809M cache reads |
| Main session | 648 tool calls; 0.94M output, 1.84M input, 247M cache reads |
