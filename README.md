# SNaQ (Solís-Lemus, Ané 2016), in Lean

A Lean 4 and Mathlib formalization, in progress, of

> Solís-Lemus, Ané, *SNaQ: Inferring Phylogenetic Networks with Maximum Pseudolikelihood* (2016), <https://doi.org/10.1371/journal.pgen.1005896>.

It is a paper of the hub [lean4-phylo-network](https://github.com/vltanh/lean4-phylo-network) (Phylogenetic network estimation), in the collection of formalizations
rooted at [lean4-phylogenetics](https://github.com/vltanh/lean4-phylogenetics), one paper per repository.

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
