module

public import Snaq.Defs
public import Snaq.Bridge.Statements
public import Snaq.Identifiability.FiveTaxa
public import Snaq.Identifiability.FourTaxa
public import Snaq.Identifiability.Reduction
public import Snaq.Identifiability.Reparametrization
public import Snaq.Identifiability.RootInvariance
public import Snaq.Pseudolikelihood
public import Snaq.Quartets.Count
public import Snaq.Quartets.MainText
public import Snaq.Quartets.Network1
public import Snaq.Quartets.Network2
public import Snaq.Quartets.Network3
public import Snaq.Quartets.Network4
public import Snaq.Quartets.Network5
public import Snaq.Quartets.Subnetworks
public import Snaq.Search
public import Snaq.TriplesQuartets
public import Snaq.TriplesQuartetsNumerics

/-! # SNaQ (Solís-Lemus, Ané 2016): the proofs of the statements of record

Restates each theorem of `Snaq.Challenge` word for word, in the namespace `SnaqChallenge`, and
proves it from the library. It is the entry point of the library: it imports every module of the
paper's library. -/

@[expose] public noncomputable section

namespace SnaqChallenge

open Snaq Real

/-- **The quartet CFs of a species tree, for all real lengths** (`snaq:treeCF`): for every
placement of the root on the quartet tree `AB|CD` with internal edge `t`,
`CF_{AB|CD} = 1 - (2/3)e^{-t}` and `CF_{AC|BD} = CF_{AD|BC} = (1/3)e^{-t}`, by the computation of
`External.AllmanDegnanRhodes2011.cf_prove`. For positive lengths, `quartetTree_quartetCF` reads the
same formulas off Allman, Degnan, Rhodes 2011. -/
theorem quartetTree_quartetCF_all (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree r s t p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-t) ∧
    (quartetTree r s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) ∧
    (quartetTree r s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) :=
  Snaq.quartetTree_quartetCF_all r s t p

/-- **Network 1** (`snaq:net1`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 3-cycle whose hybrid node is the parent of the cherry `AB` are those of S1 Text:
`CF_{AB|CD} = (1-γ)²(1 - ⅔e^{-t₁-t₂}) + 2γ(1-γ)(1 - e^{-t₁} + ⅓e^{-t₁-t₃}) + γ²(1 - ⅔e^{-t₁-t₄})`, and
`CF_{AC|BD} = CF_{AD|BC} = (1-γ)² ⅓e^{-t₁-t₂} + γ(1-γ)e^{-t₁}(1 - ⅓e^{-t₃}) + γ² ⅓e^{-t₁-t₄}`.
The identities hold for all real values of the parameters. -/
theorem network1_quartetCF (r : Root1) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
        (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          2 * γ * (1 - γ) * (1 - Real.exp (-t₁) + 1 / 3 * Real.exp (-t₁ - t₃)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₄)) ∧
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
        (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) ∧
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
        (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) :=
  Snaq.network1_quartetCF r s γ t₁ t₂ t₃ t₄ p

/-- **Network 3** (`snaq:net3`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 4-cycle whose hybrid node is the parent of `C`, with major parent the node of `D` and minor
parent the node of `B`, are
`CF_{AB|CD} = (1-γ)(1 - ⅔e^{-t₁}) + γ⅓e^{-t₂}`, `CF_{AC|BD} = (1-γ)⅓e^{-t₁} + γ⅓e^{-t₂}` and
`CF_{AD|BC} = (1-γ)⅓e^{-t₁} + γ(1 - ⅔e^{-t₂})`.

Correction of a misprint (E9): S1 Text gives the formulas of `CF_{AC|BD}` and `CF_{AD|BC}` the other
way round. In its figure, the minor parent of the hybrid node lies on the pendant edge of `B`, so
the displayed tree of the minor hybrid edge has `B` and `C` as sisters, and its split `AD|BC` gets
`γ(1 - ⅔e^{-t₂})`. -/
theorem network3_quartetCF (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) ∧
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) ∧
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) :=
  Snaq.network3_quartetCF r s γ t₁ t₂ ℓ₁ ℓ₂ p

/-- **When Network 1 is tree-like** (`snaq:undetect4`, corrected; E3). For `γ ∈ [0, 1]` and
`t₃ ≥ 0`, Network 1 has the quartet CFs of the quartet tree `AB|CD` with some internal edge `t ≥ 0`
if and only if `e^{-t₁} e^{-t̃₁} ≤ 1`, that is, `t₁ + t̃₁ ≥ 0` for the transformed length
`e^{-t̃₁} = network1Transform γ t₂ t₃ t₄` of S1 Text; then `t = t₁ + t̃₁`. Where
`e^{-t₁} e^{-t̃₁} > 1`, an open set of parameters, it has the CFs of no quartet tree `AB|CD`. -/
theorem network1_treelike_iff (r : Root1) (r' : RootTree) (s s' γ t₁ t₂ t₃ t₄ : ℝ)
    (p p' : Fin 4 → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (ht₃ : 0 ≤ t₃) :
    (∃ t, 0 ≤ t ∧
      (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
        (quartetTree r' s' t p').quartetCF 0 1 2 3 ∧
      (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
        (quartetTree r' s' t p').quartetCF 0 2 1 3 ∧
      (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
        (quartetTree r' s' t p').quartetCF 0 3 1 2) ↔
    exp (-t₁) * network1Transform γ t₂ t₃ t₄ ≤ 1 :=
  Snaq.network1_treelike_iff r r' s s' γ t₁ t₂ t₃ t₄ p p' hγ₀ hγ₁ ht₃

/-- **E3: Network 1 is not always tree-like** (`snaq:undetect4`; refutes the main text's "the same
holds true for all 4-taxon networks with `k = 2` or `3`" and the "type 1" equivalence of
Subnetwork 1 in S1 Text). With `γ = 1/2`, `t₁ = log(10/9)`, `t₃ = log 2` and hybrid edges
`t₂ = t₄ = log(100/99)`, Network 1 has the quartet CFs `41/125, 42/125, 42/125`, for every placement
of the root. Every edge is positive, so A1 holds for every placement of the root inside its edge
with positive pendant edges. No quartet tree has these CFs: not `AB|CD` with internal edge `≥ 0`,
whose two equal CFs are at most `1/3`, and not `AC|BD` or `AD|BC`, with any internal edge. The
transformed length of S1 Text has `e^{-t̃₁} = 28/25`, so that `t₁ + t̃₁ < 0`. -/
theorem network1_not_treelike (r : Root1) (s : ℝ) (p : Fin 4 → ℝ) :
    let N := network1 r s (1 / 2) (log (10 / 9)) (log (100 / 99)) (log 2) (log (100 / 99)) p
    N.quartetCF 0 1 2 3 = 41 / 125 ∧ N.quartetCF 0 2 1 3 = 42 / 125 ∧
    N.quartetCF 0 3 1 2 = 42 / 125 ∧
    (∀ (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ), 0 ≤ t →
      (quartetTree r' s' t p').quartetCF 0 2 1 3 ≠ 42 / 125) ∧
    (∀ (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ),
      (quartetTreeAC r' s' t p').quartetCF 0 1 2 3 ≠ 41 / 125 ∨
        (quartetTreeAC r' s' t p').quartetCF 0 3 1 2 ≠ 42 / 125) ∧
    (∀ (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ),
      (quartetTreeAD r' s' t p').quartetCF 0 1 2 3 ≠ 41 / 125 ∨
        (quartetTreeAD r' s' t p').quartetCF 0 2 1 3 ≠ 42 / 125) ∧
    network1Transform (1 / 2) (log (100 / 99)) (log 2) (log (100 / 99)) = 28 / 25 ∧
    log (10 / 9) + -log (network1Transform (1 / 2) (log (100 / 99)) (log 2) (log (100 / 99))) <
      0 :=
  Snaq.network1_not_treelike r s p

/-- **A 2-cycle is never detectable** (`snaq:detectN`; main text, "if the cycle only involves
`k = 2` nodes, then `N` is not distinguishable from `N'`, regardless of `n`"): for every network
under A1 whose cycle `Ω` has two nodes, a network with the topology of `N` and the parameters of
`N'` (a hybrid edge of `Ω` removed) has the same quartet CFs. -/
theorem twoCycle_not_detectable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1) (hk : Ω.size = 2) : N.Undetectable Ω :=
  Snaq.Net.twoCycle_not_detectable N Ω hA hk

/-- **A 3-cycle whose hybrid node is above one taxon, next to a component of one taxon, is never
detectable** (`snaq:detectN`; main text, "If any two of the three subtrees defined by the
hybridization cycle have only one taxon, then the hybridization is not detectable", in this case).
On five taxa it refutes S1 Text, §2.1 (E11): such a network is not identifiable from the tree. -/
theorem threeCycle_hybridSingle_not_detectable {X : Type*} [DecidableEq X] (N : Net X)
    (Ω : N.Cycle) (hA : N.A1) (hk : Ω.size = 3) (h0 : (Ω.component 0).card = 1)
    (h12 : (Ω.component 1).card = 1 ∨ (Ω.component 2).card = 1) : N.Undetectable Ω :=
  Snaq.Net.threeCycle_hybridSingle_not_detectable N Ω hA hk h0 h12

/-- **E5: a 3-cycle whose hybrid node is above the large subtree can be detected**
(`snaq:detectN`; refutes the main text's "If any two of the three subtrees defined by the
hybridization cycle have only one taxon, then the hybridization is not detectable" in this case).
If the hybrid component has two taxa `h, h'` whose lineages reach the hybrid node apart with
probability `π = Ω.pairSep 0 h h'`, and `π Y > 1` with
`Y = γ² e^{-w₀} + (1-γ)² e^{-w₂} + γ(1-γ)(3 - e^{-w₁})` (`wₘ = Ω.edgeLen m`), the CF of
`hh'|uw`, with `u` and `w` in the two other components, is below `1/3`, which no network with the
parameters of `N'` gives. -/
theorem threeCycle_hybridLarge_detectable {X : Type*} [DecidableEq X] (N : Net X)
    (Ω : N.Cycle) (hA : N.A1) (hk : Ω.size = 3) (h1 : (Ω.component 1).card = 1)
    (h2 : (Ω.component 2).card = 1) {h h' : X} (hh : h ∈ Ω.component 0)
    (hh' : h' ∈ Ω.component 0) (hne : h ≠ h')
    (hY : 1 < Ω.pairSep 0 h h' * (Ω.γ ^ 2 * Real.exp (-Ω.edgeLen 0) +
      (1 - Ω.γ) ^ 2 * Real.exp (-Ω.edgeLen 2) + Ω.γ * (1 - Ω.γ) * (3 - Real.exp (-Ω.edgeLen 1)))) :
    N.Detectable Ω :=
  Snaq.Net.threeCycle_hybridLarge_detectable N Ω hA hk h1 h2 hh hh' hne hY

/-- **E5: a 3-cycle above a cherry, next to two taxa, that is detectable** (`snaq:detectN`;
refutes the main text's "If any two of the three subtrees defined by the hybridization cycle have
only one taxon, then the hybridization is not detectable"). The network below satisfies A1, with
every edge positive: `γ = 1/2`, hybrid edges and the edge above the cherry `{0, 1}` of length
`log(100/99)`, tree edge `1`. Its hybridization is detectable (`threeCycle_hybridLarge_detectable`):
`π = 99/100`, `Y = 249/200 - e^{-1}/4`, `π Y ≈ 1.141 > 1` and `CF(01|23) = 1 - (2/3) π Y ≈ 0.239`.
The inequality is strict and continuous in the parameters: it holds on an open set of them. -/
theorem threeCycle_hybridLarge_instance :
    let N : Net (Fin 4) := .cycle (1 / 2) (.node (1 / 2) 1 (.leaf 2) (.hyb (Real.log (100 / 99))))
      (.node (1 / 2) 1 (.leaf 3) (.hyb (Real.log (100 / 99)))) (Real.log (100 / 99))
      (.tree 1 (.leaf 0) 1 (.leaf 1))
    N.A1 ∧ ∃ Ω : N.Cycle, Ω.components = [{0, 1}, {2}, {3}] ∧ N.Detectable Ω :=
  Snaq.threeCycle_hybridLarge_instance

/-- **The sufficient conditions for `k = 3`** (`snaq:idnK`; S1 Text, §2.2), with the hypothesis that
at least two of the three subtrees have two taxa or more (E13: without it the printed conditions do
not suffice; the main text, "It is, if instead at least two subtrees contain more than one taxon"),
for any parameters of the model that satisfy the paper's conditions in place of A1: `t₀ > 0`,
`γ ∈ (0, 1)`, `(1-γ)(1 - e^{-t₁}) ≠ γ((1 - e^{-t₂}) + (1 - e^{-t₀}))` and
`γ(1 - e^{-t₂}) ≠ (1-γ)((1 - e^{-t₀}) + (1 - e^{-t₁}))`, with `t₀ = Ω.edgeLen 1`, `t₁ = Ω.edgeLen 2`
(hybrid edge of `1 - γ`) and `t₂ = Ω.edgeLen 0` (hybrid edge of `γ`); `t₁₀, t₁₁, t₁₂ < ∞` holds
for real lengths. -/
theorem threeCycle_detectable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hS : N.Stochastic) (hk : Ω.size = 3)
    (hbig : 2 ≤ ((Finset.range 3).filter fun i => 2 ≤ (Ω.component i).card).card)
    (ht₀ : 0 < Ω.edgeLen 1) (hγ₀ : 0 < Ω.γ) (hγ₁ : Ω.γ < 1)
    (hc₁ : (1 - Ω.γ) * (1 - Real.exp (-Ω.edgeLen 2)) ≠
      Ω.γ * ((1 - Real.exp (-Ω.edgeLen 0)) + (1 - Real.exp (-Ω.edgeLen 1))))
    (hc₂ : Ω.γ * (1 - Real.exp (-Ω.edgeLen 0)) ≠
      (1 - Ω.γ) * ((1 - Real.exp (-Ω.edgeLen 1)) + (1 - Real.exp (-Ω.edgeLen 2)))) :
    N.Detectable Ω :=
  Snaq.Net.threeCycle_detectable N Ω hS hk hbig ht₀ hγ₀ hγ₁ hc₁ hc₂

/-- **Hybridizations with `k ≥ 4` are detectable** (`snaq:detectN`; main text, "In general,
hybridizations with `k ≥ 4` can be detected if `n ≥ 5`"): under A1, for every parameter. -/
theorem cycle_detectable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle) (hA : N.A1)
    (hk : 4 ≤ Ω.size) : N.Detectable Ω :=
  Snaq.Net.cycle_detectable N Ω hA hk

/-- **For `k ≥ 5` all the parameters are identifiable** (`snaq:parK`, `snaq:paramsN`; main text,
"If `k ≥ 5`, all the parameters are identifiable"; S1 Text, §3.2-3.3): two networks under A1 with
cycles of the same components and the same quartet CFs have the same inheritance probability, the
same lengths of the tree edges of the cycle, the same lengths of the hybrid edges if the hybrid
component has two taxa or more, and the same separation of every pair of taxa of a component. -/
theorem cycle_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle) (hA : N.A1)
    (hk : 5 ≤ Ω.size) (N₂ : Net X) (Ω₂ : N₂.Cycle) (hA₂ : N₂.A1)
    (hc : Ω₂.components = Ω.components) (h : N.SameCFs N₂) :
    Ω₂.γ = Ω.γ ∧ (∀ m, 1 ≤ m → m ≤ Ω.size - 2 → Ω₂.edgeLen m = Ω.edgeLen m) ∧
      (2 ≤ (Ω.component 0).card →
        Ω₂.edgeLen 0 = Ω.edgeLen 0 ∧ Ω₂.edgeLen (Ω.size - 1) = Ω.edgeLen (Ω.size - 1)) ∧
      ∀ i < Ω.size, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        Ω₂.pairSep i a b = Ω.pairSep i a b :=
  Snaq.Net.cycle_identifiable N Ω hA hk N₂ Ω₂ hA₂ hc h

/-- **A good diamond with a large component next to a hybrid edge is identifiable**
(`snaq:parK`, `snaq:paramsN`; main text, "If `k = 4`, parameters are identifiable if either
`n₀ ≥ 2` (or `n₂`, symmetrically)"; S1 Text, §3.2): for `k = 4`, if the component at position `1`
or `3`, next to a hybrid edge, has two taxa or more, the parameters are identifiable as for
`k ≥ 5`, for every parameter under A1. -/
theorem fourCycle_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1) (hk : Ω.size = 4)
    (hgood : 2 ≤ (Ω.component 1).card ∨ 2 ≤ (Ω.component 3).card)
    (N₂ : Net X) (Ω₂ : N₂.Cycle) (hA₂ : N₂.A1) (hc : Ω₂.components = Ω.components)
    (h : N.SameCFs N₂) :
    Ω₂.γ = Ω.γ ∧ Ω₂.edgeLen 1 = Ω.edgeLen 1 ∧ Ω₂.edgeLen 2 = Ω.edgeLen 2 ∧
      (2 ≤ (Ω.component 0).card → Ω₂.edgeLen 0 = Ω.edgeLen 0 ∧ Ω₂.edgeLen 3 = Ω.edgeLen 3) ∧
      ∀ i < 4, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        Ω₂.pairSep i a b = Ω.pairSep i a b :=
  Snaq.Net.fourCycle_identifiable N Ω hA hk hgood N₂ Ω₂ hA₂ hc h

/-- **A good diamond with large opposite components is identifiable off a null set**
(`snaq:parK`, `snaq:paramsN`; main text, "If `k = 4`, parameters are identifiable if ... or if both
`n₁` and `n₃ ≥ 2`"; S1 Text, §3.2): for `k = 4`, if the hybrid component and the component
opposite the hybrid node (positions `0` and `2`, the paper's `n₃` and `n₁`) have two taxa or more,
the inheritance probability, the edges of the cycle and the separations are identifiable wherever
`Net.diamondD ≠ 0`. The paper's claim holds in this case in its generic sense, off the zero set of
`Net.diamondD`, which is null (`diamondD_null`). -/
theorem fourCycle_identifiable_of_opposite {X : Type*} [DecidableEq X] (N : Net X)
    (Ω : N.Cycle) (hA : N.A1) (hk : Ω.size = 4) (h0 : 2 ≤ (Ω.component 0).card)
    (h2 : 2 ≤ (Ω.component 2).card)
    (hD : Net.diamondD Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) (Ω.edgeLen 3) ≠ 0)
    (N₂ : Net X) (Ω₂ : N₂.Cycle) (hA₂ : N₂.A1) (hc : Ω₂.components = Ω.components)
    (h : N.SameCFs N₂) :
    Ω₂.γ = Ω.γ ∧ (∀ m < 4, Ω₂.edgeLen m = Ω.edgeLen m) ∧
      ∀ i < 4, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        Ω₂.pairSep i a b = Ω.pairSep i a b :=
  Snaq.Net.fourCycle_identifiable_of_opposite N Ω hA hk h0 h2 hD N₂ Ω₂ hA₂ hc h

/-- **The zero set of `Net.diamondD` is null** (`snaq:paramsN`; the paper's generic sense, "all
these conditions are met except on a subset of measure zero"): its set of zeros in the coordinates
`(γ, w₀, w₁, w₂, w₃)` has Lebesgue measure `0`. -/
theorem diamondD_null :
    MeasureTheory.volume {v : Fin 5 → ℝ | Net.diamondD (v 0) (v 1) (v 2) (v 3) (v 4) = 0} = 0 :=
  Snaq.Net.diamondD_null

/-- **On the zero set of `Net.diamondD` a diamond with one taxon next to each hybrid edge is not
identifiable** (`snaq:parK`): the paper's claim for large opposite components holds off it only. -/
theorem fourCycle_not_identifiable_of_diamondD {X : Type*} [DecidableEq X] (N : Net X)
    (Ω : N.Cycle) (hA : N.A1Pos) (hk : Ω.size = 4) (h1 : (Ω.component 1).card = 1)
    (h3 : (Ω.component 3).card = 1)
    (hD : Net.diamondD Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) (Ω.edgeLen 3) = 0) :
    N.NotIdentifiable Ω :=
  Snaq.Net.fourCycle_not_identifiable_of_diamondD N Ω hA hk h1 h3 hD

/-- **For `k = 3` the parameters are not identifiable** (`snaq:parK`, `snaq:paramsN`; main text,
"If `k ≤ 3`, parameters are not identifiable"; S1 Text, §3.2), whatever the sizes of the
components: for every network under A1 with edges of positive length, a network with the same
topology under A1, whose cycle has the same components and another inheritance probability, has
the same quartet CFs. `A1Pos` asks also for positive hybrid edges: the other network lies on the
curve of parameters with the same quartet CFs, near `γ`, along which the two hybrid edges change in
opposite directions (numerically), so that with both of length `0` and two taxa or more below the
hybrid node the curve leaves A1 on both sides of `γ`. -/
theorem threeCycle_not_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1Pos) (hk : Ω.size = 3) : N.NotIdentifiable Ω :=
  Snaq.Net.threeCycle_not_identifiable N Ω hA hk

/-- **Bad diamond I: `γ(1 - e^{-t₀})`, `(1-γ)(1 - e^{-t₁})` and the separations of the large
component are identifiable** (`snaq:practical`; main text, "we reparametrized the 3
non-identifable values `(γ,t₁,t₀)` into 2 identifiable ones `(γ(1-e^{-t₀}),(1-γ)(1-e^{-t₁}))`";
S1 Text, §3.1), with `t₀ = Ω.edgeLen 1` and `t₁ = Ω.edgeLen 2`. -/
theorem badDiamond1_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1) (hk : Ω.size = 4) (h0 : (Ω.component 0).card = 1)
    (h1 : (Ω.component 1).card = 1) (h3 : (Ω.component 3).card = 1)
    (h2 : 2 ≤ (Ω.component 2).card) (N₂ : Net X) (Ω₂ : N₂.Cycle) (hA₂ : N₂.A1)
    (hc : Ω₂.components = Ω.components) (h : N.SameCFs N₂) :
    Ω₂.γ * (1 - Real.exp (-Ω₂.edgeLen 1)) = Ω.γ * (1 - Real.exp (-Ω.edgeLen 1)) ∧
      (1 - Ω₂.γ) * (1 - Real.exp (-Ω₂.edgeLen 2)) = (1 - Ω.γ) * (1 - Real.exp (-Ω.edgeLen 2)) ∧
      ∀ a ∈ Ω.component 2, ∀ b ∈ Ω.component 2, a ≠ b → Ω₂.pairSep 2 a b = Ω.pairSep 2 a b :=
  Snaq.Net.badDiamond1_identifiable N Ω hA hk h0 h1 h3 h2 N₂ Ω₂ hA₂ hc h

/-- **Bad diamond I: `(γ, t₀, t₁)` is not identifiable** (`snaq:parK`, `snaq:paramsN`; main text,
"Parameters are not all identifiable in the remaining 2 cases, which we call bad diamonds I and
II"): for `k = 4`, with two taxa or more in the component opposite the hybrid node (position `2`)
and one taxon in each other component, every network under A1 has the quartet CFs of a network of
the same topology under A1 with another inheritance probability. -/
theorem badDiamond1_not_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1) (hk : Ω.size = 4) (h0 : (Ω.component 0).card = 1)
    (h1 : (Ω.component 1).card = 1) (h3 : (Ω.component 3).card = 1)
    (h2 : 2 ≤ (Ω.component 2).card) : N.NotIdentifiable Ω :=
  Snaq.Net.badDiamond1_not_identifiable N Ω hA hk h0 h1 h3 h2

/-- **Bad diamond II: not identifiable** (`snaq:parK`, `snaq:paramsN`; S1 Text, §3.2: "6
parameters are needed around the hybridization and we found only 5 algebraically independent
equations"): for `k = 4`, with two taxa or more in the hybrid component and one taxon in each other
component, every network under A1 with edges of positive length has the quartet CFs of a network
of the same topology under A1 with another inheritance probability. `A1Pos` asks also for positive
hybrid edges: the other network lies on the curve of parameters with the same quartet CFs, near
`γ`, and continuity keeps its edges positive. Along that curve the two hybrid edges change in the
same direction (numerically), so the statement is expected under A1 alone. -/
theorem badDiamond2_not_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1Pos) (hk : Ω.size = 4) (h0 : 2 ≤ (Ω.component 0).card)
    (h1 : (Ω.component 1).card = 1) (h2 : (Ω.component 2).card = 1)
    (h3 : (Ω.component 3).card = 1) : N.NotIdentifiable Ω :=
  Snaq.Net.badDiamond2_not_identifiable N Ω hA hk h0 h1 h2 h3

/-- **E6: with `t₁₂ = 0` the six other parameters of a good triangle are not identifiable**
(`snaq:practical`; refutes the main text's "we enforced `t₁₂ = 0` to make the other 6 parameters
identifiable", in its sense of generic identifiability, uniqueness off a set of measure zero): on a
nonempty open set of parameters `θ` (`γ = θ 0 ∈ (0, 1)` and positive lengths), another parameter
vector gives `Net.goodTriangle6` with `t₁₂ = 0` the same quartet CFs. -/
theorem goodTriangle_not_identifiable :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ θ ∈ U, (θ 0 < 1 ∧ ∀ i, 0 < θ i) ∧
      ∃ θ', θ' ≠ θ ∧ (θ' 0 < 1 ∧ ∀ i, 0 < θ' i) ∧
        (Net.goodTriangle6 θ 0).SameCFs (Net.goodTriangle6 θ' 0) :=
  Snaq.Net.goodTriangle_not_identifiable

/-- **The cycle of Network 1** (S1 Text, §1.1): for every placement of the root, Network 1 has a
cycle of three components, the cherry `AB` below the hybrid node, then `D` and `C`, with
inheritance probability `γ` and edges `t₄` (the hybrid edge of `γ`), `t₃` and `t₂`. -/
theorem network1_cycle (r : Root1) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    ∃ Ω : (network1 r s γ t₁ t₂ t₃ t₄ p).Cycle, Ω.components = [{0, 1}, {3}, {2}] ∧ Ω.γ = γ ∧
      Ω.edges = [t₄, t₃, t₂] :=
  Snaq.network1_cycle r s γ t₁ t₂ t₃ t₄ p

/-- **The cycle of Network 3** (S1 Text, §1.1): for every placement of the root, Network 3 has a
cycle of four components, `C` below the hybrid node, then `B`, `A` and `D`, with inheritance
probability `γ` and edges `ℓ₂` (the hybrid edge of `γ`), `t₂`, `t₁` and `ℓ₁`. -/
theorem network3_cycle (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    ∃ Ω : (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).Cycle, Ω.components = [{2}, {1}, {0}, {3}] ∧ Ω.γ = γ ∧
      Ω.edges = [ℓ₂, t₂, t₁, ℓ₁] :=
  Snaq.network3_cycle r s γ t₁ t₂ ℓ₁ ℓ₂ p

/-- **The cycle of the good triangle**: `Net.goodTriangle6 θ ℓ` has a cycle whose components are
the three cherries, `{0, 1}` below the hybrid node, then `{2, 3}` and `{4, 5}`, with inheritance
probability `θ 0` and edges `θ 3` (the hybrid edge of `θ 0`), `θ 1` and `θ 2`. -/
theorem goodTriangle6_cycle (θ : Fin 6 → ℝ) (ℓ : ℝ) :
    ∃ Ω : (Net.goodTriangle6 θ ℓ).Cycle, Ω.components = [{0, 1}, {2, 3}, {4, 5}] ∧ Ω.γ = θ 0 ∧
      Ω.edges = [θ 3, θ 1, θ 2] :=
  Snaq.goodTriangle6_cycle θ ℓ

/-- **A1 for Network 3** (main text, A1, "`t ∈ (0, ∞)` for all tree branches and `γ ∈ (0, 1)`"):
with the root on the internal edge `t₁`, at distance `s` from the node of `A`, Network 3 satisfies
A1 exactly when `γ ∈ (0, 1)`, the tree edges `s`, `t₁ - s`, `t₂` and the pendant edges are
positive, and the hybrid edges `ℓ₁`, `ℓ₂` are nonnegative. -/
theorem network3_A1_iff (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).A1 ↔
      0 < γ ∧ γ < 1 ∧ 0 < s ∧ s < t₁ ∧ 0 < t₂ ∧ 0 ≤ ℓ₁ ∧ 0 ≤ ℓ₂ ∧ ∀ i, 0 < p i :=
  Snaq.network3_A1_iff s γ t₁ t₂ ℓ₁ ℓ₂ p

/-- **The separation of two taxa below a tree node** (S1 Text, §3.2-3.3): for a network
`.tree ℓ₁ M₁ ℓ₂ M₂` with distinct leaf labels and taxa `a` in `M₁` and `a'` in `M₂`, the probability
that their lineages are still apart at the top of an edge of length `b` above its root is `e^{-b}`,
the probability that two lineages do not coalesce along that edge. -/
theorem pairSep_tree {X : Type*} [DecidableEq X] (ℓ₁ ℓ₂ b : ℝ) (M₁ M₂ : Net X)
    (hM : (Net.tree ℓ₁ M₁ ℓ₂ M₂).leaves.Nodup) {a a' : X} (ha : a ∈ M₁.taxa)
    (ha' : a' ∈ M₂.taxa) : (Net.tree ℓ₁ M₁ ℓ₂ M₂).pairSep b a a' = Real.exp (-b) :=
  Snaq.Net.pairSep_tree ℓ₁ ℓ₂ b M₁ M₂ hM ha ha'

/-- **The separation of two taxa of the component of the root** (S1 Text, §3.3): for a network
whose root has a cherry on `a, a'` at the end of an edge `b` and the subnetwork `C` at the end of an
edge `c`, the separation of `a` and `a'` above `C` is `e^{-(b + c)}`, the probability that two
lineages do not coalesce along the path of length `b + c` from the top of `C` to the cherry. -/
theorem rootPairSep_cherry {X : Type*} [DecidableEq X] (p p' b c : ℝ) (C : Net X) {a a' : X}
    (hN : (Net.tree b (.tree p (.leaf a) p' (.leaf a')) c C).leaves.Nodup) :
    (Net.tree b (.tree p (.leaf a) p' (.leaf a')) c C).rootPairSep C a a' =
      Real.exp (-(b + c)) :=
  Snaq.Net.rootPairSep_cherry p p' b c C hN

end SnaqChallenge
