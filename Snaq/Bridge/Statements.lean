module

public import Snaq.Bridge.Identifiability
public import Snaq.Identifiability.Detection
public import Snaq.Identifiability.Parameters
public import Snaq.Identifiability.GoodTriangle
public import Snaq.Bridge.Calibration

/-! # The results on `n` taxa on the Challenge's networks

The library states the results on detection and identifiability on `n` taxa on the networks of
`Phylogenetics` (`Snaq.Identifiability.Detection`, `Snaq.Identifiability.Parameters`). This module
restates the main ones on `Snaq.Net`, in the Challenge's vocabulary, and proves each from the
library's through `Snaq.Bridge.Identifiability`: the result `Snaq.foo` on `Phylogenetics.Net` gives
`Snaq.Net.foo` on `Snaq.Net`, which the Challenge states as `SnaqChallenge.foo`.

It also proves the compared theorems of the Challenge, which tie its definitions to the paper's
objects: the cycles of Network 1 (`Snaq.network1_cycle`), of Network 3 (`Snaq.network3_cycle`) and
of the good triangle (`Snaq.goodTriangle6_cycle`), A1 for Network 3 (`Snaq.network3_A1_iff`) and the
separation of two taxa below a tree node (`Snaq.Net.pairSep_tree`).

The positions of the components and the edges of a cycle `Ω` go around the cycle from the hybrid
component, at position `0`, through the hybrid edge of `γ`, at index `0`; the paper's Fig. 5
numbers them from the node of that hybrid edge: its `n₀, …, n_{k-2}` are the components at positions
`1, …, k-1`, and `n_{k-1}` is the hybrid component; its tree edges `t₀, …, t_{k-3}` are
`Ω.edgeLen 1, …, Ω.edgeLen (k-2)`, its hybrid edge `t_{k-2}` (inheritance `1 - γ`) is
`Ω.edgeLen (k-1)` and `t_{k-1}` (inheritance `γ`) is `Ω.edgeLen 0`. -/

@[expose] public noncomputable section

namespace Snaq

/-! ### Detection -/

/-- **A 2-cycle is never detectable** (`snaq:detectN`; main text, "if the cycle only involves
`k = 2` nodes, then `N` is not distinguishable from `N'`, regardless of `n`"): for every network
under A1 whose cycle `Ω` has two nodes, a network with the topology of `N` and the parameters of
`N'` (a hybrid edge of `Ω` removed) has the same quartet CFs. -/
theorem Net.twoCycle_not_detectable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1) (hk : Ω.size = 2) : N.Undetectable Ω :=
  (Net.undetectable_toPhylo N Ω).1 <| Snaq.twoCycle_not_detectable N.toPhylo Ω.toPhylo
    ((Net.a1_toPhylo N).2 hA) (by rwa [Net.Cycle.size_toPhylo])

/-- **A 3-cycle whose hybrid node is above one taxon, next to a component of one taxon, is never
detectable** (`snaq:detectN`; main text, "If any two of the three subtrees defined by the
hybridization cycle have only one taxon, then the hybridization is not detectable", in this case).
On five taxa it refutes S1 Text, §2.1 (E11): such a network is not identifiable from the tree. -/
theorem Net.threeCycle_hybridSingle_not_detectable {X : Type*} [DecidableEq X] (N : Net X)
    (Ω : N.Cycle) (hA : N.A1) (hk : Ω.size = 3) (h0 : (Ω.component 0).card = 1)
    (h12 : (Ω.component 1).card = 1 ∨ (Ω.component 2).card = 1) : N.Undetectable Ω :=
  (Net.undetectable_toPhylo N Ω).1 <| Snaq.threeCycle_hybridSingle_not_detectable N.toPhylo
    Ω.toPhylo ((Net.a1_toPhylo N).2 hA) (by rwa [Net.Cycle.size_toPhylo])
    (by rwa [Net.Cycle.component_toPhylo]) (by rwa [Net.Cycle.component_toPhylo,
      Net.Cycle.component_toPhylo])

/-- **E5: a 3-cycle whose hybrid node is above the large subtree can be detected**
(`snaq:detectN`; refutes the main text's "If any two of the three subtrees defined by the
hybridization cycle have only one taxon, then the hybridization is not detectable" in this case).
If the hybrid component has two taxa `h, h'` whose lineages reach the hybrid node apart with
probability `π = Ω.pairSep 0 h h'`, and `π Y > 1` with
`Y = γ² e^{-w₀} + (1-γ)² e^{-w₂} + γ(1-γ)(3 - e^{-w₁})` (`wₘ = Ω.edgeLen m`), the CF of
`hh'|uw`, with `u` and `w` in the two other components, is below `1/3`, which no network with the
parameters of `N'` gives. -/
theorem Net.threeCycle_hybridLarge_detectable {X : Type*} [DecidableEq X] (N : Net X)
    (Ω : N.Cycle) (hA : N.A1) (hk : Ω.size = 3) (h1 : (Ω.component 1).card = 1)
    (h2 : (Ω.component 2).card = 1) {h h' : X} (hh : h ∈ Ω.component 0)
    (hh' : h' ∈ Ω.component 0) (hne : h ≠ h')
    (hY : 1 < Ω.pairSep 0 h h' * (Ω.γ ^ 2 * Real.exp (-Ω.edgeLen 0) +
      (1 - Ω.γ) ^ 2 * Real.exp (-Ω.edgeLen 2) + Ω.γ * (1 - Ω.γ) * (3 - Real.exp (-Ω.edgeLen 1)))) :
    N.Detectable Ω :=
  (Net.detectable_toPhylo N Ω).1 <| Snaq.threeCycle_hybridLarge_detectable N.toPhylo Ω.toPhylo
    ((Net.a1_toPhylo N).2 hA) (by rwa [Net.Cycle.size_toPhylo])
    (by rwa [Net.Cycle.component_toPhylo]) (by rwa [Net.Cycle.component_toPhylo])
    (by rwa [Net.Cycle.component_toPhylo]) (by rwa [Net.Cycle.component_toPhylo]) hne
    (by simpa only [threeCycleY, Net.Cycle.pairSep_toPhylo, Net.Cycle.γ_toPhylo,
      Net.Cycle.edgeLen_toPhylo] using hY)

/-- **The sufficient conditions for `k = 3`** (`snaq:idnK`; S1 Text, §2.2), with the hypothesis that
at least two of the three subtrees have two taxa or more (E13: without it the printed conditions do
not suffice; the main text, "It is, if instead at least two subtrees contain more than one taxon"),
for any parameters of the model that satisfy the paper's conditions in place of A1: `t₀ > 0`,
`γ ∈ (0, 1)`, `(1-γ)(1 - e^{-t₁}) ≠ γ((1 - e^{-t₂}) + (1 - e^{-t₀}))` and
`γ(1 - e^{-t₂}) ≠ (1-γ)((1 - e^{-t₀}) + (1 - e^{-t₁}))`, with `t₀ = Ω.edgeLen 1`, `t₁ = Ω.edgeLen 2`
(hybrid edge of `1 - γ`) and `t₂ = Ω.edgeLen 0` (hybrid edge of `γ`); `t₁₀, t₁₁, t₁₂ < ∞` holds
for real lengths. -/
theorem Net.threeCycle_detectable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hS : N.Stochastic) (hk : Ω.size = 3)
    (hbig : 2 ≤ ((Finset.range 3).filter fun i => 2 ≤ (Ω.component i).card).card)
    (ht₀ : 0 < Ω.edgeLen 1) (hγ₀ : 0 < Ω.γ) (hγ₁ : Ω.γ < 1)
    (hc₁ : (1 - Ω.γ) * (1 - Real.exp (-Ω.edgeLen 2)) ≠
      Ω.γ * ((1 - Real.exp (-Ω.edgeLen 0)) + (1 - Real.exp (-Ω.edgeLen 1))))
    (hc₂ : Ω.γ * (1 - Real.exp (-Ω.edgeLen 0)) ≠
      (1 - Ω.γ) * ((1 - Real.exp (-Ω.edgeLen 1)) + (1 - Real.exp (-Ω.edgeLen 2)))) :
    N.Detectable Ω :=
  (Net.detectable_toPhylo N Ω).1 <| Snaq.threeCycle_detectable N.toPhylo Ω.toPhylo
    ((Net.stochastic_toPhylo N).2 hS) (by rwa [Net.Cycle.size_toPhylo])
    (by simpa only [Net.Cycle.component_toPhylo] using hbig) (by rwa [Net.Cycle.edgeLen_toPhylo])
    hγ₀ hγ₁ (by simpa only [Net.Cycle.γ_toPhylo, Net.Cycle.edgeLen_toPhylo] using hc₁)
    (by simpa only [Net.Cycle.γ_toPhylo, Net.Cycle.edgeLen_toPhylo] using hc₂)

/-- **Hybridizations with `k ≥ 4` are detectable** (`snaq:detectN`; main text, "In general,
hybridizations with `k ≥ 4` can be detected if `n ≥ 5`"): under A1, for every parameter. -/
theorem Net.cycle_detectable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle) (hA : N.A1)
    (hk : 4 ≤ Ω.size) : N.Detectable Ω :=
  (Net.detectable_toPhylo N Ω).1 <| Snaq.cycle_detectable N.toPhylo Ω.toPhylo
    ((Net.a1_toPhylo N).2 hA) (by rwa [Net.Cycle.size_toPhylo])

/-! ### Identifiability -/

/-- **For `k ≥ 5` all the parameters are identifiable** (`snaq:parK`, `snaq:paramsN`; main text,
"If `k ≥ 5`, all the parameters are identifiable"; S1 Text, §3.2-3.3): two networks under A1 with
cycles of the same components and the same quartet CFs have the same inheritance probability, the
same lengths of the tree edges of the cycle, the same lengths of the hybrid edges if the hybrid
component has two taxa or more, and the same separation of every pair of taxa of a component. -/
theorem Net.cycle_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle) (hA : N.A1)
    (hk : 5 ≤ Ω.size) (N₂ : Net X) (Ω₂ : N₂.Cycle) (hA₂ : N₂.A1)
    (hc : Ω₂.components = Ω.components) (h : N.SameCFs N₂) :
    Ω₂.γ = Ω.γ ∧ (∀ m, 1 ≤ m → m ≤ Ω.size - 2 → Ω₂.edgeLen m = Ω.edgeLen m) ∧
      (2 ≤ (Ω.component 0).card →
        Ω₂.edgeLen 0 = Ω.edgeLen 0 ∧ Ω₂.edgeLen (Ω.size - 1) = Ω.edgeLen (Ω.size - 1)) ∧
      ∀ i < Ω.size, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        Ω₂.pairSep i a b = Ω.pairSep i a b := by
  simpa only [Net.Cycle.γ_toPhylo, Net.Cycle.edgeLen_toPhylo, Net.Cycle.size_toPhylo,
    Net.Cycle.component_toPhylo, Net.Cycle.pairSep_toPhylo] using
    Snaq.cycle_identifiable N.toPhylo Ω.toPhylo ((Net.a1_toPhylo N).2 hA)
      (by rwa [Net.Cycle.size_toPhylo]) N₂.toPhylo Ω₂.toPhylo ((Net.a1_toPhylo N₂).2 hA₂)
      (by rw [Net.Cycle.components_toPhylo, Net.Cycle.components_toPhylo, hc])
      ((Net.sameCFs_toPhylo N N₂).2 h)

/-- **A good diamond with a large component next to a hybrid edge is identifiable**
(`snaq:parK`, `snaq:paramsN`; main text, "If `k = 4`, parameters are identifiable if either
`n₀ ≥ 2` (or `n₂`, symmetrically)"; S1 Text, §3.2): for `k = 4`, if the component at position `1`
or `3`, next to a hybrid edge, has two taxa or more, the parameters are identifiable as for
`k ≥ 5`, for every parameter under A1. -/
theorem Net.fourCycle_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1) (hk : Ω.size = 4)
    (hgood : 2 ≤ (Ω.component 1).card ∨ 2 ≤ (Ω.component 3).card)
    (N₂ : Net X) (Ω₂ : N₂.Cycle) (hA₂ : N₂.A1) (hc : Ω₂.components = Ω.components)
    (h : N.SameCFs N₂) :
    Ω₂.γ = Ω.γ ∧ Ω₂.edgeLen 1 = Ω.edgeLen 1 ∧ Ω₂.edgeLen 2 = Ω.edgeLen 2 ∧
      (2 ≤ (Ω.component 0).card → Ω₂.edgeLen 0 = Ω.edgeLen 0 ∧ Ω₂.edgeLen 3 = Ω.edgeLen 3) ∧
      ∀ i < 4, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        Ω₂.pairSep i a b = Ω.pairSep i a b := by
  simpa only [Net.Cycle.γ_toPhylo, Net.Cycle.edgeLen_toPhylo, Net.Cycle.component_toPhylo,
    Net.Cycle.pairSep_toPhylo] using
    Snaq.fourCycle_identifiable N.toPhylo Ω.toPhylo ((Net.a1_toPhylo N).2 hA)
      (by rwa [Net.Cycle.size_toPhylo]) (by simpa only [Net.Cycle.component_toPhylo] using hgood)
      N₂.toPhylo Ω₂.toPhylo ((Net.a1_toPhylo N₂).2 hA₂)
      (by rw [Net.Cycle.components_toPhylo, Net.Cycle.components_toPhylo, hc])
      ((Net.sameCFs_toPhylo N N₂).2 h)

/-- **A good diamond with large opposite components is identifiable off a null set**
(`snaq:parK`, `snaq:paramsN`; main text, "If `k = 4`, parameters are identifiable if ... or if both
`n₁` and `n₃ ≥ 2`"; S1 Text, §3.2): for `k = 4`, if the hybrid component and the component
opposite the hybrid node (positions `0` and `2`, the paper's `n₃` and `n₁`) have two taxa or more,
the inheritance probability, the edges of the cycle and the separations are identifiable wherever
`Net.diamondD ≠ 0`. The paper's claim holds in this case in its generic sense, off the zero set of
`Net.diamondD`, which is null (`diamondD_null`). -/
theorem Net.fourCycle_identifiable_of_opposite {X : Type*} [DecidableEq X] (N : Net X)
    (Ω : N.Cycle) (hA : N.A1) (hk : Ω.size = 4) (h0 : 2 ≤ (Ω.component 0).card)
    (h2 : 2 ≤ (Ω.component 2).card)
    (hD : Net.diamondD Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) (Ω.edgeLen 3) ≠ 0)
    (N₂ : Net X) (Ω₂ : N₂.Cycle) (hA₂ : N₂.A1) (hc : Ω₂.components = Ω.components)
    (h : N.SameCFs N₂) :
    Ω₂.γ = Ω.γ ∧ (∀ m < 4, Ω₂.edgeLen m = Ω.edgeLen m) ∧
      ∀ i < 4, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        Ω₂.pairSep i a b = Ω.pairSep i a b := by
  simpa only [Net.Cycle.γ_toPhylo, Net.Cycle.edgeLen_toPhylo, Net.Cycle.component_toPhylo,
    Net.Cycle.pairSep_toPhylo] using
    Snaq.fourCycle_identifiable_of_opposite N.toPhylo Ω.toPhylo ((Net.a1_toPhylo N).2 hA)
      (by rwa [Net.Cycle.size_toPhylo]) (by rwa [Net.Cycle.component_toPhylo])
      (by rwa [Net.Cycle.component_toPhylo])
      (by simp only [Net.Cycle.γ_toPhylo, Net.Cycle.edgeLen_toPhylo]; exact hD)
      N₂.toPhylo Ω₂.toPhylo ((Net.a1_toPhylo N₂).2 hA₂)
      (by rw [Net.Cycle.components_toPhylo, Net.Cycle.components_toPhylo, hc])
      ((Net.sameCFs_toPhylo N N₂).2 h)

/-- **The zero set of `Net.diamondD` is null** (`snaq:paramsN`; the paper's generic sense, "all
these conditions are met except on a subset of measure zero"): its set of zeros in the coordinates
`(γ, w₀, w₁, w₂, w₃)` has Lebesgue measure `0`. -/
theorem Net.diamondD_null :
    MeasureTheory.volume {v : Fin 5 → ℝ | Net.diamondD (v 0) (v 1) (v 2) (v 3) (v 4) = 0} = 0 :=
  Snaq.diamondD_null

/-- **On the zero set of `Net.diamondD` a diamond with one taxon next to each hybrid edge is not
identifiable** (`snaq:parK`): the paper's claim for large opposite components holds off it only. -/
theorem Net.fourCycle_not_identifiable_of_diamondD {X : Type*} [DecidableEq X] (N : Net X)
    (Ω : N.Cycle) (hA : N.A1Pos) (hk : Ω.size = 4) (h1 : (Ω.component 1).card = 1)
    (h3 : (Ω.component 3).card = 1)
    (hD : Net.diamondD Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) (Ω.edgeLen 3) = 0) :
    N.NotIdentifiable Ω :=
  (Net.notIdentifiable_toPhylo N Ω).1 <| Snaq.fourCycle_not_identifiable_of_diamondD N.toPhylo
    Ω.toPhylo ((Net.a1Pos_toPhylo N).2 hA) (by rwa [Net.Cycle.size_toPhylo])
    (by rwa [Net.Cycle.component_toPhylo]) (by rwa [Net.Cycle.component_toPhylo])
    (by simp only [Net.Cycle.γ_toPhylo, Net.Cycle.edgeLen_toPhylo] at hD ⊢; exact hD)

/-- **For `k = 3` the parameters are not identifiable** (`snaq:parK`, `snaq:paramsN`; main text,
"If `k ≤ 3`, parameters are not identifiable"; S1 Text, §3.2), whatever the sizes of the
components: for every network under A1 with edges of positive length, a network with the same
topology under A1, whose cycle has the same components and another inheritance probability, has
the same quartet CFs. `A1Pos` asks also for positive hybrid edges: the other network lies on the
curve of parameters with the same quartet CFs, near `γ`, along which the two hybrid edges change in
opposite directions (numerically), so that with both of length `0` and two taxa or more below the
hybrid node the curve leaves A1 on both sides of `γ`. -/
theorem Net.threeCycle_not_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1Pos) (hk : Ω.size = 3) : N.NotIdentifiable Ω :=
  (Net.notIdentifiable_toPhylo N Ω).1 <| Snaq.threeCycle_not_identifiable N.toPhylo Ω.toPhylo
    ((Net.a1Pos_toPhylo N).2 hA) (by rwa [Net.Cycle.size_toPhylo])

/-- **Bad diamond I: `(γ, t₀, t₁)` is not identifiable** (`snaq:parK`, `snaq:paramsN`; main text,
"Parameters are not all identifiable in the remaining 2 cases, which we call bad diamonds I and
II"): for `k = 4`, with two taxa or more in the component opposite the hybrid node (position `2`)
and one taxon in each other component, every network under A1 has the quartet CFs of a network of
the same topology under A1 with another inheritance probability. -/
theorem Net.badDiamond1_not_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1) (hk : Ω.size = 4) (h0 : (Ω.component 0).card = 1)
    (h1 : (Ω.component 1).card = 1) (h3 : (Ω.component 3).card = 1)
    (h2 : 2 ≤ (Ω.component 2).card) : N.NotIdentifiable Ω :=
  (Net.notIdentifiable_toPhylo N Ω).1 <| Snaq.badDiamond1_not_identifiable N.toPhylo Ω.toPhylo
    ((Net.a1_toPhylo N).2 hA) (by rwa [Net.Cycle.size_toPhylo])
    (by rwa [Net.Cycle.component_toPhylo]) (by rwa [Net.Cycle.component_toPhylo])
    (by rwa [Net.Cycle.component_toPhylo]) (by rwa [Net.Cycle.component_toPhylo])

/-- **Bad diamond II: not identifiable** (`snaq:parK`, `snaq:paramsN`; S1 Text, §3.2: "6
parameters are needed around the hybridization and we found only 5 algebraically independent
equations"): for `k = 4`, with two taxa or more in the hybrid component and one taxon in each other
component, every network under A1 with edges of positive length has the quartet CFs of a network
of the same topology under A1 with another inheritance probability. `A1Pos` asks also for positive
hybrid edges: the other network lies on the curve of parameters with the same quartet CFs, near
`γ`, and continuity keeps its edges positive. Along that curve the two hybrid edges change in the
same direction (numerically), so the statement is expected under A1 alone. -/
theorem Net.badDiamond2_not_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1Pos) (hk : Ω.size = 4) (h0 : 2 ≤ (Ω.component 0).card)
    (h1 : (Ω.component 1).card = 1) (h2 : (Ω.component 2).card = 1)
    (h3 : (Ω.component 3).card = 1) : N.NotIdentifiable Ω :=
  (Net.notIdentifiable_toPhylo N Ω).1 <| Snaq.badDiamond2_not_identifiable N.toPhylo Ω.toPhylo
    ((Net.a1Pos_toPhylo N).2 hA) (by rwa [Net.Cycle.size_toPhylo])
    (by rwa [Net.Cycle.component_toPhylo]) (by rwa [Net.Cycle.component_toPhylo])
    (by rwa [Net.Cycle.component_toPhylo]) (by rwa [Net.Cycle.component_toPhylo])

/-- **E6: with `t₁₂ = 0` the six other parameters of a good triangle are not identifiable**
(`snaq:practical`; refutes the main text's "we enforced `t₁₂ = 0` to make the other 6 parameters
identifiable", in its sense of generic identifiability, uniqueness off a set of measure zero): on a
nonempty open set of parameters `θ` (`γ = θ 0 ∈ (0, 1)` and positive lengths), another parameter
vector gives `Net.goodTriangle6` with `t₁₂ = 0` the same quartet CFs. -/
theorem Net.goodTriangle_not_identifiable :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ θ ∈ U, (θ 0 < 1 ∧ ∀ i, 0 < θ i) ∧
      ∃ θ', θ' ≠ θ ∧ (θ' 0 < 1 ∧ ∀ i, 0 < θ' i) ∧
        (Net.goodTriangle6 θ 0).SameCFs (Net.goodTriangle6 θ' 0) := by
  obtain ⟨U, hU, hne, h⟩ := Snaq.goodTriangle_not_identifiable
  refine ⟨U, hU, hne, fun θ hθ => ?_⟩
  obtain ⟨hp, θ', hθ', hp', hs⟩ := h θ hθ
  exact ⟨hp, θ', hθ', hp',
    (Net.sameCFs_toPhylo (Net.goodTriangle6 θ 0) (Net.goodTriangle6 θ' 0)).1 hs⟩

/-- **Bad diamond I: `γ(1 - e^{-t₀})`, `(1-γ)(1 - e^{-t₁})` and the separations of the large
component are identifiable** (`snaq:practical`; main text, "we reparametrized the 3
non-identifable values `(γ,t₁,t₀)` into 2 identifiable ones `(γ(1-e^{-t₀}),(1-γ)(1-e^{-t₁}))`";
S1 Text, §3.1), with `t₀ = Ω.edgeLen 1` and `t₁ = Ω.edgeLen 2`. -/
theorem Net.badDiamond1_identifiable {X : Type*} [DecidableEq X] (N : Net X) (Ω : N.Cycle)
    (hA : N.A1) (hk : Ω.size = 4) (h0 : (Ω.component 0).card = 1)
    (h1 : (Ω.component 1).card = 1) (h3 : (Ω.component 3).card = 1)
    (h2 : 2 ≤ (Ω.component 2).card) (N₂ : Net X) (Ω₂ : N₂.Cycle) (hA₂ : N₂.A1)
    (hc : Ω₂.components = Ω.components) (h : N.SameCFs N₂) :
    Ω₂.γ * (1 - Real.exp (-Ω₂.edgeLen 1)) = Ω.γ * (1 - Real.exp (-Ω.edgeLen 1)) ∧
      (1 - Ω₂.γ) * (1 - Real.exp (-Ω₂.edgeLen 2)) = (1 - Ω.γ) * (1 - Real.exp (-Ω.edgeLen 2)) ∧
      ∀ a ∈ Ω.component 2, ∀ b ∈ Ω.component 2, a ≠ b → Ω₂.pairSep 2 a b = Ω.pairSep 2 a b := by
  simpa only [Net.Cycle.γ_toPhylo, Net.Cycle.edgeLen_toPhylo, Net.Cycle.component_toPhylo,
    Net.Cycle.pairSep_toPhylo] using
    Snaq.badDiamond1_identifiable N.toPhylo Ω.toPhylo ((Net.a1_toPhylo N).2 hA)
      (by rwa [Net.Cycle.size_toPhylo]) (by rwa [Net.Cycle.component_toPhylo])
      (by rwa [Net.Cycle.component_toPhylo]) (by rwa [Net.Cycle.component_toPhylo])
      (by rwa [Net.Cycle.component_toPhylo]) N₂.toPhylo Ω₂.toPhylo ((Net.a1_toPhylo N₂).2 hA₂)
      (by rw [Net.Cycle.components_toPhylo, Net.Cycle.components_toPhylo, hc])
      ((Net.sameCFs_toPhylo N N₂).2 h)

/-! ### Compared theorems -/

/-- **The separation of two taxa below a tree node** (S1 Text, §3.2-3.3): for a network
`.tree ℓ₁ M₁ ℓ₂ M₂` with distinct leaf labels and taxa `a` in `M₁` and `a'` in `M₂`, the probability
that their lineages are still apart at the top of an edge of length `b` above its root is `e^{-b}`,
the probability that two lineages do not coalesce along that edge. -/
theorem Net.pairSep_tree {X : Type*} [DecidableEq X] (ℓ₁ ℓ₂ b : ℝ) (M₁ M₂ : Net X)
    (hM : (Net.tree ℓ₁ M₁ ℓ₂ M₂).leaves.Nodup) {a a' : X} (ha : a ∈ M₁.taxa)
    (ha' : a' ∈ M₂.taxa) : (Net.tree ℓ₁ M₁ ℓ₂ M₂).pairSep b a a' = Real.exp (-b) := by
  rw [← Net.pairSep_toPhylo]
  exact Snaq.pairSep_tree ℓ₁ ℓ₂ b M₁.toPhylo M₂.toPhylo
    (by rwa [← Net.leaves_toPhylo] at hM) (by rwa [Net.taxa_toPhylo])
    (by rwa [Net.taxa_toPhylo])

/-- **The separation of two taxa of the component of the root** (S1 Text, §3.3): for a network
whose root has a cherry on `a, a'` at the end of an edge `b` and the subnetwork `C` at the end of an
edge `c`, the separation of `a` and `a'` above `C` is `e^{-(b + c)}`, the probability that two
lineages do not coalesce along the path of length `b + c` from the top of `C` to the cherry. -/
theorem Net.rootPairSep_cherry {X : Type*} [DecidableEq X] (p p' b c : ℝ) (C : Net X) {a a' : X}
    (hN : (Net.tree b (.tree p (.leaf a) p' (.leaf a')) c C).leaves.Nodup) :
    (Net.tree b (.tree p (.leaf a) p' (.leaf a')) c C).rootPairSep C a a' =
      Real.exp (-(b + c)) := by
  rw [← Net.rootPairSep_toPhylo]
  exact Snaq.rootPairSep_cherry p p' b c C.toPhylo (by rwa [← Net.leaves_toPhylo] at hN)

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
    N.A1 ∧ ∃ Ω : N.Cycle, Ω.components = [{0, 1}, {2}, {3}] ∧ N.Detectable Ω := by
  intro N
  have hl : 0 < Real.log (100 / 99 : ℝ) := Real.log_pos (by norm_num)
  have he : Real.exp (-Real.log (100 / 99)) = 99 / 100 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hA : N.A1 := by
    simp only [N, Net.A1, Net.NoRootTwoCycle, Net.Lengths, Side.Lengths, Net.subnets,
      Side.subnets, Net.leaves, Side.leaves]
    refine ⟨by decide, fun _ _ _ _ _ h => by simp at h, by norm_num [hl, hl.le], ?_⟩
    intro γ S₁ S₂ ℓ B h
    simp at h
    obtain ⟨rfl, -⟩ := h
    norm_num
  let Ω : N.Cycle := ⟨1 / 2, .node (1 / 2) 1 (.leaf 2) (.hyb (Real.log (100 / 99))),
    .node (1 / 2) 1 (.leaf 3) (.hyb (Real.log (100 / 99))), Real.log (100 / 99),
    .tree 1 (.leaf 0) 1 (.leaf 1), by simp [N, Net.subnets]⟩
  have hc : Ω.components = [{0, 1}, {2}, {3}] := by
    simp [Ω, N, Net.Cycle.components, Net.Cycle.top, Side.nodes, Net.taxa, Net.leaves]
  have he' : Ω.edges = [Real.log (100 / 99), 1, Real.log (100 / 99)] := by
    simp [Ω, N, Net.Cycle.edges, Net.Cycle.top, Side.nodes, Side.hybLen]
    norm_num
  have hπ : Ω.pairSep 0 0 1 = 99 / 100 := by
    have : Ω.pairSep 0 0 1 = (Net.tree 1 (.leaf 0) 1 (.leaf 1)).pairSep (Real.log (100 / 99)) 0 1 :=
      by simp [Ω, Net.Cycle.pairSep, Net.Cycle.pendants]; rfl
    rw [this, Net.pairSep_tree 1 1 _ (.leaf 0) (.leaf 1) (by decide)
      (by simp [Net.taxa, Net.leaves]) (by simp [Net.taxa, Net.leaves]), he]
  refine ⟨hA, Ω, hc, Net.threeCycle_hybridLarge_detectable N Ω hA (by simp [Net.Cycle.size, hc])
    (by simp [Net.Cycle.component, hc]) (by simp [Net.Cycle.component, hc]) (h := 0) (h' := 1)
    (by simp [Net.Cycle.component, hc]) (by simp [Net.Cycle.component, hc]) (by decide) ?_⟩
  simp only [Net.Cycle.edgeLen, he', hπ]
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  simp only [List.getD_cons_zero, List.getD_cons_succ, he, show Ω.γ = 1 / 2 from rfl]
  nlinarith

/-- The cycle whose top node is the root of the network. -/
def Net.Cycle.ofRoot {X : Type*} (γ : ℝ) (S₁ S₂ : Side X) (ℓ : ℝ) (B : Net X) :
    (Net.cycle γ S₁ S₂ ℓ B).Cycle :=
  ⟨γ, S₁, S₂, ℓ, B, by simp [Net.subnets]⟩

/-- A cycle of the second child of a tree node at the root. -/
def Net.Cycle.ofRight {X : Type*} (ℓ₁ : ℝ) (L : Net X) (ℓ₂ : ℝ) {N : Net X} (Ω : N.Cycle) :
    (Net.tree ℓ₁ L ℓ₂ N).Cycle :=
  ⟨Ω.γ, Ω.side₁, Ω.side₂, Ω.ℓ, Ω.below, by simp [Net.subnets, Ω.mem]⟩

/-- **The cycle of Network 1** (S1 Text, §1.1): for every placement of the root, Network 1 has a
cycle of three components, the cherry `AB` below the hybrid node, then `D` and `C`, with
inheritance probability `γ` and edges `t₄` (the hybrid edge of `γ`), `t₃` and `t₂`. -/
theorem network1_cycle (r : Root1) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    ∃ Ω : (network1 r s γ t₁ t₂ t₃ t₄ p).Cycle, Ω.components = [{0, 1}, {3}, {2}] ∧ Ω.γ = γ ∧
      Ω.edges = [t₄, t₃, t₂] := by
  cases r
  case major | minor | cycleEdge =>
    exact ⟨Net.Cycle.ofRoot _ _ _ _ _, by
      simp [network1, Net.Cycle.ofRoot, Net.Cycle.components, Net.Cycle.edges, Net.Cycle.top,
        Side.nodes, Side.hybLen, Net.taxa, Net.leaves]⟩
  case pendantC | pendantD =>
    exact ⟨Net.Cycle.ofRight _ _ _ (Net.Cycle.ofRoot _ _ _ _ _), by
      simp [network1, Net.Cycle.ofRoot, Net.Cycle.ofRight, Net.Cycle.components,
        Net.Cycle.edges, Net.Cycle.top, Side.nodes, Side.hybLen, Net.taxa, Net.leaves,
        Side.leaves]⟩

/-- **The cycle of Network 3** (S1 Text, §1.1): for every placement of the root, Network 3 has a
cycle of four components, `C` below the hybrid node, then `B`, `A` and `D`, with inheritance
probability `γ` and edges `ℓ₂` (the hybrid edge of `γ`), `t₂`, `t₁` and `ℓ₁`. -/
theorem network3_cycle (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    ∃ Ω : (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).Cycle, Ω.components = [{2}, {1}, {0}, {3}] ∧ Ω.γ = γ ∧
      Ω.edges = [ℓ₂, t₂, t₁, ℓ₁] := by
  cases r
  case edgeB | internal | major | minor =>
    exact ⟨Net.Cycle.ofRoot _ _ _ _ _, by
      simp [network3, Net.Cycle.ofRoot, Net.Cycle.components, Net.Cycle.edges, Net.Cycle.top,
        Side.nodes, Side.hybLen, Net.taxa, Net.leaves]⟩
  case pendantA | pendantB | pendantD =>
    exact ⟨Net.Cycle.ofRight _ _ _ (Net.Cycle.ofRoot _ _ _ _ _), by
      simp [network3, Net.Cycle.ofRoot, Net.Cycle.ofRight, Net.Cycle.components,
        Net.Cycle.edges, Net.Cycle.top, Side.nodes, Side.hybLen, Net.taxa, Net.leaves,
        Side.leaves]⟩

/-- **The cycle of the good triangle**: `Net.goodTriangle6 θ ℓ` has a cycle whose components are
the three cherries, `{0, 1}` below the hybrid node, then `{2, 3}` and `{4, 5}`, with inheritance
probability `θ 0` and edges `θ 3` (the hybrid edge of `θ 0`), `θ 1` and `θ 2`. -/
theorem goodTriangle6_cycle (θ : Fin 6 → ℝ) (ℓ : ℝ) :
    ∃ Ω : (Net.goodTriangle6 θ ℓ).Cycle, Ω.components = [{0, 1}, {2, 3}, {4, 5}] ∧ Ω.γ = θ 0 ∧
      Ω.edges = [θ 3, θ 1, θ 2] :=
  ⟨Net.Cycle.ofRoot _ _ _ _ _, by
    simp [Net.goodTriangle6, Net.Cycle.ofRoot, Net.Cycle.components, Net.Cycle.edges,
      Net.Cycle.top, Side.nodes, Side.hybLen, Net.taxa, Net.leaves]⟩

/-- **A1 for Network 3** (main text, A1, "`t ∈ (0, ∞)` for all tree branches and `γ ∈ (0, 1)`"):
with the root on the internal edge `t₁`, at distance `s` from the node of `A`, Network 3 satisfies
A1 exactly when `γ ∈ (0, 1)`, the tree edges `s`, `t₁ - s`, `t₂` and the pendant edges are
positive, and the hybrid edges `ℓ₁`, `ℓ₂` are nonnegative. -/
theorem network3_A1_iff (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).A1 ↔
      0 < γ ∧ γ < 1 ∧ 0 < s ∧ s < t₁ ∧ 0 < t₂ ∧ 0 ≤ ℓ₁ ∧ 0 ≤ ℓ₂ ∧ ∀ i, 0 < p i := by
  simp [network3, Net.A1, Net.NoRootTwoCycle, Net.Lengths, Side.Lengths, Net.subnets,
    Side.subnets, Net.leaves, Side.leaves, Fin.forall_fin_succ]
  constructor
  · rintro ⟨⟨h2, ⟨hs, h0, ht₂, h1, hℓ₂⟩, hst, h3, hℓ₁⟩, hγ⟩
    obtain ⟨hγ₀, hγ₁⟩ := hγ γ _ _ _ _ rfl rfl rfl rfl rfl
    exact ⟨hγ₀, hγ₁, hs, hst, ht₂, hℓ₁, hℓ₂, h0, h1, h2, h3⟩
  · rintro ⟨hγ₀, hγ₁, hs, hst, ht₂, hℓ₁, hℓ₂, h0, h1, h2, h3⟩
    exact ⟨⟨h2, ⟨hs, h0, ht₂, h1, hℓ₂⟩, hst, h3, hℓ₁⟩, by
      rintro _ _ _ _ _ rfl - - - -
      exact ⟨hγ₀, hγ₁⟩⟩

end Snaq
