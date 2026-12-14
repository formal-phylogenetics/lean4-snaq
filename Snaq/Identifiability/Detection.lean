module

public import Snaq.Identifiability.Defs
public import Snaq.Components.Pairs

/-! # Detecting a hybridization on `n` taxa (main text; S1 Text, §2.2)

The main text: "if the cycle only involves `k = 2` nodes, then `N` is not distinguishable from
`N'`, regardless of `n`. For `k = 3`, some hybridizations are detectable and some are not. If any
two of the three subtrees defined by the hybridization cycle have only one taxon, then the
hybridization is not detectable. It is, if instead at least two subtrees contain more than one
taxon. In general, hybridizations with `k ≥ 4` can be detected if `n ≥ 5`." S1 Text, §2.2, gives
sufficient conditions for `k = 3, 4, 5`, and the main text notes that `N` and `N'` are not
distinguishable when some tree branch has length `0`.

The positions of the components in `Phylogenetics.Net.Cycle` go around the cycle from the hybrid
component `C₀` through the hybrid edge of `γ`; the paper's Fig. 5 numbers them from the node of
that hybrid edge: the paper's `n₀, …, n_{k-2}` are the components at positions `1, …, k-1`, and
`n_{k-1}` is the hybrid component, at position `0`. The paper's tree edges `t₀, …, t_{k-3}` are
`Ω.edgeLen 1, …, Ω.edgeLen (k-2)`, its hybrid edge `t_{k-2}` (inheritance `1 - γ`) is
`Ω.edgeLen (k-1)` and `t_{k-1}` (inheritance `γ`) is `Ω.edgeLen 0`.

The statements hold for every rooting of the semi-directed network, and for level-1 networks with
any number of hybridizations, the cycle `Ω` being the hybridization of interest (the paper's
statements are for one hybridization; the main text and S1 Text, §3.3, extend them to level-1
networks). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real

universe u

local notation "PNet" => Phylogenetics.Net

variable {X : Type u} [DecidableEq X]

/-- The factor `Y` of the 3-cycle above a pair of taxa (Network 1 of S1 Text, on `n` taxa): two
lineages of the hybrid component that reach the hybrid node apart give the split of their pair with
probability `1 - (2/3) Y` when the two other components each send one lineage,
`Y = γ² e^{-w₀} + (1-γ)² e^{-w₂} + γ(1-γ)(3 - e^{-w₁})`. -/
def threeCycleY (γ w₀ w₁ w₂ : ℝ) : ℝ :=
  γ ^ 2 * exp (-w₀) + (1 - γ) ^ 2 * exp (-w₂) + γ * (1 - γ) * (3 - exp (-w₁))

/-! ### `k = 2` -/

/-- **A 2-cycle is never detectable** (`snaq:detectN`; main text): for every network under A1
whose cycle `Ω` has two nodes, a network with the parameters of `N'` (the cycle replaced by an edge
of transformed length) has the same quartet CFs. -/
theorem twoCycle_not_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 2) :
    ¬ Detectable N Ω := by
  sorry

/-! ### `k = 3` -/

/-- **A 3-cycle whose hybrid node is above one taxon, next to a component of one taxon, is never
detectable** (`snaq:detectN`; main text, "If any two of the three subtrees defined by the
hybridization cycle have only one taxon, then the hybridization is not detectable"; on five taxa,
`Snaq.threeCycle5_not_identifiable`). -/
theorem threeCycle_hybridSingle_not_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N)
    (hk : Ω.size = 3) (h0 : #(Ω.component 0) = 1)
    (h12 : #(Ω.component 1) = 1 ∨ #(Ω.component 2) = 1) :
    ¬ Detectable N Ω := by
  sorry

/-- **E4: a 3-cycle whose hybrid node is above the large subtree can be detected**
(`snaq:detectN`; refutes the main text's "If any two of the three subtrees ... have only one taxon,
then the hybridization is not detectable" in this case). If the hybrid component has two taxa
`h, h'` whose lineages reach the hybrid node apart with probability `π` and `π · Y > 1`, the CF of
`hh' | u w` is below `1/3`, which no network with the parameters of `N'` gives. -/
theorem threeCycle_hybridLarge_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N)
    (hk : Ω.size = 3) (h1 : #(Ω.component 1) = 1) (h2 : #(Ω.component 2) = 1) {h h' : X}
    (hh : h ∈ Ω.component 0) (hh' : h' ∈ Ω.component 0) (hne : h ≠ h')
    (hY : 1 < cyclePairSep Ω 0 h h' *
      threeCycleY Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2)) :
    Detectable N Ω := by
  sorry

/-- **A 3-cycle whose hybrid node is above the large subtree is not detectable for other
parameters** (`snaq:detectN`, E4): if `Y < e^{ℓ}`, `ℓ` the length of the child edge of the hybrid
node, a network with the parameters of `N'` has the same quartet CFs. With
`Snaq.threeCycle_hybridLarge_detectable` the hybridization is detectable on an open set of
parameters and not detectable on another (`Snaq.network1_not_treelike`, `Snaq.network1_treelike_iff`
on four taxa). -/
theorem threeCycle_hybridLarge_not_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N)
    (hk : Ω.size = 3) (h1 : #(Ω.component 1) = 1) (h2 : #(Ω.component 2) = 1)
    (hY : threeCycleY Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) < exp Ω.ℓ) :
    ¬ Detectable N Ω := by
  sorry

/-- **The sufficient conditions for `k = 3`** (`snaq:idnK`; S1 Text, §2.2), with the hypothesis that
at least two of the three subtrees have two taxa or more (E10; the main text, "It is, if instead at
least two subtrees contain more than one taxon"). The paper's conditions `t₁₀, t₁₁, t₁₂ < ∞`,
`t₀ > 0`, `γ ∈ (0, 1)`,
`(1-γ)(1 - e^{-t₁}) ≠ γ((1 - e^{-t₂}) + (1 - e^{-t₀}))` and
`γ(1 - e^{-t₂}) ≠ (1-γ)((1 - e^{-t₀}) + (1 - e^{-t₁}))`, with `t₀ = Ω.edgeLen 1`,
`t₁ = Ω.edgeLen 2` (hybrid edge of `1 - γ`) and `t₂ = Ω.edgeLen 0` (hybrid edge of `γ`). -/
theorem threeCycle_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 3)
    (hbig : 2 ≤ #((range 3).filter fun i => 2 ≤ #(Ω.component i)))
    (ht₀ : 0 < Ω.edgeLen 1) (hγ₀ : 0 < Ω.γ) (hγ₁ : Ω.γ < 1)
    (hc₁ : (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) ≠
      Ω.γ * ((1 - exp (-Ω.edgeLen 0)) + (1 - exp (-Ω.edgeLen 1))))
    (hc₂ : Ω.γ * (1 - exp (-Ω.edgeLen 0)) ≠
      (1 - Ω.γ) * ((1 - exp (-Ω.edgeLen 1)) + (1 - exp (-Ω.edgeLen 2)))) :
    Detectable N Ω := by
  sorry

/-- **E10: the sufficient conditions for `k = 3` as printed do not suffice** (`snaq:idnK`): there
is a network with a 3-cycle, under A1, that satisfies them and whose hybridization is not
detectable (its hybrid node is above one taxon, next to a component of one taxon). -/
theorem threeCycle_detectable_printed_false :
    ∃ (N : PNet (Fin 5)) (Ω : N.Cycle), A1 N ∧ Ω.size = 3 ∧ 0 < Ω.edgeLen 1 ∧ 0 < Ω.γ ∧
      Ω.γ < 1 ∧
      (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) ≠
        Ω.γ * ((1 - exp (-Ω.edgeLen 0)) + (1 - exp (-Ω.edgeLen 1))) ∧
      Ω.γ * (1 - exp (-Ω.edgeLen 0)) ≠
        (1 - Ω.γ) * ((1 - exp (-Ω.edgeLen 1)) + (1 - exp (-Ω.edgeLen 2))) ∧
      ¬ Detectable N Ω := by
  sorry

/-- **The conditions for `k = 3` fail only on a null set** (`snaq:idnK`; "we use the terms detectable
or identifiable in their generic sense ... all these conditions are met except on a subset of
measure zero"): in the coordinates `(γ, t₂, t₀, t₁) = (Ω.γ, Ω.edgeLen 0, Ω.edgeLen 1,
Ω.edgeLen 2)`, the set where one of the two inequalities fails has Lebesgue measure `0`. -/
theorem threeCycle_conditions_null :
    MeasureTheory.volume {v : Fin 4 → ℝ |
      (1 - v 0) * (1 - exp (-v 3)) = v 0 * ((1 - exp (-v 1)) + (1 - exp (-v 2))) ∨
      v 0 * (1 - exp (-v 1)) = (1 - v 0) * ((1 - exp (-v 2)) + (1 - exp (-v 3)))} = 0 := by
  sorry

/-! ### `k ≥ 4` -/

/-- **The sufficient conditions for `k = 4`** (`snaq:idnK`; S1 Text, §2.2): `t₁₂, t₁₃ < ∞`,
`t₀, t₁ > 0`, `γ ∈ (0, 1)` and `γ(1 - e^{-t₃}) ≠ (1-γ)((1 - e^{-t₁}) + (1 - e^{-t₂}))`, with
`t₀ = Ω.edgeLen 1`, `t₁ = Ω.edgeLen 2`, `t₂ = Ω.edgeLen 3` (hybrid edge of `1 - γ`) and
`t₃ = Ω.edgeLen 0` (hybrid edge of `γ`). -/
theorem fourCycle_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 4)
    (ht₀ : 0 < Ω.edgeLen 1) (ht₁ : 0 < Ω.edgeLen 2) (hγ₀ : 0 < Ω.γ) (hγ₁ : Ω.γ < 1)
    (hc : Ω.γ * (1 - exp (-Ω.edgeLen 0)) ≠
      (1 - Ω.γ) * ((1 - exp (-Ω.edgeLen 2)) + (1 - exp (-Ω.edgeLen 3)))) :
    Detectable N Ω := by
  sorry

/-- **The sufficient conditions for `k = 5`** (`snaq:idnK`; S1 Text, §2.2): `t₁₃, t₁₄ < ∞`,
`t₀, t₁, t₂ > 0`, `γ ∈ (0, 1)` and `γ(1 - e^{-t₄}) ≠ (1-γ)((1 - e^{-t₂}) + (1 - e^{-t₃}))`, with
`tᵢ = Ω.edgeLen (i + 1)` for `i ≤ 2`, `t₃ = Ω.edgeLen 4` (hybrid edge of `1 - γ`) and
`t₄ = Ω.edgeLen 0` (hybrid edge of `γ`). -/
theorem fiveCycle_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 5)
    (ht₀ : 0 < Ω.edgeLen 1) (ht₁ : 0 < Ω.edgeLen 2) (ht₂ : 0 < Ω.edgeLen 3) (hγ₀ : 0 < Ω.γ)
    (hγ₁ : Ω.γ < 1)
    (hc : Ω.γ * (1 - exp (-Ω.edgeLen 0)) ≠
      (1 - Ω.γ) * ((1 - exp (-Ω.edgeLen 3)) + (1 - exp (-Ω.edgeLen 4)))) :
    Detectable N Ω := by
  sorry

/-- **Hybridizations with `k ≥ 4` are detectable** (`snaq:detectN`; main text, "In general,
hybridizations with `k ≥ 4` can be detected if `n ≥ 5`"): under A1 alone, for every parameter. -/
theorem cycle_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : 4 ≤ Ω.size) :
    Detectable N Ω := by
  sorry

/-! ### Branches of length `0` -/

/-- **A branch of length `0`** (`snaq:detectN`; main text, "we found that `N` and `N'` were not
distinguishable when `t_b = 0` ... for some tree branches `b`, implying ... a hard polytomy"):
a 4-cycle on four taxa, with `γ ∈ (0, 1)` and one tree edge of the cycle of length `0`, has the
quartet CFs of a network with the parameters of `N'`. -/
theorem detect_zero_branch :
    ∃ (N : PNet (Fin 4)) (Ω : N.Cycle), Ω.size = 4 ∧ 0 < Ω.γ ∧ Ω.γ < 1 ∧ Ω.edgeLen 1 = 0 ∧
      ∃ (N₂ : PNet (Fin 4)) (Ω₂ : N₂.Cycle), Ω₂.components = Ω.components ∧ Ω₂.γ = 0 ∧
        SameCFs N N₂ := by
  sorry

end Snaq
