module

public import Snaq.Identifiability.Defs
public import Snaq.Components.Pairs

/-! # The quantities that the quartet CFs of a cycle depend on (S1 Text, §3.1-3.2)

S1 Text counts "algebraically independent equations" with Macaulay2: for a good triangle "6
algebraically independent equations and 7 parameters" (§3.2), for a bad diamond II "6 parameters
are needed around the hybridization and we found only 5 algebraically independent equations" (§3.2;
§3.2 also says, for `k = 5`, that a bad diamond II "originally provided 6 algebraically independent
equations", which contradicts the count of 5). The informative quartet CFs of these cycles are
functions of six, respectively five, explicit quantities of the parameters
(`Snaq.threeCycle_reparam`, `Snaq.badDiamond2_reparam`); with one parameter fixed the parameters are
determined up to finitely many choices (`Snaq.goodTriangle_two_to_one`) or uniquely
(`Snaq.badDiamond2_identifiable`), so these quantities are independent and the counts are six and
five. S1 Text, §3.2, also says that in a bad diamond I the edges to the components of one taxon and
the hybrid edges are "irrelevant and obviously non-identifiable" (`Snaq.badDiamond1_irrelevant`). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real

universe u

local notation "PNet" => Phylogenetics.Net

variable {X : Type u} [DecidableEq X]

/-- The six quantities of a 3-cycle (S1 Text, §3.2) for the separations `p₀, p₁, p₂` of pairs of
taxa in the components at positions `0` (below the hybrid node), `1` and `2`, the inheritance
probability `γ` and `x m = e^{-w_m}`: `(3/2)(1 - CF)` of the split that separates the pairs, for
the quartets `u u' | h w`, `w w' | h u`, `u u' | w w'`, `h h' | u w`, `h h' | u u'`, `h h' | w w'`. -/
def threeCycleE (γ : ℝ) (x : ℕ → ℝ) (p₀ p₁ p₂ : ℝ) : Fin 6 → ℝ :=
  ![p₁ * (γ + (1 - γ) * x 1), p₂ * ((1 - γ) + γ * x 1), p₁ * p₂ * x 1,
    p₀ * (γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 2 + γ * (1 - γ) * (3 - x 1)),
    p₀ * p₁ * (γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 1 * x 2 + 2 * γ * (1 - γ)),
    p₀ * p₂ * (γ ^ 2 * x 0 * x 1 + (1 - γ) ^ 2 * x 2 + 2 * γ * (1 - γ))]

/-- **A 3-cycle: the CFs are functions of six quantities** (`snaq:parK`; S1 Text, §3.2, "If `n ≥ 6`
and `nᵢ ≥ 2` for all `i = 0, 1, 2` ... we have 6 algebraically independent equations and 7
parameters"). Two networks with 3-cycles of the same components, each with two taxa or more, whose
quantities `threeCycleE` agree for every choice of a pair of distinct taxa in each component, have
the same CF on every set of four taxa with at most two in each component. -/
theorem threeCycle_reparam (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup) (N₂ : PNet X)
    (Ω₂ : N₂.Cycle) (hN₂ : N₂.leaves.Nodup) (hk : Ω.size = 3) (hc : Ω₂.components = Ω.components)
    (hn : ∀ i < 3, 2 ≤ #(Ω.component i))
    (hE : ∀ h ∈ Ω.component 0, ∀ h' ∈ Ω.component 0, ∀ u ∈ Ω.component 1, ∀ u' ∈ Ω.component 1,
      ∀ w ∈ Ω.component 2, ∀ w' ∈ Ω.component 2, h ≠ h' → u ≠ u' → w ≠ w' →
      threeCycleE Ω₂.γ (fun m => exp (-Ω₂.edgeLen m)) (cyclePairSep Ω₂ 0 h h')
          (cyclePairSep Ω₂ 1 u u') (cyclePairSep Ω₂ 2 w w') =
        threeCycleE Ω.γ (fun m => exp (-Ω.edgeLen m)) (cyclePairSep Ω 0 h h')
          (cyclePairSep Ω 1 u u') (cyclePairSep Ω 2 w w'))
    (x : Fin 4 → X) (hx : Function.Injective x) (pos : Fin 4 → ℕ) (hpos : ∀ l, pos l < 3)
    (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = N₂.quartetCF (x 0) (x 1) (x 2) (x 3) := by
  sorry

/-- The five quantities of a bad diamond II (S1 Text, §3.2): with one taxon at each of the positions
`1, 2, 3` and the separation `p₀` of a pair of taxa below the hybrid node, the composites
`γ(1 - x₁)`, `(1-γ)(1 - x₂)` of the single-taxon quartets (`x m = e^{-w_m}`) and `(3/2)(1 - CF)` of
the split `h h' | i j` for the pairs of positions `(i, j) = (1, 2), (1, 3), (2, 3)`. -/
def badDiamond2E (γ : ℝ) (x : ℕ → ℝ) (p₀ : ℝ) : Fin 5 → ℝ :=
  ![γ * (1 - x 1), (1 - γ) * (1 - x 2),
    p₀ * (γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 2 * x 3 + γ * (1 - γ) * (3 - x 1)),
    p₀ * (γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 3 + γ * (1 - γ) * (3 - x 1 * x 2)),
    p₀ * (γ ^ 2 * x 0 * x 1 + (1 - γ) ^ 2 * x 3 + γ * (1 - γ) * (3 - x 2))]

/-- **A bad diamond II: the CFs are functions of five quantities** (`snaq:parK`; S1 Text, §3.2, "6
parameters are needed around the hybridization and we found only 5 algebraically independent
equations"). Two bad diamonds II with cycles of the same components whose quantities
`badDiamond2E` agree for every pair of taxa below the hybrid node have the same CF on every set of
four taxa with at most two in each component. -/
theorem badDiamond2_reparam (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup) (N₂ : PNet X)
    (Ω₂ : N₂.Cycle) (hN₂ : N₂.leaves.Nodup) (hk : Ω.size = 4) (h1 : #(Ω.component 1) = 1)
    (h2 : #(Ω.component 2) = 1) (h3 : #(Ω.component 3) = 1)
    (hc : Ω₂.components = Ω.components)
    (hE : ∀ h ∈ Ω.component 0, ∀ h' ∈ Ω.component 0, h ≠ h' →
      badDiamond2E Ω₂.γ (fun m => exp (-Ω₂.edgeLen m)) (cyclePairSep Ω₂ 0 h h') =
        badDiamond2E Ω.γ (fun m => exp (-Ω.edgeLen m)) (cyclePairSep Ω 0 h h'))
    (x : Fin 4 → X) (hx : Function.Injective x) (pos : Fin 4 → ℕ) (hpos : ∀ l, pos l < 4)
    (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = N₂.quartetCF (x 0) (x 1) (x 2) (x 3) := by
  sorry

/-- **A bad diamond I: the irrelevant lengths are not identifiable** (`snaq:irrelevant`; S1 Text,
§3.2, "For a bad diamond I ... `t₁₀`, `t₁₂` and `t₁₃` are irrelevant and obviously non-identifiable
... the hybrid branch lengths `t₂` and `t₃` are also irrelevant"). For a bad diamond I under A1,
changing the child edge of the hybrid node (`t₁₃`) or the hybrid edges (`t₂`, `t₃`) gives a network
of the same shape under A1 with the same quartet CFs. -/
theorem badDiamond1_irrelevant (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 4)
    (h0 : #(Ω.component 0) = 1) (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1) :
    (∃ (N₂ : PNet X) (Ω₂ : N₂.Cycle), Net.SameShape N N₂ ∧ A1 N₂ ∧
      Ω₂.components = Ω.components ∧ SameCFs N N₂ ∧ Ω₂.ℓ ≠ Ω.ℓ) ∧
    ∃ (N₂ : PNet X) (Ω₂ : N₂.Cycle), Net.SameShape N N₂ ∧ A1 N₂ ∧
      Ω₂.components = Ω.components ∧ SameCFs N N₂ ∧ Ω₂.edgeLen 0 ≠ Ω.edgeLen 0 ∧
      Ω₂.edgeLen 3 ≠ Ω.edgeLen 3 := by
  sorry

end Snaq
