module

public import Snaq.Identifiability.Defs
public import Snaq.Components.Pairs
import Snaq.Identifiability.Inversion
import Phylogenetics.ForMathlib.Analysis.AnalyticZeroSet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Identifiability of branch lengths and inheritance probabilities on `n` taxa (main text;
S1 Text, §3.2-3.3)

The main text: "If `n ≥ 5` ... If `k ≥ 5`, all the parameters are identifiable. If `k ≤ 3`,
parameters are not identifiable. If `k = 4`, parameters are identifiable if either `n₀ ≥ 2` (or
`n₂`, symmetrically), or if both `n₁` and `n₃ ≥ 2` ... a good diamond. Parameters are not all
identifiable in the remaining 2 cases, which we call bad diamonds I and II." "Practical
consequences": for a good triangle "we enforced `t₁₂ = 0` to make the other 6 parameters
identifiable"; for bad diamonds I the composite parameters `γ(1 - e^{-t₀})` and
`(1-γ)(1 - e^{-t₁})` are identifiable; for bad diamonds II "we set `t₁₃ = 0` and kept the other 5
parameters". S1 Text, §3.2, adds which lengths are irrelevant, and §3.3 extends the results to
level-1 networks with several hybridizations through transformed branch lengths.

The quartet CFs of `N` depend on the parameters of the cycle `Ω` through its inheritance probability
`Ω.γ`, its edge lengths `Ω.edgeLen m` and, for each component with two taxa or more, the separations
of its pairs of taxa `Snaq.cyclePairSep Ω i a b` (`Snaq.quartetCF_eq_pairCycleCF`). The separation
of a pair is the paper's transformed length `t̃₁ᵢ = -log π` of the edge to the component (S1 Text,
§3.3); for a pair of an attached tree whose path meets at its root, `π = e^{-t₁ᵢ}`. The statements
below are about these quantities, for every rooting and for level-1 networks with any number of
hybridizations; the positions and lengths are as in `Snaq.Identifiability.Detection` (the paper's
`n₀, …, n_{k-2}` at positions `1, …, k-1`, the hybrid component at `0`).

The paper establishes the identifiability results by counting algebraically independent equations
with Macaulay2 (S1 Text, §3.1), which gives finitely many solutions, not uniqueness (E11). The proofs
here identify the parameters from explicit quartet CFs. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real

universe u

local notation "PNet" => Phylogenetics.Net

variable {X : Type u} [DecidableEq X]

/-! ### `k ≥ 5` and `k = 4`: identifiable -/

/-- **For `k ≥ 5` all the parameters are identifiable** (`snaq:paramsN`, `snaq:parK`; main text;
S1 Text, §3.2-3.3): two networks under A1 with cycles of the same components and the same quartet
CFs have the same inheritance probability, the same lengths of the tree edges of the cycle, the
same lengths of the hybrid edges if the hybrid component has two taxa or more, and the same
separation of every pair of taxa of a component. -/
theorem cycle_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : 5 ≤ Ω.size)
    (N₂ : PNet X) (Ω₂ : N₂.Cycle) (hA₂ : A1 N₂) (hc : Ω₂.components = Ω.components)
    (h : SameCFs N N₂) :
    Ω₂.γ = Ω.γ ∧ (∀ m, 1 ≤ m → m ≤ Ω.size - 2 → Ω₂.edgeLen m = Ω.edgeLen m) ∧
      (2 ≤ #(Ω.component 0) →
        Ω₂.edgeLen 0 = Ω.edgeLen 0 ∧ Ω₂.edgeLen (Ω.size - 1) = Ω.edgeLen (Ω.size - 1)) ∧
      ∀ i < Ω.size, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        cyclePairSep Ω₂ i a b = cyclePairSep Ω i a b := by
  sorry

/-- The quantity whose vanishing makes the parameters of a 4-cycle with two taxa below its hybrid
node degenerate (`Snaq.fourCycle_identifiable_of_opposite`, `Snaq.badDiamond2_identifiable`):
`D = (1-γ)((1 - e^{-w₂}) + (1 - e^{-w₃})) - γ((1 - e^{-w₀}) + (1 - e^{-w₁}))`, the edges of the
cycle being `w₀` (hybrid edge of `γ`), `w₁`, `w₂`, `w₃` (hybrid edge of `1 - γ`). -/
def diamondD (γ w₀ w₁ w₂ w₃ : ℝ) : ℝ :=
  (1 - γ) * ((1 - exp (-w₂)) + (1 - exp (-w₃))) - γ * ((1 - exp (-w₀)) + (1 - exp (-w₁)))

/-- **A good diamond with a large component next to a hybrid edge is identifiable**
(`snaq:paramsN`, `snaq:parK`; main text; S1 Text, §3.2): for `k = 4`, if `n₀ ≥ 2` or `n₂ ≥ 2` (the
components at positions `1` and `3`, next to the hybrid edges), the parameters are identifiable as
for `k ≥ 5`, for every parameter under A1. -/
theorem fourCycle_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 4)
    (hgood : 2 ≤ #(Ω.component 1) ∨ 2 ≤ #(Ω.component 3))
    (N₂ : PNet X) (Ω₂ : N₂.Cycle) (hA₂ : A1 N₂) (hc : Ω₂.components = Ω.components)
    (h : SameCFs N N₂) :
    Ω₂.γ = Ω.γ ∧ Ω₂.edgeLen 1 = Ω.edgeLen 1 ∧ Ω₂.edgeLen 2 = Ω.edgeLen 2 ∧
      (2 ≤ #(Ω.component 0) → Ω₂.edgeLen 0 = Ω.edgeLen 0 ∧ Ω₂.edgeLen 3 = Ω.edgeLen 3) ∧
      ∀ i < 4, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        cyclePairSep Ω₂ i a b = cyclePairSep Ω i a b := by
  sorry

/-- **A good diamond with large opposite components is generically identifiable**
(`snaq:paramsN`, `snaq:parK`; main text, "or if both `n₁` and `n₃ ≥ 2`"): for `k = 4`, if the
hybrid component and the component opposite the hybrid node have two taxa or more, the parameters
are identifiable wherever `diamondD ≠ 0`, a set whose complement is null
(`Snaq.diamondD_null`); where `diamondD = 0` and the components next to the hybrid edges have one
taxon, they are not (`Snaq.fourCycle_not_identifiable_of_diamondD`). -/
theorem fourCycle_identifiable_of_opposite (N : PNet X) (Ω : N.Cycle) (hA : A1 N)
    (hk : Ω.size = 4) (h0 : 2 ≤ #(Ω.component 0)) (h2 : 2 ≤ #(Ω.component 2))
    (hD : diamondD Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) (Ω.edgeLen 3) ≠ 0)
    (N₂ : PNet X) (Ω₂ : N₂.Cycle) (hA₂ : A1 N₂) (hc : Ω₂.components = Ω.components)
    (h : SameCFs N N₂) :
    Ω₂.γ = Ω.γ ∧ (∀ m < 4, Ω₂.edgeLen m = Ω.edgeLen m) ∧
      ∀ i < 4, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        cyclePairSep Ω₂ i a b = cyclePairSep Ω i a b := by
  sorry

/-- **The set where `diamondD` vanishes is null** (the generic sense of the paper): in the
coordinates `(γ, w₀, w₁, w₂, w₃)`. -/
theorem diamondD_null :
    MeasureTheory.volume {v : Fin 5 → ℝ | diamondD (v 0) (v 1) (v 2) (v 3) (v 4) = 0} = 0 := by
  refine AnalyticOnNhd.volume_setOf_eq_zero (fun v _ => ?_) ⟨![0, 0, 0, 1, 0], ?_⟩
  · have hc : ∀ i : Fin 5, AnalyticAt ℝ (fun v : Fin 5 → ℝ => v i) v := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).analyticAt v
    have he : ∀ i : Fin 5, AnalyticAt ℝ (fun v : Fin 5 → ℝ => 1 - exp (-v i)) v := fun i =>
      analyticAt_const.sub (analyticAt_rexp.comp (hc i).neg)
    exact ((analyticAt_const.sub (hc 0)).mul ((he 3).add (he 4))).sub
      ((hc 0).mul ((he 1).add (he 2)))
  · have h1 : exp (-1 : ℝ) < 1 := exp_lt_one_iff.2 (by norm_num)
    simp only [diamondD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, neg_zero,
      exp_zero, sub_self, sub_zero, zero_mul, one_mul, add_zero]
    linarith

/-- **Where `diamondD` vanishes, a diamond with large hybrid and opposite components and one taxon
next to the hybrid edges is not identifiable**: such a network with all edges of positive length
has the quartet CFs of a network under A1 with a cycle of the same components and another
inheritance probability. -/
theorem fourCycle_not_identifiable_of_diamondD (N : PNet X) (Ω : N.Cycle) (hA : A1Pos N)
    (hk : Ω.size = 4) (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1)
    (hD : diamondD Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) (Ω.edgeLen 3) = 0) :
    NotIdentifiable N Ω := by
  sorry

/-! ### Bad diamond I -/

/-- **Bad diamond I: the CFs are functions of `x`, `y` and the separations of the large
component** (`snaq:practical`, `snaq:par5` on `n` taxa; S1 Text, §3.1: "The quartet CFs can be
expressed in terms of the following 3 parameters only ... `x = γ(1 - e^{-t₀})`,
`y = (1-γ)(1 - e^{-t₁})` and `t₁₁`"). In a bad diamond I (`k = 4`, `n₁ ≥ 2` at position `2`, the
other components of one taxon), two networks with the same `x`, `y` and separations of the pairs of
the large component have the same CF on every set of four taxa with at most two in each
component. -/
theorem badDiamond1_reparam (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup) (N₂ : PNet X)
    (Ω₂ : N₂.Cycle) (hN₂ : N₂.leaves.Nodup) (hk : Ω.size = 4) (h0 : #(Ω.component 0) = 1)
    (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1)
    (hc : Ω₂.components = Ω.components)
    (hx : Ω₂.γ * (1 - exp (-Ω₂.edgeLen 1)) = Ω.γ * (1 - exp (-Ω.edgeLen 1)))
    (hy : (1 - Ω₂.γ) * (1 - exp (-Ω₂.edgeLen 2)) = (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)))
    (hπ : ∀ a ∈ Ω.component 2, ∀ b ∈ Ω.component 2, a ≠ b →
      cyclePairSep Ω₂ 2 a b = cyclePairSep Ω 2 a b)
    (x : Fin 4 → X) (hx_inj : Function.Injective x) (pos : Fin 4 → ℕ)
    (hpos : ∀ l, pos l < 4) (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = N₂.quartetCF (x 0) (x 1) (x 2) (x 3) := by
  sorry

/-- **Bad diamond I: `x`, `y` and the separations of the large component are identifiable**
(`snaq:practical`; S1 Text, §3.1, on `n` taxa). -/
theorem badDiamond1_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 4)
    (h0 : #(Ω.component 0) = 1) (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1)
    (h2 : 2 ≤ #(Ω.component 2)) (N₂ : PNet X) (Ω₂ : N₂.Cycle) (hA₂ : A1 N₂)
    (hc : Ω₂.components = Ω.components) (h : SameCFs N N₂) :
    Ω₂.γ * (1 - exp (-Ω₂.edgeLen 1)) = Ω.γ * (1 - exp (-Ω.edgeLen 1)) ∧
      (1 - Ω₂.γ) * (1 - exp (-Ω₂.edgeLen 2)) = (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) ∧
      ∀ a ∈ Ω.component 2, ∀ b ∈ Ω.component 2, a ≠ b →
        cyclePairSep Ω₂ 2 a b = cyclePairSep Ω 2 a b := by
  sorry

/-- **Bad diamond I: `(γ, t₀, t₁)` is not identifiable** (`snaq:paramsN`, `snaq:parK`): every bad
diamond I under A1 has the quartet CFs of a network of the same shape under A1 with another
inheritance probability. -/
theorem badDiamond1_not_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 4)
    (h0 : #(Ω.component 0) = 1) (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1)
    (h2 : 2 ≤ #(Ω.component 2)) :
    NotIdentifiable N Ω := by
  sorry

/-! ### Bad diamond II -/

/-- **Bad diamond II: not identifiable** (`snaq:paramsN`, `snaq:parK`; S1 Text, §3.2: "6 parameters
are needed around the hybridization and we found only 5 algebraically independent equations"):
`k = 4`, `n₃ ≥ 2` (the hybrid component), the other components of one taxon. -/
theorem badDiamond2_not_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1Pos N) (hk : Ω.size = 4)
    (h0 : 2 ≤ #(Ω.component 0)) (h1 : #(Ω.component 1) = 1) (h2 : #(Ω.component 2) = 1)
    (h3 : #(Ω.component 3) = 1) :
    NotIdentifiable N Ω := by
  sorry

/-- **Bad diamond II with `t₁₃ = 0`: the other 5 parameters are identifiable**
(`snaq:practical`; main text, "For bad diamonds II, we set `t₁₃ = 0` and kept the other 5
parameters `(γ, t₀, t₁, t₂, t₃)`"). With `t₁₃ = 0`, two taxa `h, h'` of the hybrid component whose
paths meet at its root reach the hybrid node apart: their separation is `1`. Two such networks with
the same quartet CFs have the same inheritance probability and the same edge lengths of the cycle,
wherever `diamondD ≠ 0` (a set whose complement is null, `Snaq.diamondD_null`; where it vanishes
they are not identifiable). -/
theorem badDiamond2_identifiable (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup)
    (hk : Ω.size = 4) (h1 : #(Ω.component 1) = 1) (h2 : #(Ω.component 2) = 1)
    (h3 : #(Ω.component 3) = 1) (hγ₀ : 0 < Ω.γ) (hγ₁ : Ω.γ < 1)
    (hw : ∀ m < 4, 0 ≤ Ω.edgeLen m) (hw₁ : 0 < Ω.edgeLen 1) (hw₂ : 0 < Ω.edgeLen 2)
    (N₂ : PNet X) (Ω₂ : N₂.Cycle) (hN₂ : N₂.leaves.Nodup) (hγ₂₀ : 0 < Ω₂.γ) (hγ₂₁ : Ω₂.γ < 1)
    (hw₂' : ∀ m < 4, 0 ≤ Ω₂.edgeLen m) (hc : Ω₂.components = Ω.components)
    {h h' : X} (hh : h ∈ Ω.component 0) (hh' : h' ∈ Ω.component 0) (hne : h ≠ h')
    (hπ : cyclePairSep Ω 0 h h' = 1) (hπ₂ : cyclePairSep Ω₂ 0 h h' = 1)
    (hD : diamondD Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) (Ω.edgeLen 3) ≠ 0)
    (hs : SameCFs N N₂) :
    Ω₂.γ = Ω.γ ∧ ∀ m < 4, Ω₂.edgeLen m = Ω.edgeLen m := by
  sorry

/-! ### `k ≤ 3`: not identifiable -/

/-- **For `k = 2` the parameters are not identifiable** (`snaq:paramsN`; main text, "If `k ≤ 3`,
parameters are not identifiable"). -/
theorem twoCycle_not_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1Pos N) (hk : Ω.size = 2) :
    NotIdentifiable N Ω := by
  sorry

/-- **For `k = 3` the parameters are not identifiable** (`snaq:paramsN`, `snaq:parK`; main text;
S1 Text, §3.2: "the parameters are not identifiable if `n ≤ 5`. If `n ≥ 6` and `nᵢ ≥ 2` for all
`i` ... 6 algebraically independent equations and 7 parameters. Thus, the 7 parameters are not
identifiable"), whatever the sizes of the components. -/
theorem threeCycle_not_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1Pos N) (hk : Ω.size = 3) :
    NotIdentifiable N Ω := by
  sorry

/-! ### Irrelevant lengths -/

/-- **Irrelevant lengths** (`snaq:irrelevant`; S1 Text, §3.2: "if `nᵢ = 1` then the branch leading
to subnetwork `i` is an external branch, and its length `t₁ᵢ` is irrelevant for any CF ... the hybrid
branch lengths ... are also irrelevant, as they only have 1 descendant"). The CF of four taxa with at
most two in each component of `Ω` is the same for two networks with cycles of the same components
that agree on `γ`, on the tree edges of the cycle, on the hybrid edges if the hybrid component has
two taxa or more, and on the separations of the pairs of taxa: the edges to components of one
taxon, and the hybrid edges of a hybrid component of one taxon, do not enter. -/
theorem irrelevant_lengths (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup) (N₂ : PNet X)
    (Ω₂ : N₂.Cycle) (hN₂ : N₂.leaves.Nodup) (hc : Ω₂.components = Ω.components)
    (hγ : Ω₂.γ = Ω.γ) (hw : ∀ m, 1 ≤ m → m ≤ Ω.size - 2 → Ω₂.edgeLen m = Ω.edgeLen m)
    (hhyb : 2 ≤ #(Ω.component 0) →
      Ω₂.edgeLen 0 = Ω.edgeLen 0 ∧ Ω₂.edgeLen (Ω.size - 1) = Ω.edgeLen (Ω.size - 1))
    (hπ : ∀ i < Ω.size, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
      cyclePairSep Ω₂ i a b = cyclePairSep Ω i a b)
    (x : Fin 4 → X) (hx_inj : Function.Injective x) (pos : Fin 4 → ℕ)
    (hpos : ∀ l, pos l < Ω.size) (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = N₂.quartetCF (x 0) (x 1) (x 2) (x 3) := by
  have hS := size_eq_of_components Ω hc
  have hC := component_eq_of_components Ω hc
  -- the same separations serve both networks
  obtain ⟨ρ, hρN⟩ := exists_sep Ω x pos htwo
  have hρN₂ : ∀ l l', l < l' → pos l = pos l' →
      ρ (pos l) = cyclePairSep Ω₂ (pos l) (x l) (x l') := fun l l' hll hp => by
    rw [hρN l l' hll hp, hπ (pos l) (hpos l) (x l) (hmem l) (x l') (hp ▸ hmem l')
      (hx_inj.ne hll.ne)]
  rw [quartetCF_eq_pairCycleCF N hN Ω x hx_inj pos hpos hmem htwo ρ hρN,
    quartetCF_eq_pairCycleCF N₂ hN₂ Ω₂ x hx_inj pos (fun l => hS ▸ hpos l)
      (fun l => by rw [hC]; exact hmem l) htwo ρ hρN₂, hS, hγ]
  refine (pairCycleCF_congr_w Ω.γ ρ pos hpos (fun m h1 h2 => hw m h1 h2)
    fun ⟨l, l', hll, h0, h0'⟩ => hhyb ?_).symm
  have hsub : ({x l, x l'} : Finset X) ⊆ Ω.component 0 := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact h0 ▸ hmem l
    · exact h0' ▸ hmem l'
  have := card_le_card hsub
  rwa [card_pair (hx_inj.ne hll)] at this

/-! ### Separations and branch lengths -/

/-- **The separation of two taxa across the root of a subnetwork is `e^{-t₁ᵢ}`** (S1 Text, §3.2-3.3:
the length `t₁ᵢ` of the edge to a subnetwork, and "a pair of taxa from subnetwork `i` ... separated
from the cycle by a branch of untransformed length `t₁ᵢ`"). For a subnetwork whose root is a tree
node, and a taxon on each side of it, the two lineages reach the root apart and coalesce on the edge
of length `b` above it with probability `1 - e^{-b}`. -/
theorem pairSep_tree (ℓ₁ ℓ₂ b : ℝ) (M₁ M₂ : PNet X) (hM : (Phylogenetics.Net.tree ℓ₁ M₁ ℓ₂ M₂).leaves.Nodup)
    {a a' : X} (ha : a ∈ M₁.taxa) (ha' : a' ∈ M₂.taxa) :
    pairSep (.tree ℓ₁ M₁ ℓ₂ M₂) b a a' = exp (-b) := by
  have hnd : (M₁.leaves ++ M₂.leaves).Nodup := hM
  have hdisj := List.disjoint_of_nodup_append hnd
  have ha₂ : a ∉ M₂.taxa := fun h =>
    hdisj (List.mem_toFinset.1 ha) (List.mem_toFinset.1 h)
  have ha'₁ : a' ∉ M₁.taxa := fun h =>
    hdisj (List.mem_toFinset.1 h) (List.mem_toFinset.1 ha')
  -- each side sends one lineage, unchanged
  have hs₁ : M₁.sampledForest ![a, a'] = {{0}} := by
    ext C
    simp only [Phylogenetics.Net.sampledForest, mem_image, mem_filter, mem_univ, true_and,
      mem_singleton]
    constructor
    · rintro ⟨l, hl, rfl⟩
      fin_cases l
      · rfl
      · exact absurd hl ha'₁
    · rintro rfl
      exact ⟨0, ha, rfl⟩
  have hs₂ : M₂.sampledForest ![a, a'] = {{1}} := by
    ext C
    simp only [Phylogenetics.Net.sampledForest, mem_image, mem_filter, mem_univ, true_and,
      mem_singleton]
    constructor
    · rintro ⟨l, hl, rfl⟩
      fin_cases l
      · exact absurd hl ha₂
      · rfl
    · rintro rfl
      exact ⟨1, ha', rfl⟩
  have hc₁ : #(univ.filter fun l => (![a, a'] : Fin 2 → X) l ∈ M₁.taxa) ≤ 1 := by
    refine card_le_one.2 fun l hl l' hl' => ?_
    simp only [mem_filter, mem_univ, true_and] at hl hl'
    fin_cases l <;> fin_cases l' <;> simp_all
  have hc₂ : #(univ.filter fun l => (![a, a'] : Fin 2 → X) l ∈ M₂.taxa) ≤ 1 := by
    refine card_le_one.2 fun l hl l' hl' => ?_
    simp only [mem_filter, mem_univ, true_and] at hl hl'
    fin_cases l <;> fin_cases l' <;> simp_all
  have hF₁ : IsForest ({{0}} : Finset (Finset (Fin 2))) := by
    refine ⟨by simp, by simp⟩
  have hF₂ : IsForest ({{1}} : Finset (Finset (Fin 2))) := by
    refine ⟨by simp, by simp⟩
  have hF : IsForest ({{0}, {1}} : Finset (Finset (Fin 2))) := by
    refine ⟨by simp, ?_⟩
    decide
  unfold pairSep
  simp only [Phylogenetics.Net.forestDist]
  rw [Phylogenetics.Net.forestDist_of_card_le_one M₁ _ hc₁,
    Phylogenetics.Net.forestDist_of_card_le_one M₂ _ hc₂, hs₁, hs₂,
    single_vecMul_kingmanTransition hF₁ (by decide), single_vecMul_kingmanTransition hF₂ (by decide),
    forestUnion_single_single,
    show ({{0}} ∪ {{1}} : Finset (Finset (Fin 2))) = {{0}, {1}} by decide,
    single_vecMul_kingmanTransition_two hF (A := {0}) (B := {1}) (by decide) (by decide)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_true]
  rw [ite_eq_right (by decide)]
  ring

/-- **The lengths `t₁ᵢ` of the edges to the subnetworks are identifiable where the separations
are** (`snaq:parK`; S1 Text, §3.2, "the length `t₁ᵢ` of the edge attaching subnetwork `i` is
identifiable"): if two cycles have, at position `i`, attached subnetworks whose roots are tree nodes
with the taxa `a` and `a'` on the two sides in both, and the same separation of `a, a'`, the edges
attaching them have the same length. With `Snaq.cycle_identifiable` and
`Snaq.fourCycle_identifiable` this identifies `t₁ᵢ`. -/
theorem stem_eq_of_cyclePairSep {N N₂ : PNet X} (Ω : N.Cycle) (Ω₂ : N₂.Cycle) (i : ℕ)
    {b b₂ ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ} {M₁ M₂ M₁' M₂' : PNet X}
    (hp : (cyclePendants Ω).getD i none = some (b, .tree ℓ₁ M₁ ℓ₂ M₂))
    (hp₂ : (cyclePendants Ω₂).getD i none = some (b₂, .tree ℓ₁' M₁' ℓ₂' M₂'))
    (hN : (Phylogenetics.Net.tree ℓ₁ M₁ ℓ₂ M₂).leaves.Nodup) (hN₂ : (Phylogenetics.Net.tree ℓ₁' M₁' ℓ₂' M₂').leaves.Nodup)
    {a a' : X} (ha : a ∈ M₁.taxa) (ha' : a' ∈ M₂.taxa) (ha₂ : a ∈ M₁'.taxa)
    (ha₂' : a' ∈ M₂'.taxa) (h : cyclePairSep Ω₂ i a a' = cyclePairSep Ω i a a') : b₂ = b := by
  simp only [cyclePairSep, hp, hp₂] at h
  rw [pairSep_tree ℓ₁' ℓ₂' b₂ M₁' M₂' hN₂ ha₂ ha₂', pairSep_tree ℓ₁ ℓ₂ b M₁ M₂ hN ha ha'] at h
  exact neg_injective (exp_injective h)

/-! ### The good triangle with `t₁₂ = 0` -/

/-- A cherry on the taxa `i, j`, with pendant edges of length `1`. -/
def cherry (i j : Fin 6) : PNet (Fin 6) := .tree 1 (.leaf i) 1 (.leaf j)

/-- **A good triangle on six taxa** (Fig. 5, `k = 3`, `n₀ = n₁ = n₂ = 2`): the cycle has the hybrid
edge of `γ` (length `θ 3`, the paper's `t₂`) from the node of the cherry `{2, 3}` (pendant edge
`θ 4`, `t₁₀`), the tree edge `θ 1` (`t₀`) to the node of the cherry `{4, 5}` (pendant edge `θ 5`,
`t₁₁`), and the hybrid edge `θ 2` (`t₁`) from that node; the hybrid node is the parent of the
cherry `{0, 1}` by an edge of length `ℓ` (`t₁₂`); `γ = θ 0`. The root is the middle of the tree
edge of the cycle. -/
def goodTriangle6 (θ : Fin 6 → ℝ) (ℓ : ℝ) : PNet (Fin 6) :=
  .cycle (θ 0) (.node (θ 1 / 2) (θ 4) (cherry 2 3) (.hyb (θ 3)))
    (.node (θ 1 / 2) (θ 5) (cherry 4 5) (.hyb (θ 2))) ℓ (cherry 0 1)

/-- The parameters of A1 for the good triangle with `t₁₂ = 0`: `γ ∈ (0, 1)` and positive lengths. -/
def GoodTriangleParam (θ : Fin 6 → ℝ) : Prop := θ 0 < 1 ∧ ∀ i, 0 < θ i

/-- **E5: with `t₁₂ = 0` the six other parameters of a good triangle are not identifiable**
(`snaq:practical`; refutes the main text's "we enforced `t₁₂ = 0` to make the other 6 parameters
identifiable" and the caption of Fig. 5, in the main text's sense of generic identifiability,
uniqueness off a set of measure zero, l. 612-615): on a nonempty open set of parameters, another
parameter vector gives the same quartet CFs. S1 Text, §3.1, takes finitely many solutions to mean
generic identifiability (E11); in that sense its "6 of them are identifiable if the remaining
parameter is known" (§3.2) holds, the map being 2-to-1 (`Snaq.goodTriangle_two_to_one`). -/
theorem goodTriangle_not_identifiable :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ θ ∈ U, GoodTriangleParam θ ∧
      ∃ θ', θ' ≠ θ ∧ GoodTriangleParam θ' ∧ SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0) := by
  sorry

/-- The denominator of `goodTriangleGamma`. -/
def goodTriangleDen (g y0 y1 y2 : ℝ) : ℝ :=
  g ^ 2 * y0 ^ 2 * y1 + 2 * g ^ 2 * y0 * y1 * y2 - 4 * g ^ 2 * y0 * y1 - g ^ 2 * y1 ^ 2 +
    g ^ 2 * y1 * y2 ^ 2 - 4 * g ^ 2 * y1 * y2 + 6 * g ^ 2 * y1 - g ^ 2 - 2 * g * y0 * y1 * y2 +
    2 * g * y0 * y1 + g * y1 ^ 2 - 2 * g * y1 * y2 ^ 2 + 6 * g * y1 * y2 - 6 * g * y1 + g +
    y1 * y2 ^ 2 - 2 * y1 * y2 + y1

/-- The involution of the good triangle with `t₁₂ = 0`, in the inheritance probability: with
`(y₀, y₁, y₂) = (e^{-t₂}, e^{-t₀}, e^{-t₁})` (the edges of the cycle from the hybrid edge of `γ`),
the other inheritance probability that gives the same quartet CFs. -/
def goodTriangleGamma (g y0 y1 y2 : ℝ) : ℝ :=
  -(g - 1) * (g * y0 + g * y1 + g * y2 - 3 * g - y2 + 1) *
      (g * y0 * y1 + g * y1 * y2 - g * y1 - g - y1 * y2 + y1) / goodTriangleDen g y0 y1 y2

/-- **The good triangle with `t₁₂ = 0` is 2-to-1** (`snaq:practical`, the corrected statement;
Allman, Baños, Garrote-López and Rhodes 2024, §6, "our computations (not shown) indicate that this
parameterization of CFs is 2-to-1"): if two parameter vectors give the same quartet CFs, their
inheritance probabilities are equal or related by `goodTriangleGamma` (where its denominator does
not vanish). -/
theorem goodTriangle_two_to_one (θ θ' : Fin 6 → ℝ) (hθ : GoodTriangleParam θ)
    (hθ' : GoodTriangleParam θ')
    (hD : goodTriangleDen (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) ≠ 0)
    (h : SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0)) :
    θ' 0 = θ 0 ∨ θ' 0 = goodTriangleGamma (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) := by
  sorry

/-- **In the good triangle with `t₁₂ = 0` the inheritance probability determines the other
parameters** (`snaq:practical`, the corrected statement): two parameter vectors with the same
quartet CFs and the same `γ` are equal. -/
theorem goodTriangle_eq_of_gamma (θ θ' : Fin 6 → ℝ) (hθ : GoodTriangleParam θ)
    (hθ' : GoodTriangleParam θ') (hγ : θ' 0 = θ 0)
    (h : SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0)) : θ' = θ := by
  sorry

end Snaq
