module

public import Snaq.Identifiability.Defs
public import Snaq.Components.Pairs
public import Snaq.Identifiability.WitnessDetection
public import Snaq.Identifiability.WitnessConcrete
public import Snaq.Identifiability.WitnessInfinite
import Snaq.Identifiability.Inversion
import Phylogenetics.ForMathlib.Analysis.AnalyticZeroSet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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
whose cycle `Ω` has two nodes, a network with the shape of `N` and the parameters of `N'` (the
cycle replaced by an edge of transformed length) has the same quartet CFs. The witness
(`Snaq.twoCycle_undetectable`): the lineages of `N'` take the hybrid edge of `1 - γ`, of length
`-log (γ² x₀ + (1-γ)² x₁ + 2γ(1-γ))`. -/
theorem twoCycle_not_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 2) :
    Undetectable N Ω :=
  twoCycle_undetectable Ω hA hk

/-! ### `k = 3` -/

/-- **A 3-cycle whose hybrid node is above one taxon, next to a component of one taxon, is never
detectable** (`snaq:detectN`; main text, "If any two of the three subtrees defined by the
hybridization cycle have only one taxon, then the hybridization is not detectable"; on five taxa,
`Snaq.threeCycle5_not_identifiable`). The witness (`Snaq.threeCycle_hybridSingle_undetectable`):
the lineage of the hybrid component takes the hybrid edge next to the other component of one
taxon, and the tree edge of the cycle the length `-log (γ x₁ + 1 - γ)` (or
`-log ((1-γ) x₁ + γ)`). -/
theorem threeCycle_hybridSingle_not_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N)
    (hk : Ω.size = 3) (h0 : #(Ω.component 0) = 1)
    (h12 : #(Ω.component 1) = 1 ∨ #(Ω.component 2) = 1) :
    Undetectable N Ω :=
  threeCycle_hybridSingle_undetectable Ω hA hk h0 h12

/-- **E5: a 3-cycle whose hybrid node is above the large subtree can be detected**
(`snaq:detectN`; refutes the main text's "If any two of the three subtrees ... have only one taxon,
then the hybridization is not detectable" in this case). If the hybrid component has two taxa
`h, h'` whose lineages reach the hybrid node apart with probability `π` and `π · Y > 1`, the CF of
`hh' | u w` is below `1/3`, which no network with the parameters of `N'` gives: the CF of that
quartet is `1 - (2/3) π Y` (`Snaq.pcf_hybPair`), and with `γ' ∈ {0, 1}` it is `1 - (2/3) π' x'`, `π'`
the separation of `h, h'` (at most `1`, `Snaq.cyclePairSep_zero_mem`) and `x'` the exponential of
minus a hybrid edge (at most `1`). -/
theorem threeCycle_hybridLarge_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N)
    (hk : Ω.size = 3) (h1 : #(Ω.component 1) = 1) (h2 : #(Ω.component 2) = 1) {h h' : X}
    (hh : h ∈ Ω.component 0) (hh' : h' ∈ Ω.component 0) (hne : h ≠ h')
    (hY : 1 < cyclePairSep Ω 0 h h' *
      threeCycleY Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2)) :
    Detectable N Ω := by
  intro N₂ Ω₂ hc hA₂ hs
  obtain ⟨u, hu⟩ := card_eq_one.1 h1
  obtain ⟨w, hw⟩ := card_eq_one.1 h2
  have hu' : u ∈ Ω.component 1 := hu ▸ mem_singleton_self u
  have hw' : w ∈ Ω.component 2 := hw ▸ mem_singleton_self w
  -- `CF(h h' | u w) = 1 - (2/3) π Y` for `N`, `1 - (2/3) π' x'` for `N₂`
  have E := sameCF_pair hs hA.1 hA₂.1 Ω Ω₂ hc (r := 0) (j := 1) (k := 2) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hh hh' hne hu' hw'
  rw [hk, pcf_hybPair 3 _ _ _ le_rfl (by norm_num) (by norm_num),
    pcf_hybPair 3 _ _ _ le_rfl (by norm_num) (by norm_num),
    show pathLen Ω.edgeLen 0 1 = Ω.edgeLen 0 from pathLen_succ _ 0,
    show pathLen Ω.edgeLen 1 2 = Ω.edgeLen 1 from pathLen_succ _ 1,
    show pathLen Ω.edgeLen 2 3 = Ω.edgeLen 2 from pathLen_succ _ 2,
    show pathLen Ω₂.edgeLen 0 1 = Ω₂.edgeLen 0 from pathLen_succ _ 0,
    show pathLen Ω₂.edgeLen 1 2 = Ω₂.edgeLen 1 from pathLen_succ _ 1,
    show pathLen Ω₂.edgeLen 2 3 = Ω₂.edgeLen 2 from pathLen_succ _ 2] at E
  have hW₂ := hA₂.weak
  obtain ⟨hπ₀, hπ₁⟩ := cyclePairSep_zero_mem Ω₂ hA₂.1 hW₂ h h'
  have hx0 : exp (-Ω₂.edgeLen 0) ≤ 1 := exp_le_one_iff.2 (by linarith [edgeLen_nonneg Ω₂ hW₂ 0])
  have hx2 : exp (-Ω₂.edgeLen 2) ≤ 1 := exp_le_one_iff.2 (by linarith [edgeLen_nonneg Ω₂ hW₂ 2])
  have hx0' := (exp_pos (-Ω₂.edgeLen 0)).le
  have hx2' := (exp_pos (-Ω₂.edgeLen 2)).le
  unfold threeCycleY at hY
  rcases hA₂.2.2.2.1 with h0 | h1'
  · rw [h0] at E
    nlinarith [mul_le_mul hπ₁ hx2 hx2' zero_le_one]
  · rw [h1'] at E
    nlinarith [mul_le_mul hπ₁ hx0 hx0' zero_le_one]

/-- **A 3-cycle whose hybrid node is above the large subtree is not detectable for other
parameters** (`snaq:detectN`, E5): if `Y < e^{ℓ}`, `ℓ` the length of the child edge of the hybrid
node, a network with the parameters of `N'` has the same quartet CFs. With
`Snaq.threeCycle_hybridLarge_detectable` the hybridization is detectable on an open set of
parameters and not detectable on another (`Snaq.network1_not_treelike`, `Snaq.network1_treelike_iff`
on four taxa). The witness (`Snaq.threeCycle_hybridLarge_undetectable`): the lineages of `N'`
take the hybrid edge of `1 - γ`, and that edge and the child edge of the hybrid node both take the
length `(ℓ - log Y)/2`. -/
theorem threeCycle_hybridLarge_not_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N)
    (hk : Ω.size = 3) (h1 : #(Ω.component 1) = 1) (h2 : #(Ω.component 2) = 1)
    (hY : threeCycleY Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) < exp Ω.ℓ) :
    Undetectable N Ω :=
  threeCycle_hybridLarge_undetectable Ω hA hk h1 h2 hY

/-- **The sufficient conditions for `k = 3`** (`snaq:idnK`; S1 Text, §2.2), with the hypothesis that
at least two of the three subtrees have two taxa or more (E13; the main text, "It is, if instead at
least two subtrees contain more than one taxon"), for any parameters of the model that satisfy
the paper's conditions in place of A1 (`Snaq.Stochastic`; lengths are real numbers, so
`t₁₀, t₁₁, t₁₂ < ∞` always holds). The paper's conditions `t₁₀, t₁₁, t₁₂ < ∞`,
`t₀ > 0`, `γ ∈ (0, 1)`,
`(1-γ)(1 - e^{-t₁}) ≠ γ((1 - e^{-t₂}) + (1 - e^{-t₀}))` and
`γ(1 - e^{-t₂}) ≠ (1-γ)((1 - e^{-t₀}) + (1 - e^{-t₁}))`, with `t₀ = Ω.edgeLen 1`,
`t₁ = Ω.edgeLen 2` (hybrid edge of `1 - γ`) and `t₂ = Ω.edgeLen 0` (hybrid edge of `γ`).

The paper finds the conditions by computer algebra and does not give the computation; the argument
here is the formalization's own, by product relations among the CFs. Take `h, h'` in the hybrid
component, `u, u'` at position `1`, `w, w'` at position `2` (as many as the components hold), and
write `eᵢ = (3/2)(1 - CFᵢ)` for the quartets `uu'|hw`, `ww'|hu`, `uu'|ww'`, `hh'|uw`, `hh'|uu'` and
`hh'|ww'`. With `γ' ∈ {0, 1}` every network satisfies `e₁e₂ = e₃`, `e₄e₁ = e₅` and `e₄e₂ = e₆`;
for `N` the differences are `γ(1-γ)π₁π₂(1-x₁)²`, `γ(1-γ)π₀π₁(1-x₁)c₂` and `γ(1-γ)π₀π₂(1-x₁)c₁`, with
`x₁ = e^{-t₀} < 1`, `c₁, c₂` the differences in the two inequalities and the separations `πᵢ`
positive (`Snaq.cyclePairSep_pos`). Two large components give one of the three relations. -/
theorem threeCycle_detectable (N : PNet X) (Ω : N.Cycle) (hS : Stochastic N) (hk : Ω.size = 3)
    (hbig : 2 ≤ #((range 3).filter fun i => 2 ≤ #(Ω.component i)))
    (ht₀ : 0 < Ω.edgeLen 1) (hγ₀ : 0 < Ω.γ) (hγ₁ : Ω.γ < 1)
    (hc₁ : (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) ≠
      Ω.γ * ((1 - exp (-Ω.edgeLen 0)) + (1 - exp (-Ω.edgeLen 1))))
    (hc₂ : Ω.γ * (1 - exp (-Ω.edgeLen 0)) ≠
      (1 - Ω.γ) * ((1 - exp (-Ω.edgeLen 1)) + (1 - exp (-Ω.edgeLen 2)))) :
    Detectable N Ω := by
  have hN := hS.1
  have hR := hS.2.1
  have hW := hS.weak
  intro N₂ Ω₂ hc hA₂ hs
  have hN₂ := hA₂.1
  have hr : range 3 = {0, 1, 2} := by decide
  rw [hr, filter_insert, filter_insert, filter_singleton] at hbig
  have hcases : (2 ≤ #(Ω.component 1) ∧ 2 ≤ #(Ω.component 2)) ∨
      (2 ≤ #(Ω.component 0) ∧ 2 ≤ #(Ω.component 1)) ∨
      (2 ≤ #(Ω.component 0) ∧ 2 ≤ #(Ω.component 2)) := by
    by_cases h0 : 2 ≤ #(Ω.component 0) <;> by_cases h1 : 2 ≤ #(Ω.component 1) <;>
      by_cases h2 : 2 ≤ #(Ω.component 2) <;> simp_all
  have hx1 := exp_neg_lt_one ht₀
  have hcγ : 0 < Ω.γ * (1 - Ω.γ) := mul_pos hγ₀ (by linarith)
  have hP : ∀ w : ℕ → ℝ, exp (-pathLen w 0 1) = exp (-w 0) ∧ exp (-pathLen w 1 2) = exp (-w 1) ∧
      exp (-pathLen w 2 3) = exp (-w 2) ∧ exp (-pathLen w 1 3) = exp (-w 1) * exp (-w 2) ∧
      exp (-pathLen w 0 2) = exp (-w 0) * exp (-w 1) := fun w =>
    ⟨by rw [show pathLen w 0 1 = w 0 from pathLen_succ w 0],
      by rw [show pathLen w 1 2 = w 1 from pathLen_succ w 1],
      by rw [show pathLen w 2 3 = w 2 from pathLen_succ w 2],
      by rw [exp_pathLen_trans w (b := 2) (by norm_num) (by norm_num),
        show pathLen w 1 2 = w 1 from pathLen_succ w 1, show pathLen w 2 3 = w 2 from pathLen_succ w 2],
      by rw [exp_pathLen_trans w (b := 1) (by norm_num) (by norm_num),
        show pathLen w 0 1 = w 0 from pathLen_succ w 0, show pathLen w 1 2 = w 1 from pathLen_succ w 1]⟩
  obtain ⟨p01, p12, p23, p13, p02⟩ := hP Ω.edgeLen
  obtain ⟨q01, q12, q23, q13, q02⟩ := hP Ω₂.edgeLen
  rcases hcases with ⟨h1, h2⟩ | ⟨h0, h1⟩ | ⟨h0, h2⟩
  · -- pairs at `1` and `2`: `e₁e₂ - e₃ = γ(1-γ)π₁π₂(1-x₁)²`
    obtain ⟨u, hu, u', hu', huu⟩ := one_lt_card.1 h1
    obtain ⟨w, hw, w', hw', hww⟩ := one_lt_card.1 h2
    obtain ⟨h, hh⟩ := component_nonempty Ω hN hR (i := 0) (by omega)
    have E1 := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 1) (j := 0) (k := 2) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hu hu' huu hh hw
    have E2 := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 2) (j := 0) (k := 1) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hw hw' hww hh hu
    have E3 := sameCF_two hs hN hN₂ Ω Ω₂ hc (r := 1) (s := 2) (by norm_num) (by omega)
      (by omega) hu hu' huu hw hw' hww
    rw [hk, pcf_pair_hyb_low 3 _ _ _ le_rfl (by norm_num) (by norm_num),
      pcf_pair_hyb_low 3 _ _ _ le_rfl (by norm_num) (by norm_num), p12, q12] at E1
    rw [hk, pcf_pair_hyb_high 3 _ _ _ le_rfl (by norm_num) (by norm_num),
      pcf_pair_hyb_high 3 _ _ _ le_rfl (by norm_num) (by norm_num), p12, q12] at E2
    rw [hk, pcf_twoPairs 3 _ _ _ le_rfl (by norm_num), pcf_twoPairs 3 _ _ _ le_rfl (by norm_num),
      p12, q12] at E3
    simp only [ite_true, show (2 : ℕ) ≠ 1 by norm_num, ite_false] at E1 E2 E3
    have hρ1 := cyclePairSep_pos Ω hN hW (by omega) hu hu' huu
    have hρ2 := cyclePairSep_pos Ω hN hW (by omega) hw hw' hww
    set g := Ω.γ
    set x := exp (-Ω.edgeLen 1)
    set r1 := cyclePairSep Ω 1 u u'
    set r2 := cyclePairSep Ω 2 w w'
    set g' := Ω₂.γ
    set x' := exp (-Ω₂.edgeLen 1)
    set r1' := cyclePairSep Ω₂ 1 u u'
    set r2' := cyclePairSep Ω₂ 2 w w'
    have key : r1 * r2 * (g * (1 - g) * (1 - x) ^ 2) = 0 := by
      rcases hA₂.2.2.2.1 with h0 | h1'
      · linear_combination (-3 / 2 : ℝ) * (r2 * ((1 - g) + g * x)) * E1 +
          (-3 / 2 : ℝ) * (r1' * (g' + (1 - g') * x')) * E2 + (3 / 2 : ℝ) * E3 +
          (r1' * r2' * (1 - g') * (1 - x') ^ 2) * h0
      · linear_combination (-3 / 2 : ℝ) * (r2 * ((1 - g) + g * x)) * E1 +
          (-3 / 2 : ℝ) * (r1' * (g' + (1 - g') * x')) * E2 + (3 / 2 : ℝ) * E3 -
          (r1' * r2' * g' * (1 - x') ^ 2) * h1'
    have : 0 < r1 * r2 * (g * (1 - g) * (1 - x) ^ 2) :=
      mul_pos (mul_pos hρ1 hρ2) (mul_pos hcγ (by nlinarith))
    linarith
  · -- pairs at `0` and `1`: `e₄e₁ - e₅ = γ(1-γ)π₀π₁(1-x₁)c₂`
    obtain ⟨h, hh, h', hh', hhh⟩ := one_lt_card.1 h0
    obtain ⟨u, hu, u', hu', huu⟩ := one_lt_card.1 h1
    obtain ⟨w, hw⟩ := component_nonempty Ω hN hR (i := 2) (by omega)
    have E4 := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 0) (j := 1) (k := 2) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hh hh' hhh hu hw
    have E1 := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 1) (j := 0) (k := 2) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hu hu' huu hh hw
    have E5 := sameCF_two hs hN hN₂ Ω Ω₂ hc (r := 0) (s := 1) (by norm_num) (by omega)
      (by omega) hh hh' hhh hu hu' huu
    rw [hk, pcf_hybPair 3 _ _ _ le_rfl (by norm_num) (by norm_num),
      pcf_hybPair 3 _ _ _ le_rfl (by norm_num) (by norm_num), p01, p12, p23, q01, q12, q23] at E4
    rw [hk, pcf_pair_hyb_low 3 _ _ _ le_rfl (by norm_num) (by norm_num),
      pcf_pair_hyb_low 3 _ _ _ le_rfl (by norm_num) (by norm_num), p12, q12] at E1
    rw [hk, pcf_hybPair_pair 3 _ _ _ le_rfl (by norm_num),
      pcf_hybPair_pair 3 _ _ _ le_rfl (by norm_num), p01, p13, q01, q13] at E5
    simp only [ite_true, show (1 : ℕ) ≠ 0 by norm_num, ite_false] at E4 E1 E5
    have hρ0 := cyclePairSep_pos Ω hN hW (by omega) hh hh' hhh
    have hρ1 := cyclePairSep_pos Ω hN hW (by omega) hu hu' huu
    set g := Ω.γ
    set x0 := exp (-Ω.edgeLen 0)
    set x1 := exp (-Ω.edgeLen 1)
    set x2 := exp (-Ω.edgeLen 2)
    set r0 := cyclePairSep Ω 0 h h'
    set r1 := cyclePairSep Ω 1 u u'
    set g' := Ω₂.γ
    set y0 := exp (-Ω₂.edgeLen 0)
    set y1 := exp (-Ω₂.edgeLen 1)
    set y2 := exp (-Ω₂.edgeLen 2)
    set r0' := cyclePairSep Ω₂ 0 h h'
    set r1' := cyclePairSep Ω₂ 1 u u'
    have key : g * (1 - g) * r0 * r1 * (1 - x1) *
        (g * (1 - x0) - (1 - g) * ((1 - x1) + (1 - x2))) = 0 := by
      rcases hA₂.2.2.2.1 with h0 | h1'
      · linear_combination (-3 / 2 : ℝ) * (r1 * (g + (1 - g) * x1)) * E4 +
          (-3 / 2 : ℝ) * (r0' * (g' ^ 2 * y0 + (1 - g') ^ 2 * y2 + g' * (1 - g') * (3 - y1))) * E1 +
          (3 / 2 : ℝ) * E5 +
          ((1 - g') * r0' * r1' * (1 - y1) * (g' * (1 - y0) - (1 - g') * ((1 - y1) + (1 - y2)))) *
            h0
      · linear_combination (-3 / 2 : ℝ) * (r1 * (g + (1 - g) * x1)) * E4 +
          (-3 / 2 : ℝ) * (r0' * (g' ^ 2 * y0 + (1 - g') ^ 2 * y2 + g' * (1 - g') * (3 - y1))) * E1 +
          (3 / 2 : ℝ) * E5 -
          (g' * r0' * r1' * (1 - y1) * (g' * (1 - y0) - (1 - g') * ((1 - y1) + (1 - y2)))) * h1'
    have hne : g * (1 - x0) - (1 - g) * ((1 - x1) + (1 - x2)) ≠ 0 := sub_ne_zero.2 hc₂
    have : g * (1 - g) * r0 * r1 * (1 - x1) ≠ 0 := by
      have : 0 < g * (1 - g) * r0 * r1 * (1 - x1) :=
        mul_pos (mul_pos (mul_pos hcγ hρ0) hρ1) (by linarith)
      exact this.ne'
    exact absurd key (mul_ne_zero this hne)
  · -- pairs at `0` and `2`: `e₄e₂ - e₆ = γ(1-γ)π₀π₂(1-x₁)c₁`
    obtain ⟨h, hh, h', hh', hhh⟩ := one_lt_card.1 h0
    obtain ⟨w, hw, w', hw', hww⟩ := one_lt_card.1 h2
    obtain ⟨u, hu⟩ := component_nonempty Ω hN hR (i := 1) (by omega)
    have E4 := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 0) (j := 1) (k := 2) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hh hh' hhh hu hw
    have E2 := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 2) (j := 0) (k := 1) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hw hw' hww hh hu
    have E6 := sameCF_two hs hN hN₂ Ω Ω₂ hc (r := 0) (s := 2) (by norm_num) (by omega)
      (by omega) hh hh' hhh hw hw' hww
    rw [hk, pcf_hybPair 3 _ _ _ le_rfl (by norm_num) (by norm_num),
      pcf_hybPair 3 _ _ _ le_rfl (by norm_num) (by norm_num), p01, p12, p23, q01, q12, q23] at E4
    rw [hk, pcf_pair_hyb_high 3 _ _ _ le_rfl (by norm_num) (by norm_num),
      pcf_pair_hyb_high 3 _ _ _ le_rfl (by norm_num) (by norm_num), p12, q12] at E2
    rw [hk, pcf_hybPair_pair 3 _ _ _ (by norm_num) (by norm_num),
      pcf_hybPair_pair 3 _ _ _ (by norm_num) (by norm_num), p02, p23, q02, q23] at E6
    simp only [ite_true, show (2 : ℕ) ≠ 0 by norm_num, ite_false] at E4 E2 E6
    have hρ0 := cyclePairSep_pos Ω hN hW (by omega) hh hh' hhh
    have hρ2 := cyclePairSep_pos Ω hN hW (by omega) hw hw' hww
    set g := Ω.γ
    set x0 := exp (-Ω.edgeLen 0)
    set x1 := exp (-Ω.edgeLen 1)
    set x2 := exp (-Ω.edgeLen 2)
    set r0 := cyclePairSep Ω 0 h h'
    set r2 := cyclePairSep Ω 2 w w'
    set g' := Ω₂.γ
    set y0 := exp (-Ω₂.edgeLen 0)
    set y1 := exp (-Ω₂.edgeLen 1)
    set y2 := exp (-Ω₂.edgeLen 2)
    set r0' := cyclePairSep Ω₂ 0 h h'
    set r2' := cyclePairSep Ω₂ 2 w w'
    have key : g * (1 - g) * r0 * r2 * (1 - x1) *
        ((1 - g) * (1 - x2) - g * ((1 - x0) + (1 - x1))) = 0 := by
      rcases hA₂.2.2.2.1 with h0 | h1'
      · linear_combination (-3 / 2 : ℝ) * (r2 * ((1 - g) + g * x1)) * E4 +
          (-3 / 2 : ℝ) * (r0' * (g' ^ 2 * y0 + (1 - g') ^ 2 * y2 + g' * (1 - g') * (3 - y1))) * E2 +
          (3 / 2 : ℝ) * E6 +
          ((1 - g') * r0' * r2' * (1 - y1) * ((1 - g') * (1 - y2) - g' * ((1 - y0) + (1 - y1)))) *
            h0
      · linear_combination (-3 / 2 : ℝ) * (r2 * ((1 - g) + g * x1)) * E4 +
          (-3 / 2 : ℝ) * (r0' * (g' ^ 2 * y0 + (1 - g') ^ 2 * y2 + g' * (1 - g') * (3 - y1))) * E2 +
          (3 / 2 : ℝ) * E6 -
          (g' * r0' * r2' * (1 - y1) * ((1 - g') * (1 - y2) - g' * ((1 - y0) + (1 - y1)))) * h1'
    have hne : (1 - g) * (1 - x2) - g * ((1 - x0) + (1 - x1)) ≠ 0 := sub_ne_zero.2 hc₁
    have : g * (1 - g) * r0 * r2 * (1 - x1) ≠ 0 := by
      have : 0 < g * (1 - g) * r0 * r2 * (1 - x1) :=
        mul_pos (mul_pos (mul_pos hcγ hρ0) hρ2) (by linarith)
      exact this.ne'
    exact absurd key (mul_ne_zero this hne)

/-- **E13: the sufficient conditions for `k = 3` as printed do not suffice** (`snaq:idnK`), nor does
A1 (S1 Text, §2.2, "we found the same sufficient conditions as with `n = 5` for generic
identifiability of the topology: `t ∈ (0, ∞)` for all tree branch lengths and `γ ∈ (0, 1)`"; for
`n = 5` see E11): there is a network with a 3-cycle, under A1, that satisfies the printed
conditions and whose hybridization is not detectable (its hybrid node is above one taxon, next to a
component of one taxon). The network is `Snaq.sampleNet₁`. -/
theorem threeCycle_detectable_printed_false :
    ∃ (N : PNet (Fin 5)) (Ω : N.Cycle), A1 N ∧ Ω.size = 3 ∧ 0 < Ω.edgeLen 1 ∧ 0 < Ω.γ ∧
      Ω.γ < 1 ∧
      (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) ≠
        Ω.γ * ((1 - exp (-Ω.edgeLen 0)) + (1 - exp (-Ω.edgeLen 1))) ∧
      Ω.γ * (1 - exp (-Ω.edgeLen 0)) ≠
        (1 - Ω.γ) * ((1 - exp (-Ω.edgeLen 1)) + (1 - exp (-Ω.edgeLen 2))) ∧
      Undetectable N Ω :=
  sampleNet₁_printed

/-- **The conditions for `k = 3` fail only on a null set** (`snaq:idnK`; "we use the terms detectable
or identifiable in their generic sense ... all these conditions are met except on a subset of
measure zero"): in the coordinates `(γ, t₂, t₀, t₁) = (Ω.γ, Ω.edgeLen 0, Ω.edgeLen 1,
Ω.edgeLen 2)`, the set where one of the two inequalities fails has Lebesgue measure `0`. It is the
zero set of the product of the two differences, an analytic function that is nonzero at
`(0, 0, 0, 1)` (`AnalyticOnNhd.volume_setOf_eq_zero`). -/
theorem threeCycle_conditions_null :
    MeasureTheory.volume {v : Fin 4 → ℝ |
      (1 - v 0) * (1 - exp (-v 3)) = v 0 * ((1 - exp (-v 1)) + (1 - exp (-v 2))) ∨
      v 0 * (1 - exp (-v 1)) = (1 - v 0) * ((1 - exp (-v 2)) + (1 - exp (-v 3)))} = 0 := by
  have hset : {v : Fin 4 → ℝ |
      (1 - v 0) * (1 - exp (-v 3)) = v 0 * ((1 - exp (-v 1)) + (1 - exp (-v 2))) ∨
      v 0 * (1 - exp (-v 1)) = (1 - v 0) * ((1 - exp (-v 2)) + (1 - exp (-v 3)))} =
      {v | ((1 - v 0) * (1 - exp (-v 3)) - v 0 * ((1 - exp (-v 1)) + (1 - exp (-v 2)))) *
        (v 0 * (1 - exp (-v 1)) - (1 - v 0) * ((1 - exp (-v 2)) + (1 - exp (-v 3)))) = 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, mul_eq_zero, sub_eq_zero]
  rw [hset]
  refine AnalyticOnNhd.volume_setOf_eq_zero (fun v _ => ?_) ⟨![0, 0, 0, 1], ?_⟩
  · have hc : ∀ i : Fin 4, AnalyticAt ℝ (fun v : Fin 4 → ℝ => v i) v := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt v
    have he : ∀ i : Fin 4, AnalyticAt ℝ (fun v : Fin 4 → ℝ => 1 - exp (-v i)) v := fun i =>
      analyticAt_const.sub (analyticAt_rexp.comp (hc i).neg)
    have h1 : AnalyticAt ℝ (fun v : Fin 4 → ℝ => 1 - v 0) v := analyticAt_const.sub (hc 0)
    exact ((h1.mul (he 3)).sub ((hc 0).mul ((he 1).add (he 2)))).mul
      (((hc 0).mul (he 1)).sub (h1.mul ((he 2).add (he 3))))
  · have h1 : exp (-1 : ℝ) < 1 := exp_lt_one_iff.2 (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, neg_zero, exp_zero, sub_self,
      sub_zero, zero_mul, one_mul, add_zero, zero_sub, zero_add]
    have : (1 - exp (-1 : ℝ)) ≠ 0 := by linarith
    simp only [ne_eq, mul_eq_zero, not_or]
    exact ⟨by simpa using this, fun h => this (by linarith)⟩

/-- **E4: adding a taxon can make a hybridization detectable without enlarging its cycle**
(`snaq:detectN`; the main text's "Increasing taxon sampling helps detect a hybridization only if the
added taxa increase the size of the reticulation cycle" fails for `k = 3`, by its own statement that
a 3-cycle with two subtrees of more than one taxon is detectable). A network on four of the taxa
`0, …, 4` with a 3-cycle that is not detectable (Network 2 of S1 Text), and the network with the
taxon `4` added to a component of its cycle: the same cycle, of three nodes, with the same
parameters and the same CFs on the taxa of the first network, detectable. The networks are
`Snaq.sampleNet₁` and `Snaq.sampleNet₂`; the second is detectable by
`Snaq.threeCycle_detectable`. -/
theorem taxonSampling_detects :
    ∃ (N₁ : PNet (Fin 5)) (Ω₁ : N₁.Cycle) (N₂ : PNet (Fin 5)) (Ω₂ : N₂.Cycle) (j : ℕ),
      A1 N₁ ∧ A1 N₂ ∧ Ω₁.size = 3 ∧ Ω₂.size = 3 ∧ (4 : Fin 5) ∉ N₁.taxa ∧
      N₂.taxa = insert 4 N₁.taxa ∧
      (∀ i, Ω₂.component i = if i = j then insert 4 (Ω₁.component i) else Ω₁.component i) ∧
      Ω₂.γ = Ω₁.γ ∧ (∀ m, Ω₂.edgeLen m = Ω₁.edgeLen m) ∧
      (∀ a ∈ N₁.taxa, ∀ b ∈ N₁.taxa, ∀ c ∈ N₁.taxa, ∀ e ∈ N₁.taxa, [a, b, c, e].Nodup →
        N₂.quartetCF a b c e = N₁.quartetCF a b c e) ∧
      Undetectable N₁ Ω₁ ∧ Detectable N₂ Ω₂ := by
  obtain ⟨hA₁, hA₂, hs₁, hs₂, h4, htax, hcomp, hγ, hedge, hcf, hund, ht₀, hγ₂, hbig, hc₁, hc₂⟩ :=
    sample_spec
  exact ⟨sampleNet₁, sampleCycle₁, sampleNet₂, sampleCycle₂, 1, hA₁, hA₂, hs₁, hs₂, h4, htax, hcomp,
    hγ, hedge, hcf, hund, threeCycle_detectable sampleNet₂ sampleCycle₂ (stochastic_of_A1 hA₂) hs₂
      hbig ht₀ (by rw [hγ₂]; norm_num) (by rw [hγ₂]; norm_num) hc₁ hc₂⟩

/-! ### `k ≥ 4` -/

/-- **The sufficient conditions for `k = 4`** (`snaq:idnK`; S1 Text, §2.2): `t₁₂, t₁₃ < ∞`,
`t₀, t₁ > 0`, `γ ∈ (0, 1)` and `γ(1 - e^{-t₃}) ≠ (1-γ)((1 - e^{-t₁}) + (1 - e^{-t₂}))`, with
`t₀ = Ω.edgeLen 1`, `t₁ = Ω.edgeLen 2`, `t₂ = Ω.edgeLen 3` (hybrid edge of `1 - γ`) and
`t₃ = Ω.edgeLen 0` (hybrid edge of `γ`); for any parameters of the model satisfying them. The
inequality is not needed (`Snaq.cycle_detectable`, and the redundant hypotheses of the report): the
argument is that of `Snaq.cycle_detectable`, which uses `γ ∈ (0, 1)` and `t₀, t₁ > 0` only. -/
theorem fourCycle_detectable (N : PNet X) (Ω : N.Cycle) (hS : Stochastic N) (hk : Ω.size = 4)
    (ht₀ : 0 < Ω.edgeLen 1) (ht₁ : 0 < Ω.edgeLen 2) (hγ₀ : 0 < Ω.γ) (hγ₁ : Ω.γ < 1)
    (hc : Ω.γ * (1 - exp (-Ω.edgeLen 0)) ≠
      (1 - Ω.γ) * ((1 - exp (-Ω.edgeLen 2)) + (1 - exp (-Ω.edgeLen 3)))) :
    Detectable N Ω :=
  detectable_of_singles N Ω hS.1 hS.2.1 hk.ge hγ₀ hγ₁ ht₀ ht₁

/-- **The sufficient conditions for `k = 5`** (`snaq:idnK`; S1 Text, §2.2): `t₁₃, t₁₄ < ∞`,
`t₀, t₁, t₂ > 0`, `γ ∈ (0, 1)` and `γ(1 - e^{-t₄}) ≠ (1-γ)((1 - e^{-t₂}) + (1 - e^{-t₃}))`, with
`tᵢ = Ω.edgeLen (i + 1)` for `i ≤ 2`, `t₃ = Ω.edgeLen 4` (hybrid edge of `1 - γ`) and
`t₄ = Ω.edgeLen 0` (hybrid edge of `γ`); for any parameters of the model satisfying them. The
inequality is not needed: the argument is that of `Snaq.cycle_detectable`, which uses
`γ ∈ (0, 1)` and `t₀, t₁ > 0` only. -/
theorem fiveCycle_detectable (N : PNet X) (Ω : N.Cycle) (hS : Stochastic N) (hk : Ω.size = 5)
    (ht₀ : 0 < Ω.edgeLen 1) (ht₁ : 0 < Ω.edgeLen 2) (ht₂ : 0 < Ω.edgeLen 3) (hγ₀ : 0 < Ω.γ)
    (hγ₁ : Ω.γ < 1)
    (hc : Ω.γ * (1 - exp (-Ω.edgeLen 0)) ≠
      (1 - Ω.γ) * ((1 - exp (-Ω.edgeLen 3)) + (1 - exp (-Ω.edgeLen 4)))) :
    Detectable N Ω :=
  detectable_of_singles N Ω hS.1 hS.2.1 (by omega) hγ₀ hγ₁ ht₀ ht₁

/-- **Hybridizations with `k ≥ 4` are detectable** (`snaq:detectN`; main text, "In general,
hybridizations with `k ≥ 4` can be detected if `n ≥ 5`"): under A1 alone, for every parameter.
The argument (`Snaq.detectable_of_singles`): taxa `h, a, b, c` at the positions `0, 1, 2, 3` give
`CF(ha|bc) - CF(hb|ac) = γ(1 - e^{-w₁})` and `CF(hc|ab) - CF(hb|ac) = (1-γ)(1 - e^{-w₂})`, both
nonzero under A1, while `γ' = 0` makes the first vanish and `γ' = 1` the second.

Departure from the paper: S1 Text, §2.2, rests the claim on sufficient conditions found with
Macaulay2 for `k = 3, 4, 5`, which cover no `k ≥ 6` and, for `k = 4, 5`, assume inequalities that A1
does not give; this argument holds for every `k ≥ 4` at every parameter of A1. -/
theorem cycle_detectable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : 4 ≤ Ω.size) :
    Detectable N Ω :=
  detectable_of_singles N Ω hA.1 hA.2.1 hk (gamma_mem_of_A1 Ω hA).1 (gamma_mem_of_A1 Ω hA).2
    (edgeLen_pos_of_A1 Ω hA.2.2.1 le_rfl (by omega))
    (edgeLen_pos_of_A1 Ω hA.2.2.1 (by norm_num) (by omega))

/-! ### Branches of length `0` -/

/-- **A branch of length `0`** (`snaq:detectN`; main text, "we found that `N` and `N'` were not
distinguishable when `t_b = 0` ... for some tree branches `b`, implying either a hard polytomy"): a
4-cycle on four taxa with `γ ∈ (0, 1)`, one tree edge of the cycle of length `0` and the other
positive is not detectable. The network is `Snaq.zeroNet`, the witness `Snaq.zeroNet₂`
(inheritance probability `0`, the other tree edge of length `-log (γ + (1-γ) x₂)`). -/
theorem detect_zero_branch :
    ∃ (N : PNet (Fin 4)) (Ω : N.Cycle), Stochastic N ∧ Ω.size = 4 ∧ 0 < Ω.γ ∧ Ω.γ < 1 ∧
      Ω.edgeLen 1 = 0 ∧ 0 < Ω.edgeLen 2 ∧ Undetectable N Ω :=
  zeroNet_spec

/-- A 3-cycle on five taxa with the pendant edge `t` of a cherry next to the hybrid edge of `γ`: the
hybrid node is the parent of `0`; the cherry `{1, 2}` hangs from the node of the hybrid edge of `γ`
by an edge of length `t`, the cherry `{3, 4}` from the other node of the cycle; the root is in the
middle of the tree edge of the cycle; `γ = 1/2`, and the other edges have length `1`. -/
def infiniteBranchNet (t : ℝ) : PNet (Fin 5) :=
  .cycle (1 / 2) (.node 1 t (.tree 1 (.leaf 1) 1 (.leaf 2)) (.hyb 1))
    (.node 1 1 (.tree 1 (.leaf 3) 1 (.leaf 4)) (.hyb 1)) 1 (.leaf 0)

/-- **A branch of infinite length** (`snaq:detectN`; main text, "... or `t_b = ∞` for some tree
branches `b`, implying ... a branch with no ILS and a reduction of the problem to a 4-taxon
network"). Lengths are real numbers; `t_b = ∞` is the limit `t → ∞`. The 3-cycle
`infiniteBranchNet t` has two subtrees of two taxa, so its hybridization is detectable for every
`t > 0`; as `t → ∞` the lineages of the cherry above `t` always coalesce, the cherry acts as one
taxon, and the network's quartet CFs on four distinct taxa approach those of networks with the
parameters of `N'`. The witness `Snaq.ibNet₂ t` has the inheritance probability `0` and the
pendant edge of the cherry `{3, 4}` of length `1 - log ((1 + e^{-2})/2)`: its CFs differ from those
of `infiniteBranchNet t` by `e^{-t}` times a constant (`Snaq.ib_tendsto`). -/
theorem detect_infinite_branch :
    (∀ t > 0, ∃ Ω : (infiniteBranchNet t).Cycle, A1 (infiniteBranchNet t) ∧ Ω.size = 3 ∧
      Detectable (infiniteBranchNet t) Ω) ∧
    ∃ N₂ : ℝ → PNet (Fin 5), (∀ t > 0, ∃ Ω₂ : (N₂ t).Cycle,
        Net.SameShape (infiniteBranchNet t) (N₂ t) ∧ A1Without (N₂ t) Ω₂) ∧
      ∀ a b c e : Fin 5, [a, b, c, e].Nodup → Filter.Tendsto
        (fun t => (infiniteBranchNet t).quartetCF a b c e - (N₂ t).quartetCF a b c e)
        Filter.atTop (nhds 0) := by
  refine ⟨fun t ht => ?_, ibNet₂, fun t ht => ⟨ibCycle₂ t, ibNet_sameShape t, ibNet₂_A1Without ht⟩,
    fun a b c e hnd => ib_tendsto hnd⟩
  obtain ⟨hA, hs, hbig, ht₀, hγ, hc₁, hc₂⟩ := ibCycle_spec ht
  exact ⟨ibCycle t, hA, hs, threeCycle_detectable (ibNet t) (ibCycle t) (stochastic_of_A1 hA) hs
    hbig ht₀ (by rw [hγ]; norm_num) (by rw [hγ]; norm_num) hc₁ hc₂⟩

end Snaq
