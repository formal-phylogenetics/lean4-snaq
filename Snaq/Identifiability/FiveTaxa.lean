module

public import Snaq.FiveTaxa.BadDiamond5
public import Snaq.FiveTaxa.FiveTaxonTree
public import Snaq.FiveTaxa.GoodDiamond5
public import Snaq.FiveTaxa.ThreeCycle5

/-! # Five taxa (S1 Text, §2.1 and §3.1; main text, "Detecting the presence of a hybridization")

* `badDiamond5_ne_fiveTaxonTree` (`snaq:id5`): the 5-taxon network of S1 Text, §2.1 (a bad
  diamond I) is identifiable from the 5-taxon tree, whatever the tree's lengths, provided `γ > 0` and
  `t₀ > 0` (S1 Text also assumes `t₁ > 0`, `t₁₁ < ∞` and `γ < 1`, which the proof does not use).
* `fiveTaxonTree_invariants`, `badDiamond5_invariants` (`snaq:inv`): the invariants that S1 Text
  lists for the tree (`c₁ = c₄`, `c₂ = c₃ = c₅ = c₆`, `c₇ = c₁₀`, `c₈ = c₉ = c₁₁ = c₁₂`,
  `c₁₄ = c₁₅`, the sums equal to `1`, `(3c₂)(3c₈) = 3c₁₄`) and for the network (`c₁ = c₄`,
  `c₂ = c₅`, `c₃ = c₆`).
* `badDiamond5_reparam`, `badDiamond5_reparam_identifiable`, `badDiamond5_not_identifiable`
  (`snaq:par5`): the quartet CFs of the network are functions of `x = γ(1-e^{-t₀})`,
  `y = (1-γ)(1-e^{-t₁})` and `t₁₁`, which they determine, while `(γ, t₀, t₁, t₁₁)` is not
  determined.
* `goodDiamond5_ne_badDiamond5` (`snaq:direction`): with `D₂` sampled, the good diamond and the bad
  diamond I of Fig. 4 have different quartet CFs, for all parameters with `γ ∈ (0, 1)` and `t₂ > 0`
  for the good diamond: the direction of the hybridization is identifiable from five taxa.
* `threeCycle5_eq_fiveTaxonTree`, `threeCycle5_not_identifiable` (finding on `snaq:id5all`): S1 Text
  concludes its §2.1 with "A similar study was done to every possible 5-taxon network with one
  hybridization to conclude that if `t_i > 0` for all tree edge `i` and if `γ ∈ (0,1)`, then the
  network is generically identifiable from the tree (as long as the number of nodes in the
  hybridization cycle is `k ≥ 3`)". The 5-taxon network `threeCycle5` has `k = 3`, and for all its
  parameters satisfying these conditions it has the quartet CFs of the tree with lengths
  `u₁ = t₁ - log(1 - γ + γe^{-t₀}) > 0` and `u₂ = t₂`: it is not identifiable from the tree. Two of
  the three subtrees of its cycle have one taxon, the case that the main text ("Detecting the
  presence of a hybridization") calls not detectable.

S1 Text labels the CFs `c₁, …, c₁₅` in the order `ABCD: AB|CD, AD|BC, AC|BD`;
`ABCE: AB|CE, AE|BC, AC|BE`; `ACDE: AC|DE, AD|CE, AE|CD`; `BCDE: BC|DE, BD|CE, BE|CD`;
`ABDE: AB|DE, AD|BE, AE|BD` (its Table S2, with the 4-taxon sets corrected). -/

@[expose] public section

namespace Snaq

open Real

/-- **The 5-taxon network is identifiable from the tree** (`snaq:id5`; S1 Text, §2.1). For `γ > 0`
and `t₀ > 0`, the 5-taxon network and the 5-taxon tree, with any lengths and any placements of the
roots, do not have the same quartet CFs: on `ABCD`, the tree has `CF_{AC|BD} = CF_{AD|BC}`, and
the network has `CF_{AD|BC} - CF_{AC|BD} = γ(1 - e^{-t₀})`. -/
theorem badDiamond5_ne_fiveTaxonTree (r : RootBad5) (r' : RootTree5) (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ s' u₁ u₂ : ℝ)
    (p p' : Fin 5 → ℝ) (hγ : 0 < γ) (ht₀ : 0 < t₀) :
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).cf15 ≠ (fiveTaxonTree r' s' u₁ u₂ p').cf15 := by
  intro h
  have h2 := congrFun h 2
  have h3 := congrFun h 1
  rw [Net.cf15_2, Net.cf15_2] at h2
  rw [Net.cf15_1, Net.cf15_1] at h3
  obtain ⟨-, n2, n3, -⟩ := badDiamond5_quartetCF r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
  obtain ⟨-, k2, k3, -⟩ := fiveTaxonTree_quartetCF r' s' u₁ u₂ p'
  rw [n2, k2] at h2
  rw [n3, k3] at h3
  have : exp (-t₀) < 1 := exp_lt_one_iff.2 (by linarith)
  nlinarith

/-- **The invariants of the 5-taxon tree** (`snaq:inv`; S1 Text, §3.1), for every placement of
the root. -/
theorem fiveTaxonTree_invariants (r : RootTree5) (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    let c := (fiveTaxonTree r s u₁ u₂ p).quartetCF
    c 0 1 2 3 = c 0 1 2 4 ∧
    c 0 3 1 2 = c 0 2 1 3 ∧ c 0 2 1 3 = c 0 4 1 2 ∧ c 0 4 1 2 = c 0 2 1 4 ∧
    c 0 2 3 4 = c 1 2 3 4 ∧
    c 0 3 2 4 = c 0 4 2 3 ∧ c 0 4 2 3 = c 1 3 2 4 ∧ c 1 3 2 4 = c 1 4 2 3 ∧
    c 0 3 1 4 = c 0 4 1 3 ∧
    c 0 1 2 3 + c 0 3 1 2 + c 0 2 1 3 = 1 ∧ c 0 1 2 4 + c 0 4 1 2 + c 0 2 1 4 = 1 ∧
    c 0 2 3 4 + c 0 3 2 4 + c 0 4 2 3 = 1 ∧ c 1 2 3 4 + c 1 3 2 4 + c 1 4 2 3 = 1 ∧
    c 0 1 3 4 + c 0 3 1 4 + c 0 4 1 3 = 1 ∧
    (3 * c 0 3 1 2) * (3 * c 0 3 2 4) = 3 * c 0 3 1 4 := by
  intro c
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    fiveTaxonTree_quartetCF r s u₁ u₂ p
  have e : exp (-u₁ - u₂) = exp (-u₁) * exp (-u₂) := by rw [sub_eq_add_neg, exp_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, e] <;> ring

/-- **The invariants `c₁ = c₄`, `c₂ = c₅`, `c₃ = c₆` of the 5-taxon network** (`snaq:inv`;
S1 Text, §3.1): its quartet CFs on `ABCD` and `ABCE` are the same. -/
theorem badDiamond5_invariants (r : RootBad5) (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    let c := (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF
    c 0 1 2 3 = c 0 1 2 4 ∧ c 0 3 1 2 = c 0 4 1 2 ∧ c 0 2 1 3 = c 0 2 1 4 := by
  intro c
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := badDiamond5_quartetCF r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
  refine ⟨?_, ?_, ?_⟩ <;> simp only [c, h1, h2, h3, h4, h5, h6]

/-- **The reparametrization of the bad diamond I** (`snaq:par5`; S1 Text, §3.1): with
`x = γ(1 - e^{-t₀})` and `y = (1 - γ)(1 - e^{-t₁})`, the quartet CFs of the 5-taxon network are
`3CF_{AB|CD} = 1 + 2y - x`, `3CF_{AC|BD} = 1 - x - y`, `3CF_{AD|BC} = 1 + 2x - y` (the same on
`ABCE`), `CF_{AB|DE} = 1 - ⅔e^{-t₁₁}(1 - y)`, `CF_{AD|BE} = CF_{AE|BD} = ⅓e^{-t₁₁}(1 - y)`,
`CF_{AC|DE} = 1 - ⅔e^{-t₁₁}`, `CF_{AD|CE} = CF_{AE|CD} = ⅓e^{-t₁₁}`,
`CF_{BC|DE} = 1 - ⅔e^{-t₁₁}(1 - x)` and `CF_{BD|CE} = CF_{BE|CD} = ⅓e^{-t₁₁}(1 - x)`. -/
theorem badDiamond5_reparam (r : RootBad5) (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    let c := (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF
    let x := γ * (1 - exp (-t₀))
    let y := (1 - γ) * (1 - exp (-t₁))
    3 * c 0 1 2 3 = 1 + 2 * y - x ∧ 3 * c 0 2 1 3 = 1 - x - y ∧ 3 * c 0 3 1 2 = 1 + 2 * x - y ∧
    3 * c 0 1 2 4 = 1 + 2 * y - x ∧ 3 * c 0 2 1 4 = 1 - x - y ∧ 3 * c 0 4 1 2 = 1 + 2 * x - y ∧
    c 0 1 3 4 = 1 - 2 / 3 * exp (-t₁₁) * (1 - y) ∧ c 0 3 1 4 = 1 / 3 * exp (-t₁₁) * (1 - y) ∧
    c 0 4 1 3 = 1 / 3 * exp (-t₁₁) * (1 - y) ∧
    c 0 2 3 4 = 1 - 2 / 3 * exp (-t₁₁) ∧ c 0 3 2 4 = 1 / 3 * exp (-t₁₁) ∧
    c 0 4 2 3 = 1 / 3 * exp (-t₁₁) ∧
    c 1 2 3 4 = 1 - 2 / 3 * exp (-t₁₁) * (1 - x) ∧ c 1 3 2 4 = 1 / 3 * exp (-t₁₁) * (1 - x) ∧
    c 1 4 2 3 = 1 / 3 * exp (-t₁₁) * (1 - x) := by
  intro c x y
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    badDiamond5_quartetCF r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
  have e1 : exp (-t₁ - t₁₁) = exp (-t₁) * exp (-t₁₁) := by rw [sub_eq_add_neg, exp_add]
  have e0 : exp (-t₀ - t₁₁) = exp (-t₀) * exp (-t₁₁) := by rw [sub_eq_add_neg, exp_add]
  simp only [c, x, y, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, e1, e0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring

/-- **`x`, `y` and `t₁₁` are identifiable** (`snaq:par5`): the quartet CFs of the 5-taxon network
determine `x = γ(1 - e^{-t₀})`, `y = (1 - γ)(1 - e^{-t₁})` and `e^{-t₁₁}`.

Departure from the paper: S1 Text, §3.1, counts algebraically independent equations with Macaulay2,
which gives finitely many solutions, not identifiability; the CF differences here determine the
three quantities. -/
theorem badDiamond5_reparam_identifiable (r : RootBad5) (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ)
    (p : Fin 5 → ℝ) :
    let c := (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF
    γ * (1 - exp (-t₀)) = c 0 3 1 2 - c 0 2 1 3 ∧
      (1 - γ) * (1 - exp (-t₁)) = c 0 1 2 3 - c 0 2 1 3 ∧ exp (-t₁₁) = 3 * c 0 3 2 4 := by
  intro c
  obtain ⟨h1, h2, h3, -, -, -, -, -, -, -, h11, -⟩ := badDiamond5_reparam r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **`(γ, t₀, t₁, t₁₁)` is not identifiable** (`snaq:par5`; S1 Text, §3.1): for every parameter
satisfying A1 there is another one satisfying A1, with a different `γ`, that gives the 5-taxon
network the same quartet CFs.

S1 Text concludes it from Macaulay2's count of independent invariants, without the computation;
the proof here moves `γ` keeping `x`, `y` and `t₁₁`, the reparametrization that S1 Text states next
(`Snaq.badDiamond5_reparam`). -/
theorem badDiamond5_not_identifiable (γ t₀ t₁ t₁₁ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (ht₀ : 0 < t₀)
    (ht₁ : 0 < t₁) :
    ∃ γ' t₀' t₁', γ' ≠ γ ∧ 0 < γ' ∧ γ' < 1 ∧ 0 < t₀' ∧ 0 < t₁' ∧
      ∀ (r r' : RootBad5) (s s' ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ) (p p' : Fin 5 → ℝ),
        (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).cf15 =
          (badDiamond5 r' s' γ' t₀' t₁' t₁₁ ℓ₁' ℓ₂' p').cf15 := by
  set z₀ := 1 - exp (-t₀) with hz₀
  set z₁ := 1 - exp (-t₁) with hz₁
  have hz₀0 : 0 < z₀ := by have := exp_lt_one_iff.2 (by linarith : -t₀ < 0); linarith
  have hz₀1 : z₀ < 1 := by have := exp_pos (-t₀); linarith
  have hz₁0 : 0 < z₁ := by have := exp_lt_one_iff.2 (by linarith : -t₁ < 0); linarith
  have hz₁1 : z₁ < 1 := by have := exp_pos (-t₁); linarith
  set x := γ * z₀
  set y := (1 - γ) * z₁
  have hx : x < γ := by nlinarith
  have hx0 : 0 < x := mul_pos hγ₀ hz₀0
  have hy0 : 0 < y := mul_pos (by linarith) hz₁0
  have hy : y < 1 - γ := by nlinarith
  set γ' := (x + γ) / 2 with hγ'
  have hγ'lo : x < γ' := by linarith
  have hγ'hi : γ' < γ := by linarith
  have hγ'0 : 0 < γ' := by linarith
  have hγ'1 : γ' < 1 := by linarith
  set w₀ := 1 - x / γ'
  set w₁ := 1 - y / (1 - γ')
  have hw₀0 : 0 < w₀ := by
    have : x / γ' < 1 := (div_lt_one hγ'0).2 hγ'lo
    linarith
  have hw₀1 : w₀ < 1 := by have := div_pos hx0 hγ'0; linarith
  have hw₁0 : 0 < w₁ := by
    have : y / (1 - γ') < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have hw₁1 : w₁ < 1 := by have := div_pos hy0 (by linarith : (0:ℝ) < 1 - γ'); linarith
  refine ⟨γ', -log w₀, -log w₁, hγ'hi.ne, hγ'0, hγ'1, by linarith [log_neg hw₀0 hw₀1],
    by linarith [log_neg hw₁0 hw₁1], fun r r' s s' ℓ₁ ℓ₂ ℓ₁' ℓ₂' p p' => ?_⟩
  have hX : γ' * (1 - exp (-(-log w₀))) = x := by
    rw [neg_neg, exp_log hw₀0]; simp only [w₀]; field_simp; ring
  have hY : (1 - γ') * (1 - exp (-(-log w₁))) = y := by
    have : (1 : ℝ) - γ' ≠ 0 := by linarith
    rw [neg_neg, exp_log hw₁0]; simp only [w₁]; field_simp; ring
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ :=
    badDiamond5_reparam r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ :=
    badDiamond5_reparam r' s' γ' (-log w₀) (-log w₁) t₁₁ ℓ₁' ℓ₂' p'
  simp only [hX, hY] at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Net.cf15_0, Net.cf15_1, Net.cf15_2, Net.cf15_3, Net.cf15_4, Net.cf15_5, Net.cf15_6, Net.cf15_7, Net.cf15_8, Net.cf15_9, Net.cf15_10, Net.cf15_11, Net.cf15_12, Net.cf15_13, Net.cf15_14] <;>
    linarith

/-- **The direction of the hybridization is identifiable from five taxa** (`snaq:direction`; main
text). With `D₂` sampled, the good diamond and the bad diamond I of Fig. 4 do not have the same
quartet CFs, for any parameters of the bad diamond and all parameters of the good diamond with
`γ ∈ (0, 1)` and `t₂ > 0`. The quartet CFs of `ABCD`, `ACDE` and `BCDE` would force
`γ(1 - γ)(1 - e^{-t₂})² = 0`. -/
theorem goodDiamond5_ne_badDiamond5 (r : RootGood5) (r' : RootBad5) (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ)
    (s' γ' t₀' t₁' t₁₁' ℓ₁' ℓ₂' : ℝ) (p p' : Fin 5 → ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ht₂ : 0 < t₂) :
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).cf15 ≠
      (badDiamond5 r' s' γ' t₀' t₁' t₁₁' ℓ₁' ℓ₂' p').cf15 := by
  intro h
  set G := goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
  set B := badDiamond5 r' s' γ' t₀' t₁' t₁₁' ℓ₁' ℓ₂' p'
  have q2 := congrFun h 2
  have q3 := congrFun h 1
  have q4 := congrFun h 7
  have q5 := congrFun h 10
  rw [Net.cf15_2, Net.cf15_2] at q2
  rw [Net.cf15_1, Net.cf15_1] at q3
  rw [Net.cf15_7, Net.cf15_7] at q4
  rw [Net.cf15_10, Net.cf15_10] at q5
  obtain ⟨-, g2, g3, -, g4, -, g5⟩ := goodDiamond5_quartetCF r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
  obtain ⟨-, b2, b3, -, -, -, -, -, -, -, b4, -, -, b5, -⟩ :=
    badDiamond5_quartetCF r' s' γ' t₀' t₁' t₁₁' ℓ₁' ℓ₂' p'
  rw [g2, b2] at q2
  rw [g3, b3] at q3
  rw [g4, b4] at q4
  rw [g5, b5] at q5
  have e23 : exp (-t₂ - t₃) = exp (-t₂) * exp (-t₃) := by rw [sub_eq_add_neg, exp_add]
  have e01 : exp (-t₀' - t₁₁') = exp (-t₀') * exp (-t₁₁') := by rw [sub_eq_add_neg, exp_add]
  rw [e23] at q4 q5
  rw [e01] at q5
  -- `y_b := γ'(1 - e^{-t₀'}) = (1 - γ)(1 - e^{-t₂})` from `ABCD`
  have hy : γ' * (1 - exp (-t₀')) = (1 - γ) * (1 - exp (-t₂)) := by linarith
  -- from `ACDE`: `e^{-t₁₁'} = e^{-t₃}(1 - γ z₂)`; from `BCDE`: `e^{-t₃}(1 - z₂) = e^{-t₁₁'}(1 - y_b)`
  have h4 : exp (-t₁₁') = exp (-t₃) * (1 - γ * (1 - exp (-t₂))) := by linarith
  have h5 : exp (-t₂) * exp (-t₃) = exp (-t₁₁') * (1 - γ' * (1 - exp (-t₀'))) := by linarith
  rw [hy, h4] at h5
  have hz : 0 < 1 - exp (-t₂) := by have := exp_lt_one_iff.2 (by linarith : -t₂ < 0); linarith
  have h3pos := exp_pos (-t₃)
  have : exp (-t₃) * (γ * (1 - γ) * (1 - exp (-t₂)) ^ 2) = 0 := by nlinarith
  have hne : exp (-t₃) * (γ * (1 - γ) * (1 - exp (-t₂)) ^ 2) ≠ 0 := by
    have : 0 < γ * (1 - γ) := mul_pos hγ₀ (by linarith)
    positivity
  exact hne this

/-- **A 5-taxon network with a 3-cycle has the quartet CFs of a tree** (finding on `snaq:id5all`).
For `0 ≤ γ < 1`, any lengths and any placements of the roots, `threeCycle5` has the 15 quartet CFs
of `fiveTaxonTree` with `u₁ = t₁ - log(1 - γ + γe^{-t₀})` and `u₂ = t₂`. -/
theorem threeCycle5_eq_fiveTaxonTree (r : RootCycle5) (r' : RootTree5) (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ s' : ℝ)
    (p p' : Fin 5 → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).cf15 =
      (fiveTaxonTree r' s' (t₁ - log (1 - γ + γ * exp (-t₀))) t₂ p').cf15 := by
  have hX : 0 < 1 - γ + γ * exp (-t₀) := by positivity
  have hu : exp (-(t₁ - log (1 - γ + γ * exp (-t₀)))) = exp (-t₁) * (1 - γ + γ * exp (-t₀)) := by
    rw [neg_sub, sub_eq_add_neg, exp_add, exp_log hX, mul_comm]
  have hu' : exp (-(t₁ - log (1 - γ + γ * exp (-t₀))) - t₂) =
      exp (-t₁ - t₂) * (1 - γ + γ * exp (-t₀)) := by
    rw [sub_eq_add_neg _ t₂, exp_add, hu, sub_eq_add_neg (-t₁), exp_add]
    ring
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ :=
    threeCycle5_quartetCF r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ :=
    fiveTaxonTree_quartetCF r' s' (t₁ - log (1 - γ + γ * exp (-t₀))) t₂ p'
  funext i
  fin_cases i <;>
    simp only [Net.cf15_0, Net.cf15_1, Net.cf15_2, Net.cf15_3, Net.cf15_4, Net.cf15_5, Net.cf15_6,
      Net.cf15_7, Net.cf15_8, Net.cf15_9, Net.cf15_10, Net.cf15_11, Net.cf15_12, Net.cf15_13,
      Net.cf15_14, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, k0, k1, k2, k3, k4,
      k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, hu, hu'] <;>
    ring

/-- **A 5-taxon network with a 3-cycle that is not identifiable from the tree** (finding on
`snaq:id5all`; S1 Text, §2.1). For all parameters of `threeCycle5` with `γ ∈ (0, 1)` and positive
tree edges `t₀`, `t₁`, `t₂`, there are positive lengths `u₁`, `u₂` for which `fiveTaxonTree`, the tree
obtained by removing either hybrid edge, has the same quartet CFs, whatever the placements of the
roots. S1 Text concludes that every 5-taxon network with one hybridization and `k ≥ 3` is
generically identifiable from the tree under these conditions. -/
theorem threeCycle5_not_identifiable (γ t₀ t₁ t₂ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (ht₀ : 0 < t₀)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ 0 < u₂ ∧ ∀ (r : RootCycle5) (r' : RootTree5) (s ℓ₁ ℓ₂ s' : ℝ)
      (p p' : Fin 5 → ℝ),
      (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).cf15 = (fiveTaxonTree r' s' u₁ u₂ p').cf15 := by
  refine ⟨t₁ - log (1 - γ + γ * exp (-t₀)), t₂, ?_, ht₂, fun r r' s ℓ₁ ℓ₂ s' p p' =>
    threeCycle5_eq_fiveTaxonTree r r' s γ t₀ t₁ t₂ ℓ₁ ℓ₂ s' p p' hγ₀.le hγ₁⟩
  have hX : 0 < 1 - γ + γ * exp (-t₀) := by positivity
  have hX1 : 1 - γ + γ * exp (-t₀) < 1 := by
    have : exp (-t₀) < 1 := exp_lt_one_iff.2 (by linarith)
    nlinarith
  have : log (1 - γ + γ * exp (-t₀)) < 0 := log_neg hX hX1
  linarith

end Snaq
