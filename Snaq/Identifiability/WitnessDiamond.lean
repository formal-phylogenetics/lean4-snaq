module

public import Snaq.Identifiability.Witness
public import Snaq.Identifiability.WitnessDiamondAlgebra

/-! # Diamonds with one taxon next to the hybrid edges are not identifiable

The witnesses of `Snaq.badDiamond2_not_identifiable` and
`Snaq.fourCycle_not_identifiable_of_diamondD`, the formalization's own constructions (the paper
counts algebraically independent equations with Macaulay2). For `γ'` near `γ`, the tree edges
`x₁' = 1 - γ(1 - x₁)/γ'`, `x₂' = 1 - (1-γ)(1 - x₂)/(1-γ')` keep the CFs of the taxa taken one per
component and those of the pairs of the component opposite the hybrid node, and the hybrid edges
with the factor `L` of the separations of the hybrid component solve the linear system of its pairs
(`Snaq.solve_diamond`). Where `diamondD` vanishes this also keeps the CFs with two pairs
(`Snaq.diamond_H`). All are continuous in `γ'`, with the values of `N` at `γ' = γ`. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

universe u

local notation "PNet" => Phylogenetics.Net

/-- **The curve of parameters of a diamond**: for every `c₀ > 0`, some `γ' ≠ γ` in `(0, 1)` with
tree edges `y₁, y₂ ∈ (0, 1)`, hybrid edges `X₀, X₃ ∈ (0, 1)` and a factor `L ∈ (0, e^{c₀})` of the
separations of the hybrid component that keep the quantities of `Snaq.pcf_badDiamond2`, and that of
`Snaq.pcf_diamondD` where `diamondD` vanishes. -/
theorem diamond_curve {γ x₀ x₁ x₂ x₃ c₀ : ℝ} (hγ : 0 < γ ∧ γ < 1) (h₀ : 0 < x₀ ∧ x₀ < 1)
    (h₁ : 0 < x₁ ∧ x₁ < 1) (h₂ : 0 < x₂ ∧ x₂ < 1) (h₃ : 0 < x₃ ∧ x₃ < 1) (hc₀ : 0 < c₀) :
    ∃ G y₁ y₂ L X₀ X₃ : ℝ, G ≠ γ ∧ 0 < G ∧ G < 1 ∧ 0 < y₁ ∧ y₁ < 1 ∧ 0 < y₂ ∧ y₂ < 1 ∧
      0 < L ∧ L < Real.exp c₀ ∧ 0 < X₀ ∧ X₀ < 1 ∧ 0 < X₃ ∧ X₃ < 1 ∧
      y₁ = 1 - γ * (1 - x₁) / G ∧ y₂ = 1 - (1 - γ) * (1 - x₂) / (1 - G) ∧
      L * (G ^ 2 * X₀ + (1 - G) ^ 2 * y₂ * X₃ + G * (1 - G) * (3 - y₁)) =
        γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₂ * x₃ + γ * (1 - γ) * (3 - x₁) ∧
      L * (G ^ 2 * X₀ + (1 - G) ^ 2 * X₃ + G * (1 - G) * (3 - y₁ * y₂)) =
        γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₁ * x₂) ∧
      L * (G ^ 2 * X₀ * y₁ + (1 - G) ^ 2 * X₃ + G * (1 - G) * (3 - y₂)) =
        γ ^ 2 * x₀ * x₁ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₂) ∧
      ((1 - γ) * ((1 - x₂) + (1 - x₃)) - γ * ((1 - x₀) + (1 - x₁)) = 0 →
        L * (G ^ 2 * X₀ * y₁ + (1 - G) ^ 2 * y₂ * X₃ + 2 * G * (1 - G)) =
          γ ^ 2 * x₀ * x₁ + (1 - γ) ^ 2 * x₂ * x₃ + 2 * γ * (1 - γ)) := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  set P := γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₂ * x₃ + γ * (1 - γ) * (3 - x₁) with hP
  set Q := γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₁ * x₂) with hQ
  set R := γ ^ 2 * x₀ * x₁ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₂) with hR
  set y1f : ℝ → ℝ := fun G => 1 - γ * (1 - x₁) / G with hy1f
  set y2f : ℝ → ℝ := fun G => 1 - (1 - γ) * (1 - x₂) / (1 - G) with hy2f
  set Wf : ℝ → ℝ := fun G => (Q - (Q - R) / (1 - y1f G) - (Q - P) / (1 - y2f G)) /
    (G * (1 - G) * (3 - y1f G - y2f G - y1f G * y2f G)) with hWf
  set Uf : ℝ → ℝ := fun G => (Q - R) / (1 - y1f G) - G * (1 - G) * y2f G * Wf G with hUf
  set Vf : ℝ → ℝ := fun G => (Q - P) / (1 - y2f G) - G * (1 - G) * y1f G * Wf G with hVf
  set X0f : ℝ → ℝ := fun G => Uf G / (Wf G * G ^ 2) with hX0f
  set X3f : ℝ → ℝ := fun G => Vf G / (Wf G * (1 - G) ^ 2) with hX3f
  have hγne : γ ≠ 0 := hγ0.ne'
  have hγ1ne : 1 - γ ≠ 0 := by linarith
  have hx1 : 1 - x₁ ≠ 0 := by linarith [h₁.2]
  have hx2 : 1 - x₂ ≠ 0 := by linarith [h₂.2]
  -- the values at `γ`
  have hy1γ : y1f γ = x₁ := by simp only [hy1f]; field_simp; ring
  have hy2γ : y2f γ = x₂ := by simp only [hy2f]; field_simp; ring
  have hden : 3 - x₁ - x₂ - x₁ * x₂ ≠ 0 := by nlinarith [h₁.1, h₂.1, h₁.2, h₂.2]
  have hWγ : Wf γ = 1 := by
    simp only [hWf, hy1γ, hy2γ, hP, hQ, hR]
    rw [div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hγne hγ1ne) hden)]
    field_simp
    ring
  have hUγ : Uf γ = γ ^ 2 * x₀ := by
    simp only [hUf, hWγ, hy1γ, hy2γ, hQ, hR]; field_simp; ring
  have hVγ : Vf γ = (1 - γ) ^ 2 * x₃ := by
    simp only [hVf, hWγ, hy1γ, hy2γ, hQ, hP]; field_simp; ring
  have hX0γ : X0f γ = x₀ := by simp only [hX0f, hUγ, hWγ]; field_simp
  have hX3γ : X3f γ = x₃ := by simp only [hX3f, hVγ, hWγ]; field_simp
  -- continuity at `γ`
  have cy1 : ContinuousAt y1f γ := ContinuousAt.sub (by fun_prop)
    (ContinuousAt.div (by fun_prop) (by fun_prop) hγne)
  have cy2 : ContinuousAt y2f γ := ContinuousAt.sub (by fun_prop)
    (ContinuousAt.div (by fun_prop) (by fun_prop) hγ1ne)
  have h1y1 : 1 - y1f γ ≠ 0 := by rw [hy1γ]; exact hx1
  have h1y2 : 1 - y2f γ ≠ 0 := by rw [hy2γ]; exact hx2
  have cW : ContinuousAt Wf γ := by
    refine ContinuousAt.div ?_ (by fun_prop) ?_
    · exact ContinuousAt.sub (ContinuousAt.sub (by fun_prop)
        (ContinuousAt.div (by fun_prop) (by fun_prop) h1y1))
        (ContinuousAt.div (by fun_prop) (by fun_prop) h1y2)
    · rw [hy1γ, hy2γ]; exact mul_ne_zero (mul_ne_zero hγne hγ1ne) hden
  have cU : ContinuousAt Uf γ := ContinuousAt.sub
    (ContinuousAt.div (by fun_prop) (by fun_prop) h1y1) (by fun_prop)
  have cV : ContinuousAt Vf γ := ContinuousAt.sub
    (ContinuousAt.div (by fun_prop) (by fun_prop) h1y2) (by fun_prop)
  have cX0 : ContinuousAt X0f γ := ContinuousAt.div cU (by fun_prop)
    (by rw [hWγ]; exact mul_ne_zero one_ne_zero (pow_ne_zero 2 hγne))
  have cX3 : ContinuousAt X3f γ := ContinuousAt.div cV (by fun_prop)
    (by rw [hWγ]; exact mul_ne_zero one_ne_zero (pow_ne_zero 2 hγ1ne))
  -- near `γ`
  have he : (1 : ℝ) ∈ Set.Ioo 0 (Real.exp c₀) := ⟨one_pos, Real.one_lt_exp_iff.2 hc₀⟩
  have hev : ∀ᶠ G in nhds γ, G ∈ Set.Ioo 0 1 ∧ y1f G ∈ Set.Ioo 0 1 ∧ y2f G ∈ Set.Ioo 0 1 ∧
      Wf G ∈ Set.Ioo 0 (Real.exp c₀) ∧ X0f G ∈ Set.Ioo 0 1 ∧ X3f G ∈ Set.Ioo 0 1 :=
    (show ∀ᶠ G in nhds γ, G ∈ Set.Ioo 0 1 from isOpen_Ioo.mem_nhds ⟨hγ0, hγ1⟩).and <|
      (cy1.eventually (isOpen_Ioo.mem_nhds (hy1γ ▸ h₁))).and <|
      (cy2.eventually (isOpen_Ioo.mem_nhds (hy2γ ▸ h₂))).and <|
      (cW.eventually (isOpen_Ioo.mem_nhds (hWγ ▸ he))).and <|
      (cX0.eventually (isOpen_Ioo.mem_nhds (hX0γ ▸ h₀))).and
      (cX3.eventually (isOpen_Ioo.mem_nhds (hX3γ ▸ h₃)))
  obtain ⟨G, hne, ⟨hG0, hG1⟩, ⟨hy10, hy11⟩, ⟨hy20, hy21⟩, ⟨hW0, hW1⟩, ⟨hX00, hX01⟩,
    ⟨hX30, hX31⟩⟩ := exists_ne_of_eventually hev
  -- the relations at `G`
  have hGne : G ≠ 0 := hG0.ne'
  have hG1ne : 1 - G ≠ 0 := by linarith
  have h1y1G : 1 - y1f G ≠ 0 := by linarith
  have h1y2G : 1 - y2f G ≠ 0 := by linarith
  have h3G : 3 - y1f G - y2f G - y1f G * y2f G ≠ 0 := by nlinarith
  have hsol := solve_diamond (P := P) (Q := Q) (R := R) (mul_ne_zero hGne hG1ne) h1y1G h1y2G h3G
  simp only at hsol
  obtain ⟨s1, s2, s3⟩ := hsol
  have hu : Wf G * G ^ 2 * X0f G = Uf G := by simp only [hX0f]; field_simp
  have hv : Wf G * (1 - G) ^ 2 * X3f G = Vf G := by simp only [hX3f]; field_simp
  have hW : Wf G = (Q - (Q - R) / (1 - y1f G) - (Q - P) / (1 - y2f G)) /
      (G * (1 - G) * (3 - y1f G - y2f G - y1f G * y2f G)) := rfl
  have hU : Uf G = (Q - R) / (1 - y1f G) - G * (1 - G) * y2f G * Wf G := rfl
  have hV : Vf G = (Q - P) / (1 - y2f G) - G * (1 - G) * y1f G * Wf G := rfl
  rw [← hW, ← hU, ← hV] at s1 s2 s3
  generalize Uf G = U at hu s1 s2 s3
  generalize Vf G = V at hv s1 s2 s3
  generalize Wf G = W at hu hv s1 s2 s3 hW0 hW1
  generalize X0f G = X0 at hu hX00 hX01
  generalize X3f G = X3 at hv hX30 hX31
  refine ⟨G, y1f G, y2f G, W, X0, X3, hne, hG0, hG1, hy10, hy11, hy20, hy21, hW0, hW1, hX00,
    hX01, hX30, hX31, rfl, rfl, ?_, ?_, ?_, fun hD => ?_⟩
  · linear_combination hu + y2f G * hv + s1
  · linear_combination hu + hv + s2
  · linear_combination y1f G * hu + hv + s3
  · linear_combination y1f G * hu + y2f G * hv +
      diamond_H hγne hGne hG1ne hx1 hx2 hγ1ne h3G rfl rfl s1 s2 s3 hD

variable {X : Type u} [DecidableEq X] {N : PNet X} (Ω : N.Cycle)

/-- The edges of the cycle and the factor of the separations of the hybrid component, from the
curve. -/
theorem diamond_witness (hA : A1Pos N) (hk : Ω.size = 4) (C : (Fin 4 → ℕ) → Prop)
    (hC : ∀ pos : Fin 4 → ℕ, (∀ i, #(univ.filter fun l => pos l = i) ≤ 2) →
      (∀ i, #(univ.filter fun l => pos l = i) ≤ #(Ω.component i)) → C pos)
    (hcf : ∀ G y₁ y₂ L X₀ X₃ : ℝ, G ≠ 0 → 1 - G ≠ 0 →
      y₁ = 1 - Ω.γ * (1 - expEdge Ω 1) / G →
      y₂ = 1 - (1 - Ω.γ) * (1 - expEdge Ω 2) / (1 - G) →
      L * (G ^ 2 * X₀ + (1 - G) ^ 2 * y₂ * X₃ + G * (1 - G) * (3 - y₁)) =
        Ω.γ ^ 2 * expEdge Ω 0 + (1 - Ω.γ) ^ 2 * expEdge Ω 2 * expEdge Ω 3 +
          Ω.γ * (1 - Ω.γ) * (3 - expEdge Ω 1) →
      L * (G ^ 2 * X₀ + (1 - G) ^ 2 * X₃ + G * (1 - G) * (3 - y₁ * y₂)) =
        Ω.γ ^ 2 * expEdge Ω 0 + (1 - Ω.γ) ^ 2 * expEdge Ω 3 +
          Ω.γ * (1 - Ω.γ) * (3 - expEdge Ω 1 * expEdge Ω 2) →
      L * (G ^ 2 * X₀ * y₁ + (1 - G) ^ 2 * X₃ + G * (1 - G) * (3 - y₂)) =
        Ω.γ ^ 2 * expEdge Ω 0 * expEdge Ω 1 + (1 - Ω.γ) ^ 2 * expEdge Ω 3 +
          Ω.γ * (1 - Ω.γ) * (3 - expEdge Ω 2) →
      ((1 - Ω.γ) * ((1 - expEdge Ω 2) + (1 - expEdge Ω 3)) -
          Ω.γ * ((1 - expEdge Ω 0) + (1 - expEdge Ω 1)) = 0 →
        L * (G ^ 2 * X₀ * y₁ + (1 - G) ^ 2 * y₂ * X₃ + 2 * G * (1 - G)) =
          Ω.γ ^ 2 * expEdge Ω 0 * expEdge Ω 1 + (1 - Ω.γ) ^ 2 * expEdge Ω 2 * expEdge Ω 3 +
            2 * Ω.γ * (1 - Ω.γ)) →
      ∀ pos : Fin 4 → ℕ, (∀ l, pos l < 4) → C pos →
        ∀ π : ℕ → ℝ, pairCycleCFx 4 Ω.γ (expEdge Ω) π pos =
          pairCycleCFx 4 G (fun m => if m = 0 then X₀ else if m = 1 then y₁ else if m = 2 then y₂
            else X₃) (fun i => (if i = 0 then L else 1) * π i) pos) :
    NotIdentifiable N Ω := by
  have hA1 := A1_of_A1Pos hA
  obtain ⟨hγ0, hγ1⟩ := gamma_mem_A1 Ω hA1
  have hx : ∀ m < 4, 0 < Real.exp (-Ω.edgeLen m) ∧ Real.exp (-Ω.edgeLen m) < 1 := fun m hm =>
    ⟨Real.exp_pos _, expEdge_lt_one_of_A1Pos Ω hA (by omega)⟩
  obtain ⟨c₀, hc₀, hlam⟩ := exists_lam_bound Ω hA1
  obtain ⟨G, y₁, y₂, L, X₀, X₃, hne, hG0, hG1, hy10, hy11, hy20, hy21, hL0, hL1, hX00, hX01, hX30,
    hX31, ey1, ey2, e12, e13, e23, eH⟩ :=
    diamond_curve ⟨hγ0, hγ1⟩ (hx 0 (by omega)) (hx 1 (by omega)) (hx 2 (by omega))
      (hx 3 (by omega)) hc₀
  set w' : ℕ → ℝ := fun m => if m = 0 then -Real.log X₀ else if m = 1 then -Real.log y₁
    else if m = 2 then -Real.log y₂ else if m = 3 then -Real.log X₃ else Ω.edgeLen m with hw'
  set lam : ℕ → ℝ := fun i => if i = 0 then L else 1 with hlamdef
  obtain ⟨hpend, hhole⟩ := hlam lam fun i => by
    simp only [hlamdef]
    split_ifs
    · exact (Real.log_lt_iff_lt_exp hL0).2 hL1
    · simpa using hc₀
  refine notIdentifiable_of_reparam Ω hA1 G ⟨hG0, hG1⟩ hne w' lam (fun m _ => ?_) (fun i => ?_)
    hpend hhole fun pos π hpos htwo hle => ?_
  · simp only [hw']
    split_ifs
    · exact Or.inr (neg_pos.2 (Real.log_neg hX00 hX01))
    · exact Or.inr (neg_pos.2 (Real.log_neg hy10 hy11))
    · exact Or.inr (neg_pos.2 (Real.log_neg hy20 hy21))
    · exact Or.inr (neg_pos.2 (Real.log_neg hX30 hX31))
    · exact Or.inl rfl
  · simp only [hlamdef]
    split_ifs
    · exact hL0
    · exact one_pos
  · rw [hk] at hpos ⊢
    have key := hcf G y₁ y₂ L X₀ X₃ hG0.ne' (by linarith) ey1 ey2 e12 e13 e23 eH pos hpos
      (hC pos htwo hle) π
    rw [key]
    refine pairCycleCFx_congr _ _ (fun m hm => ?_) hpos
    simp only [hw']
    interval_cases m
    · simp [Real.exp_log hX00]
    · simp [Real.exp_log hy10]
    · simp [Real.exp_log hy20]
    · simp [Real.exp_log hX30]

/-- **Bad diamond II is not identifiable** (`Snaq.badDiamond2_not_identifiable`): the curve of
`Snaq.diamond_curve`. -/
theorem badDiamond2_notIdentifiable (hA : A1Pos N) (hk : Ω.size = 4)
    (h1 : #(Ω.component 1) = 1) (h2 : #(Ω.component 2) = 1) (h3 : #(Ω.component 3) = 1) :
    NotIdentifiable N Ω := by
  refine diamond_witness Ω hA hk (fun pos => #(univ.filter fun l => pos l = 0) ≤ 2 ∧
    #(univ.filter fun l => pos l = 1) ≤ 1 ∧ #(univ.filter fun l => pos l = 2) ≤ 1 ∧
    #(univ.filter fun l => pos l = 3) ≤ 1) (fun pos htwo hle => ⟨htwo 0, (hle 1).trans_eq h1,
    (hle 2).trans_eq h2, (hle 3).trans_eq h3⟩)
    fun G y₁ y₂ L X₀ X₃ hG hG1 ey1 ey2 e12 e13 e23 _ pos hpos hC π => ?_
  exact pcf_badDiamond2 Ω.γ G L (expEdge Ω) _ hG hG1 (by simpa using ey1) (by simpa using ey2)
    (by simpa using e12) (by simpa using e13) (by simpa using e23) pos hpos hC π

/-- **Where `diamondD` vanishes, a diamond with one taxon next to the hybrid edges is not
identifiable** (`Snaq.fourCycle_not_identifiable_of_diamondD`): the curve of
`Snaq.diamond_curve`, which also keeps the quartet CFs with two pairs (`Snaq.diamond_H`). -/
theorem fourCycle_notIdentifiable_of_diamondD (hA : A1Pos N) (hk : Ω.size = 4)
    (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1)
    (hD : (1 - Ω.γ) * ((1 - Real.exp (-Ω.edgeLen 2)) + (1 - Real.exp (-Ω.edgeLen 3))) -
      Ω.γ * ((1 - Real.exp (-Ω.edgeLen 0)) + (1 - Real.exp (-Ω.edgeLen 1))) = 0) :
    NotIdentifiable N Ω := by
  refine diamond_witness Ω hA hk (fun pos => #(univ.filter fun l => pos l = 0) ≤ 2 ∧
    #(univ.filter fun l => pos l = 1) ≤ 1 ∧ #(univ.filter fun l => pos l = 2) ≤ 2 ∧
    #(univ.filter fun l => pos l = 3) ≤ 1) (fun pos htwo hle => ⟨htwo 0, (hle 1).trans_eq h1,
    htwo 2, (hle 3).trans_eq h3⟩)
    fun G y₁ y₂ L X₀ X₃ hG hG1 ey1 ey2 e12 e13 e23 eH pos hpos hC π => ?_
  exact pcf_diamondD Ω.γ G L (expEdge Ω) _ hG hG1 (by simpa using ey1) (by simpa using ey2)
    (by simpa using e12) (by simpa using e13) (by simpa using e23) (by simpa using eH hD) pos
    hpos hC π

end Snaq
