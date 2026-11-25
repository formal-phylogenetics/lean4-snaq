module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model

/-! # The good diamond of Fig. 4 on five taxa

The quartet CFs of `Snaq.goodDiamond5`, for every placement of the root, by the computation of
`External.AllmanDegnanRhodes2011.cf_prove`. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

private theorem goodDiamond5_pendantB_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantB_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantB_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantB_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantB_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantB_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantB_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **The good diamond of Fig. 4 on five taxa** (`snaq:direction`): the quartet CFs of the 4-taxon
sets `ABCD`, `ACDE` and `BCDE` that distinguish it from the bad diamond I, for every placement of
the root. -/
theorem goodDiamond5_quartetCF (r : RootGood5) (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  cases r
  · exact ⟨goodDiamond5_pendantB_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantB_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantB_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantB_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantB_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantB_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantB_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_edgeT₁_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₁_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₁_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₁_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₁_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₁_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₁_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_pendantC_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantC_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantC_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantC_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantC_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantC_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantC_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_edgeT₂_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₂_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₂_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₂_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₂_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₂_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₂_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_edgeT₃_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₃_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₃_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₃_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₃_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₃_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₃_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_pendantD_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantD_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantD_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantD_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantD_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantD_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantD_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_pendantE_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantE_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantE_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantE_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantE_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantE_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantE_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_hyb₁_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₁_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₁_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₁_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₁_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₁_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₁_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_hyb₂_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₂_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₂_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₂_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₂_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₂_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₂_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩

end Snaq
