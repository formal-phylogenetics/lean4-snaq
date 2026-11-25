module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model

/-! # The 5-taxon network of S1 Text, §2.1 (Table S1)

The quartet CFs of `Snaq.badDiamond5`, for every placement of the root, by the computation of
`External.AllmanDegnanRhodes2011.cf_prove`. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

private theorem badDiamond5_pendantA_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **Table S1** (`snaq:net5taxa`; S1 Text, §2.1): the 15 quartet CFs of the 5-taxon network (the
bad diamond I), for every placement of the root, with the labels of the 4-taxon sets and quartets
corrected (the second block of Table S1 is `ABCE`, the third `ABDE` with the quartets `AB|DE`,
`AD|BE`, `AE|BD`, and the fifth has `BC|DE`, `BD|CE`, `BE|CD`). -/
theorem badDiamond5_quartetCF (r : RootBad5) (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  cases r
  · exact ⟨badDiamond5_pendantA_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_edgeT₁_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_edgeT₀_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_pendantC_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_edgeT₁₁_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_pendantD_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_pendantE_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_major_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_minor_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩

end Snaq
