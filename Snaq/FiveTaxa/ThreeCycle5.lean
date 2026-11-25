module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model

/-! # A 5-taxon network with a 3-cycle

The quartet CFs of `Snaq.threeCycle5`, for every placement of the root, by the computation of
`External.AllmanDegnanRhodes2011.cf_prove`. With `X = 1 - γ + γe^{-t₀}`, the probability that the
lineages of `A` and `B` reach the node `v` without coalescing, they are those of `fiveTaxonTree`
with `e^{-u₁} = e^{-t₁} X` and `u₂ = t₂`. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

private theorem threeCycle5_edgeT₀_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **The quartet CFs of `threeCycle5`** (finding on `snaq:id5all`), for every placement of the root, with
`X = 1 - γ + γe^{-t₀}`: on `ABCD`, `ABCE` and `ABDE`, those of a tree whose internal path between
the cherry `AB` and the other two taxa has `e^{-t}` multiplied by `X`; on `ACDE` and `BCDE`, those
of the tree `(A, C, (D, E))` with internal edge `t₂`. -/
theorem threeCycle5_quartetCF (r : RootCycle5) (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  cases r
  · exact ⟨threeCycle5_edgeT₀_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_pendantB_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_edgeT₁_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_pendantC_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_edgeT₂_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_pendantD_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_pendantE_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_major_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_minor_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩

end Snaq
