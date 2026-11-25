module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model

/-! # The 5-taxon tree of S1 Text, §2.1 (Table S2)

The quartet CFs of `Snaq.fiveTaxonTree`, for every placement of the root, by the computation of
`External.AllmanDegnanRhodes2011.cf_prove`. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

private theorem fiveTaxonTree_pendantA_ABCD_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_ABCD_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_ABCD_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_ABCE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_ABCE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_ABCE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_ABDE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_ABDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_ABDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_ACDE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_ACDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_ACDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_BCDE_BC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_BCDE_BD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantA_BCDE_BE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_ABCD_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_ABCD_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_ABCD_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_ABCE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_ABCE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_ABCE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_ABDE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_ABDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_ABDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_ACDE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_ACDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_ACDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_BCDE_BC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_BCDE_BD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantB_BCDE_BE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_ABCD_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_ABCD_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_ABCD_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_ABCE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_ABCE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_ABCE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_ABDE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_ABDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_ABDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_ACDE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_ACDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_ACDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_BCDE_BC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_BCDE_BD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₁_BCDE_BE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_ABCD_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_ABCD_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_ABCD_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_ABCE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_ABCE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_ABCE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_ABDE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_ABDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_ABDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_ACDE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_ACDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_ACDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_BCDE_BC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_BCDE_BD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantC_BCDE_BE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_ABCD_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_ABCD_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_ABCD_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_ABCE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_ABCE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_ABCE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_ABDE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_ABDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_ABDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_ACDE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_ACDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_ACDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_BCDE_BC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_BCDE_BD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_edgeU₂_BCDE_BE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_ABCD_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_ABCD_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_ABCD_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_ABCE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_ABCE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_ABCE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_ABDE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_ABDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_ABDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_ACDE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_ACDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_ACDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_BCDE_BC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_BCDE_BD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantD_BCDE_BE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_ABCD_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_ABCD_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_ABCD_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_ABCE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_ABCE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_ABCE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_ABDE_AB (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_ABDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_ABDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_ACDE_AC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_ACDE_AD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_ACDE_AE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_BCDE_BC (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_BCDE_BD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem fiveTaxonTree_pendantE_BCDE_BE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  simp only [Net.quartetCF_toPhylo, fiveTaxonTree, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **Table S2** (`snaq:net5taxa`; S1 Text, §2.1): the 15 quartet CFs of the 5-taxon tree, for every
placement of the root (the second block of Table S2 is `ABCE`). -/
theorem fiveTaxonTree_quartetCF (r : RootTree5) (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree r s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  cases r
  · exact ⟨fiveTaxonTree_pendantA_ABCD_AB s u₁ u₂ p, fiveTaxonTree_pendantA_ABCD_AC s u₁ u₂ p, fiveTaxonTree_pendantA_ABCD_AD s u₁ u₂ p, fiveTaxonTree_pendantA_ABCE_AB s u₁ u₂ p, fiveTaxonTree_pendantA_ABCE_AC s u₁ u₂ p, fiveTaxonTree_pendantA_ABCE_AE s u₁ u₂ p, fiveTaxonTree_pendantA_ABDE_AB s u₁ u₂ p, fiveTaxonTree_pendantA_ABDE_AD s u₁ u₂ p, fiveTaxonTree_pendantA_ABDE_AE s u₁ u₂ p, fiveTaxonTree_pendantA_ACDE_AC s u₁ u₂ p, fiveTaxonTree_pendantA_ACDE_AD s u₁ u₂ p, fiveTaxonTree_pendantA_ACDE_AE s u₁ u₂ p, fiveTaxonTree_pendantA_BCDE_BC s u₁ u₂ p, fiveTaxonTree_pendantA_BCDE_BD s u₁ u₂ p, fiveTaxonTree_pendantA_BCDE_BE s u₁ u₂ p⟩
  · exact ⟨fiveTaxonTree_pendantB_ABCD_AB s u₁ u₂ p, fiveTaxonTree_pendantB_ABCD_AC s u₁ u₂ p, fiveTaxonTree_pendantB_ABCD_AD s u₁ u₂ p, fiveTaxonTree_pendantB_ABCE_AB s u₁ u₂ p, fiveTaxonTree_pendantB_ABCE_AC s u₁ u₂ p, fiveTaxonTree_pendantB_ABCE_AE s u₁ u₂ p, fiveTaxonTree_pendantB_ABDE_AB s u₁ u₂ p, fiveTaxonTree_pendantB_ABDE_AD s u₁ u₂ p, fiveTaxonTree_pendantB_ABDE_AE s u₁ u₂ p, fiveTaxonTree_pendantB_ACDE_AC s u₁ u₂ p, fiveTaxonTree_pendantB_ACDE_AD s u₁ u₂ p, fiveTaxonTree_pendantB_ACDE_AE s u₁ u₂ p, fiveTaxonTree_pendantB_BCDE_BC s u₁ u₂ p, fiveTaxonTree_pendantB_BCDE_BD s u₁ u₂ p, fiveTaxonTree_pendantB_BCDE_BE s u₁ u₂ p⟩
  · exact ⟨fiveTaxonTree_edgeU₁_ABCD_AB s u₁ u₂ p, fiveTaxonTree_edgeU₁_ABCD_AC s u₁ u₂ p, fiveTaxonTree_edgeU₁_ABCD_AD s u₁ u₂ p, fiveTaxonTree_edgeU₁_ABCE_AB s u₁ u₂ p, fiveTaxonTree_edgeU₁_ABCE_AC s u₁ u₂ p, fiveTaxonTree_edgeU₁_ABCE_AE s u₁ u₂ p, fiveTaxonTree_edgeU₁_ABDE_AB s u₁ u₂ p, fiveTaxonTree_edgeU₁_ABDE_AD s u₁ u₂ p, fiveTaxonTree_edgeU₁_ABDE_AE s u₁ u₂ p, fiveTaxonTree_edgeU₁_ACDE_AC s u₁ u₂ p, fiveTaxonTree_edgeU₁_ACDE_AD s u₁ u₂ p, fiveTaxonTree_edgeU₁_ACDE_AE s u₁ u₂ p, fiveTaxonTree_edgeU₁_BCDE_BC s u₁ u₂ p, fiveTaxonTree_edgeU₁_BCDE_BD s u₁ u₂ p, fiveTaxonTree_edgeU₁_BCDE_BE s u₁ u₂ p⟩
  · exact ⟨fiveTaxonTree_pendantC_ABCD_AB s u₁ u₂ p, fiveTaxonTree_pendantC_ABCD_AC s u₁ u₂ p, fiveTaxonTree_pendantC_ABCD_AD s u₁ u₂ p, fiveTaxonTree_pendantC_ABCE_AB s u₁ u₂ p, fiveTaxonTree_pendantC_ABCE_AC s u₁ u₂ p, fiveTaxonTree_pendantC_ABCE_AE s u₁ u₂ p, fiveTaxonTree_pendantC_ABDE_AB s u₁ u₂ p, fiveTaxonTree_pendantC_ABDE_AD s u₁ u₂ p, fiveTaxonTree_pendantC_ABDE_AE s u₁ u₂ p, fiveTaxonTree_pendantC_ACDE_AC s u₁ u₂ p, fiveTaxonTree_pendantC_ACDE_AD s u₁ u₂ p, fiveTaxonTree_pendantC_ACDE_AE s u₁ u₂ p, fiveTaxonTree_pendantC_BCDE_BC s u₁ u₂ p, fiveTaxonTree_pendantC_BCDE_BD s u₁ u₂ p, fiveTaxonTree_pendantC_BCDE_BE s u₁ u₂ p⟩
  · exact ⟨fiveTaxonTree_edgeU₂_ABCD_AB s u₁ u₂ p, fiveTaxonTree_edgeU₂_ABCD_AC s u₁ u₂ p, fiveTaxonTree_edgeU₂_ABCD_AD s u₁ u₂ p, fiveTaxonTree_edgeU₂_ABCE_AB s u₁ u₂ p, fiveTaxonTree_edgeU₂_ABCE_AC s u₁ u₂ p, fiveTaxonTree_edgeU₂_ABCE_AE s u₁ u₂ p, fiveTaxonTree_edgeU₂_ABDE_AB s u₁ u₂ p, fiveTaxonTree_edgeU₂_ABDE_AD s u₁ u₂ p, fiveTaxonTree_edgeU₂_ABDE_AE s u₁ u₂ p, fiveTaxonTree_edgeU₂_ACDE_AC s u₁ u₂ p, fiveTaxonTree_edgeU₂_ACDE_AD s u₁ u₂ p, fiveTaxonTree_edgeU₂_ACDE_AE s u₁ u₂ p, fiveTaxonTree_edgeU₂_BCDE_BC s u₁ u₂ p, fiveTaxonTree_edgeU₂_BCDE_BD s u₁ u₂ p, fiveTaxonTree_edgeU₂_BCDE_BE s u₁ u₂ p⟩
  · exact ⟨fiveTaxonTree_pendantD_ABCD_AB s u₁ u₂ p, fiveTaxonTree_pendantD_ABCD_AC s u₁ u₂ p, fiveTaxonTree_pendantD_ABCD_AD s u₁ u₂ p, fiveTaxonTree_pendantD_ABCE_AB s u₁ u₂ p, fiveTaxonTree_pendantD_ABCE_AC s u₁ u₂ p, fiveTaxonTree_pendantD_ABCE_AE s u₁ u₂ p, fiveTaxonTree_pendantD_ABDE_AB s u₁ u₂ p, fiveTaxonTree_pendantD_ABDE_AD s u₁ u₂ p, fiveTaxonTree_pendantD_ABDE_AE s u₁ u₂ p, fiveTaxonTree_pendantD_ACDE_AC s u₁ u₂ p, fiveTaxonTree_pendantD_ACDE_AD s u₁ u₂ p, fiveTaxonTree_pendantD_ACDE_AE s u₁ u₂ p, fiveTaxonTree_pendantD_BCDE_BC s u₁ u₂ p, fiveTaxonTree_pendantD_BCDE_BD s u₁ u₂ p, fiveTaxonTree_pendantD_BCDE_BE s u₁ u₂ p⟩
  · exact ⟨fiveTaxonTree_pendantE_ABCD_AB s u₁ u₂ p, fiveTaxonTree_pendantE_ABCD_AC s u₁ u₂ p, fiveTaxonTree_pendantE_ABCD_AD s u₁ u₂ p, fiveTaxonTree_pendantE_ABCE_AB s u₁ u₂ p, fiveTaxonTree_pendantE_ABCE_AC s u₁ u₂ p, fiveTaxonTree_pendantE_ABCE_AE s u₁ u₂ p, fiveTaxonTree_pendantE_ABDE_AB s u₁ u₂ p, fiveTaxonTree_pendantE_ABDE_AD s u₁ u₂ p, fiveTaxonTree_pendantE_ABDE_AE s u₁ u₂ p, fiveTaxonTree_pendantE_ACDE_AC s u₁ u₂ p, fiveTaxonTree_pendantE_ACDE_AD s u₁ u₂ p, fiveTaxonTree_pendantE_ACDE_AE s u₁ u₂ p, fiveTaxonTree_pendantE_BCDE_BC s u₁ u₂ p, fiveTaxonTree_pendantE_BCDE_BD s u₁ u₂ p, fiveTaxonTree_pendantE_BCDE_BE s u₁ u₂ p⟩

end Snaq
