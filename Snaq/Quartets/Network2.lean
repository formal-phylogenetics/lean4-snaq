module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model

/-! # Network 2 (S1 Text, §1.1)

The quartet CFs of `Snaq.network2`, for every placement of the root, by the argument of the main
text: the lineages below the hybrid node coalesce there or not, each remaining lineage takes a
hybrid edge independently, and the CFs are then those of quartet trees (Allman, Degnan, Rhodes
2011), computed by `External.AllmanDegnanRhodes2011.cf_prove`. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

private theorem network2_pendantA_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .pendantA s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_pendantA_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .pendantA s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_pendantA_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .pendantA s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_pendantB_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .pendantB s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_pendantB_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .pendantB s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_pendantB_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .pendantB s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_internal_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_internal_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_internal_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_cycleEdge_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .cycleEdge s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_cycleEdge_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .cycleEdge s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_cycleEdge_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .cycleEdge s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_pendantC_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .pendantC s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_pendantC_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .pendantC s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_pendantC_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .pendantC s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_major_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .major s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_major_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .major s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_major_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .major s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_minor_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .minor s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_minor_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .minor s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network2_minor_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 .minor s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, network2, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **Network 2** (`snaq:net2`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 3-cycle whose hybrid node is the parent of `D` are
`CF_{AB|CD} = (1-γ)(1 - ⅔e^{-t₁}) + γ(1 - ⅔e^{-t₁-t₂})` and
`CF_{AC|BD} = CF_{AD|BC} = (1-γ)⅓e^{-t₁} + γ⅓e^{-t₁-t₂}`. -/
theorem network2_quartetCF (r : Root2) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) ∧
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) ∧
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) := by
  cases r
  · exact ⟨network2_pendantA_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_pendantA_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_pendantA_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨network2_pendantB_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_pendantB_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_pendantB_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨network2_internal_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_internal_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_internal_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨network2_cycleEdge_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_cycleEdge_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_cycleEdge_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨network2_pendantC_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_pendantC_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_pendantC_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨network2_major_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_major_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_major_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨network2_minor_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_minor_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network2_minor_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩

end Snaq
