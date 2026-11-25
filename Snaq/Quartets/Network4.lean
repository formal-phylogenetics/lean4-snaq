module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model

/-! # Network 4 (S1 Text, §1.1)

The quartet CFs of `Snaq.network4`, for every placement of the root, by the argument of the main
text: the lineages below the hybrid node coalesce there or not, each remaining lineage takes a
hybrid edge independently, and the CFs are then those of quartet trees (Allman, Degnan, Rhodes
2011), computed by `External.AllmanDegnanRhodes2011.cf_prove`. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

private theorem network4_pendantA_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .pendantA s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_pendantA_AC (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .pendantA s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_pendantA_AD (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .pendantA s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_pendantB_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .pendantB s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_pendantB_AC (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .pendantB s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_pendantB_AD (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .pendantB s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_internal_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .internal s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_internal_AC (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .internal s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_internal_AD (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .internal s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_major_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .major s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_major_AC (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .major s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_major_AD (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .major s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_minor_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .minor s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_minor_AC (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .minor s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network4_minor_AD (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 .minor s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **Network 4** (`snaq:net4`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 2-cycle on the internal edge, whose hybrid node is the parent of the cherry `CD`, are
`CF_{AB|CD} = (1-γ)²(1 - ⅔e^{-t₁-t₂-t₃}) + 2γ(1-γ)(1 - ⅔e^{-t₁-t₂}) + γ²(1 - ⅔e^{-t₁-t₂-t₄})` and
`CF_{AC|BD} = CF_{AD|BC} = (1-γ)²⅓e^{-t₁-t₂-t₃} + 2γ(1-γ)⅓e^{-t₁-t₂} + γ²⅓e^{-t₁-t₂-t₄}`. -/
theorem network4_quartetCF (r : Root4) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
        (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂ - t₄)) ∧
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
        (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) ∧
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
        (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₃)) +
          2 * γ * (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) := by
  cases r
  · exact ⟨network4_pendantA_AB s γ t₁ t₂ t₃ t₄ p, network4_pendantA_AC s γ t₁ t₂ t₃ t₄ p, network4_pendantA_AD s γ t₁ t₂ t₃ t₄ p⟩
  · exact ⟨network4_pendantB_AB s γ t₁ t₂ t₃ t₄ p, network4_pendantB_AC s γ t₁ t₂ t₃ t₄ p, network4_pendantB_AD s γ t₁ t₂ t₃ t₄ p⟩
  · exact ⟨network4_internal_AB s γ t₁ t₂ t₃ t₄ p, network4_internal_AC s γ t₁ t₂ t₃ t₄ p, network4_internal_AD s γ t₁ t₂ t₃ t₄ p⟩
  · exact ⟨network4_major_AB s γ t₁ t₂ t₃ t₄ p, network4_major_AC s γ t₁ t₂ t₃ t₄ p, network4_major_AD s γ t₁ t₂ t₃ t₄ p⟩
  · exact ⟨network4_minor_AB s γ t₁ t₂ t₃ t₄ p, network4_minor_AC s γ t₁ t₂ t₃ t₄ p, network4_minor_AD s γ t₁ t₂ t₃ t₄ p⟩

end Snaq
