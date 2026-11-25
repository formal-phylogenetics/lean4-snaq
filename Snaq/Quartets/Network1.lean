module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model

/-! # Network 1 (S1 Text, §1.1)

The quartet CFs of `Snaq.network1`, for every placement of the root, by the argument of the main
text: the lineages below the hybrid node coalesce there or not, each remaining lineage takes a
hybrid edge independently, and the CFs are then those of quartet trees (Allman, Degnan, Rhodes
2011), computed by `External.AllmanDegnanRhodes2011.cf_prove`. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

private theorem network1_major_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .major s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          2 * γ * (1 - γ) * (1 - Real.exp (-t₁) + 1 / 3 * Real.exp (-t₁ - t₃)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_major_AC (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .major s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_major_AD (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .major s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_minor_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .minor s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          2 * γ * (1 - γ) * (1 - Real.exp (-t₁) + 1 / 3 * Real.exp (-t₁ - t₃)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_minor_AC (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .minor s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_minor_AD (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .minor s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_cycleEdge_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .cycleEdge s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          2 * γ * (1 - γ) * (1 - Real.exp (-t₁) + 1 / 3 * Real.exp (-t₁ - t₃)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_cycleEdge_AC (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .cycleEdge s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_cycleEdge_AD (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .cycleEdge s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_pendantC_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .pendantC s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          2 * γ * (1 - γ) * (1 - Real.exp (-t₁) + 1 / 3 * Real.exp (-t₁ - t₃)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_pendantC_AC (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .pendantC s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_pendantC_AD (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .pendantC s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_pendantD_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .pendantD s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          2 * γ * (1 - γ) * (1 - Real.exp (-t₁) + 1 / 3 * Real.exp (-t₁ - t₃)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_pendantD_AC (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .pendantD s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network1_pendantD_AD (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 .pendantD s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) := by
  simp only [Net.quartetCF_toPhylo, network1, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **Network 1** (`snaq:net1`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 3-cycle whose hybrid node is the parent of the cherry `AB` are those of S1 Text:
`CF_{AB|CD} = (1-γ)²(1 - ⅔e^{-t₁-t₂}) + 2γ(1-γ)(1 - e^{-t₁} + ⅓e^{-t₁-t₃}) + γ²(1 - ⅔e^{-t₁-t₄})`, and
`CF_{AC|BD} = CF_{AD|BC} = (1-γ)² ⅓e^{-t₁-t₂} + γ(1-γ)e^{-t₁}(1 - ⅓e^{-t₃}) + γ² ⅓e^{-t₁-t₄}`.
The identities hold for all real values of the parameters. -/
theorem network1_quartetCF (r : Root1) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
        (1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) +
          2 * γ * (1 - γ) * (1 - Real.exp (-t₁) + 1 / 3 * Real.exp (-t₁ - t₃)) +
          γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₁ - t₄)) ∧
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
        (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) ∧
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
        (1 - γ) ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂)) +
          γ * (1 - γ) * Real.exp (-t₁) * (1 - 1 / 3 * Real.exp (-t₃)) +
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) := by
  cases r
  · exact ⟨network1_major_AB s γ t₁ t₂ t₃ t₄ p, network1_major_AC s γ t₁ t₂ t₃ t₄ p, network1_major_AD s γ t₁ t₂ t₃ t₄ p⟩
  · exact ⟨network1_minor_AB s γ t₁ t₂ t₃ t₄ p, network1_minor_AC s γ t₁ t₂ t₃ t₄ p, network1_minor_AD s γ t₁ t₂ t₃ t₄ p⟩
  · exact ⟨network1_cycleEdge_AB s γ t₁ t₂ t₃ t₄ p, network1_cycleEdge_AC s γ t₁ t₂ t₃ t₄ p, network1_cycleEdge_AD s γ t₁ t₂ t₃ t₄ p⟩
  · exact ⟨network1_pendantC_AB s γ t₁ t₂ t₃ t₄ p, network1_pendantC_AC s γ t₁ t₂ t₃ t₄ p, network1_pendantC_AD s γ t₁ t₂ t₃ t₄ p⟩
  · exact ⟨network1_pendantD_AB s γ t₁ t₂ t₃ t₄ p, network1_pendantD_AC s γ t₁ t₂ t₃ t₄ p, network1_pendantD_AD s γ t₁ t₂ t₃ t₄ p⟩

end Snaq
