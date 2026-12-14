module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model
public import Snaq.Quartets.Displayed

/-! # Network 3 (S1 Text, §1.1)

The quartet CFs of `Snaq.network3`, for every placement of the root, by the argument of the main
text (Fig 2): the hybrid node is the parent of `C`, whose lineage takes the hybrid edge of `γ`
or that of `1 - γ`. Each quartet CF is the weighted average, with these weights, of the CFs of the
two displayed trees (`Snaq.quartetCF_eq_displayed`), which are those of the quartet tree
(`Snaq.quartetTree_quartetCF_all`). The tactic `displayed_cf` runs this argument for each rooting
and each quartet.

`network3_quartetCF_direct` gives the same CFs by the direct computation of the expected
score of the four lineages (`External.AllmanDegnanRhodes2011.cf_prove`), a simpler argument
that is not the paper's. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

/-- **Network 3** (`snaq:net3`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 4-cycle whose hybrid node is the parent of `C`, with major parent the node of `D` and minor
parent the node of `B`, are
`CF_{AB|CD} = (1-γ)(1 - ⅔e^{-t₁}) + γ⅓e^{-t₂}`, `CF_{AC|BD} = (1-γ)⅓e^{-t₁} + γ⅓e^{-t₂}` and
`CF_{AD|BC} = (1-γ)⅓e^{-t₁} + γ(1 - ⅔e^{-t₂})`.

Correction of a misprint (E9): S1 Text gives the formulas of `CF_{AC|BD}` and `CF_{AD|BC}` the other
way round. In its figure, the minor parent of the hybrid node lies on the pendant edge of `B`, so
the displayed tree of the minor hybrid edge has `B` and `C` as sisters, and its split `AD|BC` gets
`γ(1 - ⅔e^{-t₂})`. -/
theorem network3_quartetCF (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) ∧
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) ∧
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) := by
  cases r <;> simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo] <;>
    refine ⟨?_, ?_, ?_⟩ <;> displayed_cf γ

/-! ### The direct computation -/

private theorem network3_pendantA_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .pendantA s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_pendantA_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .pendantA s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_pendantA_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .pendantA s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_pendantB_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .pendantB s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_pendantB_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .pendantB s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_pendantB_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .pendantB s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_edgeB_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .edgeB s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_edgeB_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .edgeB s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_edgeB_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .edgeB s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_internal_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_internal_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_internal_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_pendantD_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .pendantD s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_pendantD_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .pendantD s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_pendantD_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .pendantD s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_major_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .major s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_major_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .major s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_major_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .major s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_minor_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .minor s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_minor_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .minor s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network3_minor_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 .minor s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, network3, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **Network 3, by the direct computation.** The quartet CFs of `network3_quartetCF`, by the
direct computation of the expected score of the four lineages
(`External.AllmanDegnanRhodes2011.cf_prove`). This argument is simpler than the paper's
and is recorded in the report's list of simpler proofs; it is not the paper's argument,
which goes through the displayed trees. -/
theorem network3_quartetCF_direct (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) ∧
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) ∧
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) := by
  cases r
  · exact ⟨network3_pendantA_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_pendantA_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_pendantA_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨network3_pendantB_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_pendantB_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_pendantB_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨network3_edgeB_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_edgeB_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_edgeB_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨network3_internal_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_internal_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_internal_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨network3_pendantD_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_pendantD_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_pendantD_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨network3_major_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_major_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_major_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨network3_minor_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_minor_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, network3_minor_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩

end Snaq
