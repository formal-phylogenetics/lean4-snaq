module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model
public import Snaq.Quartets.Displayed

/-! # Network 5 (S1 Text, §1.1)

The quartet CFs of `Snaq.network5`, for every placement of the root, by the argument of the main
text (Fig 2): the hybrid node is the parent of `C`, whose lineage takes the hybrid edge of `γ`
or that of `1 - γ`. Each quartet CF is the weighted average, with these weights, of the CFs of the
two displayed trees (`Snaq.quartetCF_eq_displayed`), which are those of the quartet tree
(`Snaq.quartetTree_quartetCF_all`). The tactic `displayed_cf` runs this argument for each rooting
and each quartet.

`network5_quartetCF_direct` gives the same CFs by the direct computation of the expected
score of the four lineages (`External.AllmanDegnanRhodes2011.cf_prove`), a simpler argument
that is not the paper's. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

/-- **Network 5** (`snaq:net5`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 2-cycle on the pendant edge of `C` are those of the quartet tree `AB|CD` with internal edge
`t₁`: `CF_{AB|CD} = 1 - ⅔e^{-t₁}`, `CF_{AC|BD} = CF_{AD|BC} = ⅓e^{-t₁}`. -/
theorem network5_quartetCF (r : Root5) (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
        1 - 2 / 3 * Real.exp (-t₁) ∧
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
        1 / 3 * Real.exp (-t₁) ∧
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
        1 / 3 * Real.exp (-t₁) := by
  cases r <;> simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo] <;>
    refine ⟨?_, ?_, ?_⟩ <;> displayed_cf γ

/-! ### The direct computation -/

private theorem network5_pendantA_AB (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .pendantA s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_pendantA_AC (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .pendantA s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_pendantA_AD (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .pendantA s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_pendantB_AB (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .pendantB s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_pendantB_AC (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .pendantB s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_pendantB_AD (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .pendantB s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_internal_AB (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .internal s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_internal_AC (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .internal s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_internal_AD (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .internal s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_pendantD_AB (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .pendantD s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_pendantD_AC (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .pendantD s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_pendantD_AD (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .pendantD s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_edgeC_AB (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .edgeC s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_edgeC_AC (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .edgeC s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_edgeC_AD (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .edgeC s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_hyb₁_AB (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .hyb₁ s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_hyb₁_AC (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .hyb₁ s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_hyb₁_AD (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .hyb₁ s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_hyb₂_AB (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .hyb₂ s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_hyb₂_AC (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .hyb₂ s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem network5_hyb₂_AD (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 .hyb₂ s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) := by
  simp only [Net.quartetCF_toPhylo, network5, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **Network 5, by the direct computation.** The quartet CFs of `network5_quartetCF`, by the
direct computation of the expected score of the four lineages
(`External.AllmanDegnanRhodes2011.cf_prove`). This argument is simpler than the paper's
and is recorded in the report's list of simpler proofs; it is not the paper's argument,
which goes through the displayed trees. -/
theorem network5_quartetCF_direct (r : Root5) (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
        1 - 2 / 3 * Real.exp (-t₁) ∧
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
        1 / 3 * Real.exp (-t₁) ∧
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
        1 / 3 * Real.exp (-t₁) := by
  cases r
  · exact ⟨network5_pendantA_AB s γ t₁ a b e₁ e₂ p, network5_pendantA_AC s γ t₁ a b e₁ e₂ p, network5_pendantA_AD s γ t₁ a b e₁ e₂ p⟩
  · exact ⟨network5_pendantB_AB s γ t₁ a b e₁ e₂ p, network5_pendantB_AC s γ t₁ a b e₁ e₂ p, network5_pendantB_AD s γ t₁ a b e₁ e₂ p⟩
  · exact ⟨network5_internal_AB s γ t₁ a b e₁ e₂ p, network5_internal_AC s γ t₁ a b e₁ e₂ p, network5_internal_AD s γ t₁ a b e₁ e₂ p⟩
  · exact ⟨network5_pendantD_AB s γ t₁ a b e₁ e₂ p, network5_pendantD_AC s γ t₁ a b e₁ e₂ p, network5_pendantD_AD s γ t₁ a b e₁ e₂ p⟩
  · exact ⟨network5_edgeC_AB s γ t₁ a b e₁ e₂ p, network5_edgeC_AC s γ t₁ a b e₁ e₂ p, network5_edgeC_AD s γ t₁ a b e₁ e₂ p⟩
  · exact ⟨network5_hyb₁_AB s γ t₁ a b e₁ e₂ p, network5_hyb₁_AC s γ t₁ a b e₁ e₂ p, network5_hyb₁_AD s γ t₁ a b e₁ e₂ p⟩
  · exact ⟨network5_hyb₂_AB s γ t₁ a b e₁ e₂ p, network5_hyb₂_AC s γ t₁ a b e₁ e₂ p, network5_hyb₂_AD s γ t₁ a b e₁ e₂ p⟩

end Snaq
