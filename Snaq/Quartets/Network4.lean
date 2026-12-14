module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model
public import Snaq.Quartets.Displayed

/-! # Network 4 (S1 Text, §1.1)

The quartet CFs of `Snaq.network4`, for every placement of the root, by the argument of the main
text (Fig 3): the hybrid node is the parent, by the edge `t₂`, of the cherry `CD`. The lineages
of `C` and `D` coalesce on that edge with probability `1 - e^{-t₂}`, and the gene tree then has
the cherry `CD`; otherwise each takes a hybrid edge independently, which gives four displayed
trees with the weights `γ²`, `γ(1 - γ)`, `γ(1 - γ)`, `(1 - γ)²` (`Snaq.quartetCF_eq_displayed₂`).
The CFs of the displayed trees are those of the quartet tree (`Snaq.quartetTree_quartetCF_all`).
The tactic `displayed₂_cf` runs this argument for each rooting and each quartet.

`network4_quartetCF_direct` gives the same CFs by the direct computation of the expected
score of the four lineages (`External.AllmanDegnanRhodes2011.cf_prove`), a simpler argument
that is not the paper's. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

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
  cases r <;> simp only [Net.quartetCF_toPhylo, network4, Net.toPhylo, Side.toPhylo] <;>
    refine ⟨?_, ?_, ?_⟩ <;> displayed₂_cf γ t₂ 2 3

/-! ### The direct computation -/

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

/-- **Network 4, by the direct computation.** The quartet CFs of `network4_quartetCF`, by the
direct computation of the expected score of the four lineages
(`External.AllmanDegnanRhodes2011.cf_prove`). This argument is simpler than the paper's
and is recorded in the report's list of simpler proofs; it is not the paper's argument,
which goes through the displayed trees. -/
theorem network4_quartetCF_direct (r : Root4) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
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
