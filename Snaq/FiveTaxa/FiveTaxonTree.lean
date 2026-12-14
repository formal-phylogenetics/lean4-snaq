module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model
public import Snaq.Quartets.Induced
public import Snaq.Quartets.QuartetTree

/-! # The 5-taxon tree of S1 Text, §2.1 (Table S2)

The quartet CFs of `Snaq.fiveTaxonTree`, for every placement of the root, by the argument of S1
Text, §2.1: the CFs of four taxa are those of the tree induced on them
(`Snaq.quartetCF_of_induced_cf3`), a quartet tree with internal edge `u₁` (on `ABCD` and `ABCE`),
`u₂` (on `ACDE` and `BCDE`) or `u₁ + u₂` (on `ABDE`), whose CFs are those of
`Snaq.quartetTree_quartetCF_all`.

`fiveTaxonTree_quartetCF_direct` gives the same CFs by the direct computation of the expected score
of the four lineages (`External.AllmanDegnanRhodes2011.cf_prove`), a simpler argument that is not
the paper's. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

/-! ### The networks induced on the 4-taxon sets -/

private theorem fiveTaxonTree_induced_pendantA_ABCD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantA s u₁ u₂ p) (x := 4)
    (σ := ![0, 1, 2, 3]) (quartetTree_quartetCF_all .pendantA s u₁
      ![p 0, p 1, p 2, p 3 + u₂])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantA_ABCE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantA s u₁ u₂ p) (x := 3)
    (σ := ![0, 1, 2, 4]) (quartetTree_quartetCF_all .pendantA s u₁
      ![p 0, p 1, p 2, p 4 + u₂])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantA_ABDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantA s u₁ u₂ p) (x := 2)
    (σ := ![0, 1, 3, 4]) (quartetTree_quartetCF_all .pendantA s (u₁ + u₂)
      ![p 0, p 1, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem fiveTaxonTree_induced_pendantA_ACDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantA s u₁ u₂ p) (x := 1)
    (σ := ![0, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA s u₂
      ![p 0 + u₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantA_BCDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantA s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantA s u₁ u₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 1) u₂
      ![p 1 + u₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantB_ABCD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantB s u₁ u₂ p) (x := 4)
    (σ := ![1, 0, 2, 3]) (quartetTree_quartetCF_all .pendantA s u₁
      ![p 1, p 0, p 2, p 3 + u₂])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 1 0 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 1 2 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 1 3 0 2 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantB_ABCE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantB s u₁ u₂ p) (x := 3)
    (σ := ![1, 0, 2, 4]) (quartetTree_quartetCF_all .pendantA s u₁
      ![p 1, p 0, p 2, p 4 + u₂])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 1 0 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 1 2 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 1 3 0 2 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantB_ABDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantB s u₁ u₂ p) (x := 2)
    (σ := ![1, 0, 3, 4]) (quartetTree_quartetCF_all .pendantA s (u₁ + u₂)
      ![p 1, p 0, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 1 0 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 1 2 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 1 3 0 2 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem fiveTaxonTree_induced_pendantB_ACDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantB s u₁ u₂ p) (x := 1)
    (σ := ![0, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 0) u₂
      ![p 0 + u₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantB_BCDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantB s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantB s u₁ u₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA s u₂
      ![p 1 + u₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_edgeU₁_ABCD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .edgeU₁ s u₁ u₂ p) (x := 4)
    (σ := ![0, 1, 2, 3]) (quartetTree_quartetCF_all .internal s u₁
      ![p 0, p 1, p 2, p 3 + u₂])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_edgeU₁_ABCE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .edgeU₁ s u₁ u₂ p) (x := 3)
    (σ := ![0, 1, 2, 4]) (quartetTree_quartetCF_all .internal s u₁
      ![p 0, p 1, p 2, p 4 + u₂])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_edgeU₁_ABDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .edgeU₁ s u₁ u₂ p) (x := 2)
    (σ := ![0, 1, 3, 4]) (quartetTree_quartetCF_all .internal s (u₁ + u₂)
      ![p 0, p 1, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem fiveTaxonTree_induced_edgeU₁_ACDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .edgeU₁ s u₁ u₂ p) (x := 1)
    (σ := ![0, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 0 + s) u₂
      ![p 0 + u₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_edgeU₁_BCDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .edgeU₁ s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .edgeU₁ s u₁ u₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 1 + s) u₂
      ![p 1 + u₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantC_ABCD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantC s u₁ u₂ p) (x := 4)
    (σ := ![2, 3, 0, 1]) (quartetTree_quartetCF_all .pendantA s u₁
      ![p 2, p 3 + u₂, p 0, p 1])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantC_ABCE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantC s u₁ u₂ p) (x := 3)
    (σ := ![2, 4, 0, 1]) (quartetTree_quartetCF_all .pendantA s u₁
      ![p 2, p 4 + u₂, p 0, p 1])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantC_ABDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantC s u₁ u₂ p) (x := 2)
    (σ := ![0, 1, 3, 4]) (quartetTree_quartetCF_all .internal u₁ (u₁ + u₂)
      ![p 0, p 1, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem fiveTaxonTree_induced_pendantC_ACDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantC s u₁ u₂ p) (x := 1)
    (σ := ![2, 0, 3, 4]) (quartetTree_quartetCF_all .pendantA s u₂
      ![p 2, p 0 + u₁, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 1 0 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 1 2 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 1 3 0 2 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantC_BCDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantC s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantC s u₁ u₂ p) (x := 0)
    (σ := ![2, 1, 3, 4]) (quartetTree_quartetCF_all .pendantA s u₂
      ![p 2, p 1 + u₁, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 1 0 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 1 2 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 1 3 0 2 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem fiveTaxonTree_induced_edgeU₂_ABCD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .edgeU₂ s u₁ u₂ p) (x := 4)
    (σ := ![3, 2, 0, 1]) (quartetTree_quartetCF_all .pendantA (p 3 + u₂ - s) u₁
      ![p 3 + u₂, p 2, p 0, p 1])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem fiveTaxonTree_induced_edgeU₂_ABCE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .edgeU₂ s u₁ u₂ p) (x := 3)
    (σ := ![4, 2, 0, 1]) (quartetTree_quartetCF_all .pendantA (p 4 + u₂ - s) u₁
      ![p 4 + u₂, p 2, p 0, p 1])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem fiveTaxonTree_induced_edgeU₂_ABDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .edgeU₂ s u₁ u₂ p) (x := 2)
    (σ := ![0, 1, 3, 4]) (quartetTree_quartetCF_all .internal (s + u₁) (u₁ + u₂)
      ![p 0, p 1, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem fiveTaxonTree_induced_edgeU₂_ACDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .edgeU₂ s u₁ u₂ p) (x := 1)
    (σ := ![0, 2, 3, 4]) (quartetTree_quartetCF_all .internal s u₂
      ![p 0 + u₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_edgeU₂_BCDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .edgeU₂ s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .edgeU₂ s u₁ u₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .internal s u₂
      ![p 1 + u₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantD_ABCD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantD s u₁ u₂ p) (x := 4)
    (σ := ![3, 2, 0, 1]) (quartetTree_quartetCF_all .pendantA s u₁
      ![p 3 + u₂, p 2, p 0, p 1])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantD_ABCE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantD s u₁ u₂ p) (x := 3)
    (σ := ![4, 2, 0, 1]) (quartetTree_quartetCF_all .pendantA (p 4) u₁
      ![p 4 + u₂, p 2, p 0, p 1])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantD_ABDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantD s u₁ u₂ p) (x := 2)
    (σ := ![3, 4, 0, 1]) (quartetTree_quartetCF_all .pendantA s (u₁ + u₂)
      ![p 3, p 4, p 0, p 1])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem fiveTaxonTree_induced_pendantD_ACDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantD s u₁ u₂ p) (x := 1)
    (σ := ![3, 4, 0, 2]) (quartetTree_quartetCF_all .pendantA s u₂
      ![p 3, p 4, p 0 + u₁, p 2])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantD_BCDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantD s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantD s u₁ u₂ p) (x := 0)
    (σ := ![3, 4, 1, 2]) (quartetTree_quartetCF_all .pendantA s u₂
      ![p 3, p 4, p 1 + u₁, p 2])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantE_ABCD (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantE s u₁ u₂ p) (x := 4)
    (σ := ![3, 2, 0, 1]) (quartetTree_quartetCF_all .pendantA (p 3) u₁
      ![p 3 + u₂, p 2, p 0, p 1])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantE_ABCE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-u₁) ∧
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-u₁) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantE s u₁ u₂ p) (x := 3)
    (σ := ![4, 2, 0, 1]) (quartetTree_quartetCF_all .pendantA s u₁
      ![p 4 + u₂, p 2, p 0, p 1])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantE_ABDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-u₁ - u₂) ∧
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-u₁ - u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantE s u₁ u₂ p) (x := 2)
    (σ := ![4, 3, 0, 1]) (quartetTree_quartetCF_all .pendantA s (u₁ + u₂)
      ![p 4, p 3, p 0, p 1])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem fiveTaxonTree_induced_pendantE_ACDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantE s u₁ u₂ p) (x := 1)
    (σ := ![4, 3, 0, 2]) (quartetTree_quartetCF_all .pendantA s u₂
      ![p 4, p 3, p 0 + u₁, p 2])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem fiveTaxonTree_induced_pendantE_BCDE (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-u₂) ∧
    (fiveTaxonTree .pendantE s u₁ u₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-u₂) := by
  have H := quartetCF_of_induced_cf3 (N := fiveTaxonTree .pendantE s u₁ u₂ p) (x := 0)
    (σ := ![4, 3, 1, 2]) (quartetTree_quartetCF_all .pendantA s u₂
      ![p 4, p 3, p 1 + u₁, p 2])
    (by decide) (by decide) (by simp only [fiveTaxonTree]; induced_eval)
    (by simp only [fiveTaxonTree]; induced_eval; leaves_nodup)
    (by simp only [fiveTaxonTree, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

/-- **Table S2** (`snaq:net5taxa`; S1 Text, §2.1): the 15 quartet CFs of the 5-taxon tree, for every
placement of the root (the second block of Table S2 is `ABCE`). Each CF is that of the quartet tree
induced on its four taxa. -/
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
  cases r with
  | pendantA =>
    obtain ⟨a₁, a₂, a₃⟩ := fiveTaxonTree_induced_pendantA_ABCD s u₁ u₂ p
    obtain ⟨b₁, b₂, b₃⟩ := fiveTaxonTree_induced_pendantA_ABCE s u₁ u₂ p
    obtain ⟨c₁, c₂, c₃⟩ := fiveTaxonTree_induced_pendantA_ABDE s u₁ u₂ p
    obtain ⟨d₁, d₂, d₃⟩ := fiveTaxonTree_induced_pendantA_ACDE s u₁ u₂ p
    obtain ⟨e₁, e₂, e₃⟩ := fiveTaxonTree_induced_pendantA_BCDE s u₁ u₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | pendantB =>
    obtain ⟨a₁, a₂, a₃⟩ := fiveTaxonTree_induced_pendantB_ABCD s u₁ u₂ p
    obtain ⟨b₁, b₂, b₃⟩ := fiveTaxonTree_induced_pendantB_ABCE s u₁ u₂ p
    obtain ⟨c₁, c₂, c₃⟩ := fiveTaxonTree_induced_pendantB_ABDE s u₁ u₂ p
    obtain ⟨d₁, d₂, d₃⟩ := fiveTaxonTree_induced_pendantB_ACDE s u₁ u₂ p
    obtain ⟨e₁, e₂, e₃⟩ := fiveTaxonTree_induced_pendantB_BCDE s u₁ u₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | edgeU₁ =>
    obtain ⟨a₁, a₂, a₃⟩ := fiveTaxonTree_induced_edgeU₁_ABCD s u₁ u₂ p
    obtain ⟨b₁, b₂, b₃⟩ := fiveTaxonTree_induced_edgeU₁_ABCE s u₁ u₂ p
    obtain ⟨c₁, c₂, c₃⟩ := fiveTaxonTree_induced_edgeU₁_ABDE s u₁ u₂ p
    obtain ⟨d₁, d₂, d₃⟩ := fiveTaxonTree_induced_edgeU₁_ACDE s u₁ u₂ p
    obtain ⟨e₁, e₂, e₃⟩ := fiveTaxonTree_induced_edgeU₁_BCDE s u₁ u₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | pendantC =>
    obtain ⟨a₁, a₂, a₃⟩ := fiveTaxonTree_induced_pendantC_ABCD s u₁ u₂ p
    obtain ⟨b₁, b₂, b₃⟩ := fiveTaxonTree_induced_pendantC_ABCE s u₁ u₂ p
    obtain ⟨c₁, c₂, c₃⟩ := fiveTaxonTree_induced_pendantC_ABDE s u₁ u₂ p
    obtain ⟨d₁, d₂, d₃⟩ := fiveTaxonTree_induced_pendantC_ACDE s u₁ u₂ p
    obtain ⟨e₁, e₂, e₃⟩ := fiveTaxonTree_induced_pendantC_BCDE s u₁ u₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | edgeU₂ =>
    obtain ⟨a₁, a₂, a₃⟩ := fiveTaxonTree_induced_edgeU₂_ABCD s u₁ u₂ p
    obtain ⟨b₁, b₂, b₃⟩ := fiveTaxonTree_induced_edgeU₂_ABCE s u₁ u₂ p
    obtain ⟨c₁, c₂, c₃⟩ := fiveTaxonTree_induced_edgeU₂_ABDE s u₁ u₂ p
    obtain ⟨d₁, d₂, d₃⟩ := fiveTaxonTree_induced_edgeU₂_ACDE s u₁ u₂ p
    obtain ⟨e₁, e₂, e₃⟩ := fiveTaxonTree_induced_edgeU₂_BCDE s u₁ u₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | pendantD =>
    obtain ⟨a₁, a₂, a₃⟩ := fiveTaxonTree_induced_pendantD_ABCD s u₁ u₂ p
    obtain ⟨b₁, b₂, b₃⟩ := fiveTaxonTree_induced_pendantD_ABCE s u₁ u₂ p
    obtain ⟨c₁, c₂, c₃⟩ := fiveTaxonTree_induced_pendantD_ABDE s u₁ u₂ p
    obtain ⟨d₁, d₂, d₃⟩ := fiveTaxonTree_induced_pendantD_ACDE s u₁ u₂ p
    obtain ⟨e₁, e₂, e₃⟩ := fiveTaxonTree_induced_pendantD_BCDE s u₁ u₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | pendantE =>
    obtain ⟨a₁, a₂, a₃⟩ := fiveTaxonTree_induced_pendantE_ABCD s u₁ u₂ p
    obtain ⟨b₁, b₂, b₃⟩ := fiveTaxonTree_induced_pendantE_ABCE s u₁ u₂ p
    obtain ⟨c₁, c₂, c₃⟩ := fiveTaxonTree_induced_pendantE_ABDE s u₁ u₂ p
    obtain ⟨d₁, d₂, d₃⟩ := fiveTaxonTree_induced_pendantE_ACDE s u₁ u₂ p
    obtain ⟨e₁, e₂, e₃⟩ := fiveTaxonTree_induced_pendantE_BCDE s u₁ u₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩

/-! ### The direct computation -/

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

/-- **Table S2, by the direct computation.** The quartet CFs of `fiveTaxonTree_quartetCF`, by the
direct computation of the expected score of the four lineages
(`External.AllmanDegnanRhodes2011.cf_prove`). This argument is simpler than the paper's and is
recorded in the report's list of simpler proofs; it is not the paper's argument, which reads the CFs
of each 4-taxon set off the 4-taxon network induced on it. -/
theorem fiveTaxonTree_quartetCF_direct (r : RootTree5) (s u₁ u₂ : ℝ) (p : Fin 5 → ℝ) :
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
