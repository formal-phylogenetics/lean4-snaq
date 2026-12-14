module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model
public import Snaq.Quartets.Induced
public import Snaq.Quartets.Network2
public import Snaq.Quartets.Network3
public import Snaq.Quartets.QuartetTree

/-! # The good diamond of Fig. 4 on five taxa

The quartet CFs of `Snaq.goodDiamond5` on the 4-taxon sets `ABCD`, `ACDE` and `BCDE`, for every
placement of the root, by the argument of S1 Text, §2.1: the CFs of four taxa are those of the
4-taxon network induced on them (`Snaq.quartetCF_of_induced_cf3`). Removing `E` leaves the 4-cycle
whose hybrid node is the parent of `A`, Network 3 relabelled (`Snaq.network3_quartetCF`). Removing
`B` suppresses a parent of the hybrid node and leaves a 3-cycle above `A` with `C` on its minor
side and the cherry `DE` on its major side, Network 2 relabelled (`Snaq.network2_quartetCF`).
Removing `A` leaves the hybrid node with nothing below: the induced network is the quartet tree
`BC|DE` with internal edge `t₂ + t₃` (`Snaq.quartetTree_quartetCF_all`).

`goodDiamond5_quartetCF_direct` gives the same CFs by the direct computation of the expected score
of the four lineages (`External.AllmanDegnanRhodes2011.cf_prove`), a simpler argument that is not
the paper's. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

/-! ### The networks induced on the 4-taxon sets -/

private theorem goodDiamond5_induced_pendantB_ABCD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 1, 0, 3]) (network3_quartetCF .pendantB s γ t₂ t₁ ℓ₂ ℓ₁
      ![p 2, p 1, p 0, p 3 + t₃])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 1 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 2 0 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring

private theorem goodDiamond5_induced_pendantB_ACDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 2, 0]) (network2_quartetCF .minor ℓ₁ γ t₃ t₂ ℓ₂ (t₁ + ℓ₁)
      ![p 3, p 4, p 2, p 0])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_pendantB_BCDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) ∧
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA s (t₂ + t₃)
      ![p 1 + t₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_edgeT₁_ABCD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 1, 0, 3]) (network3_quartetCF .edgeB (t₁ - s) γ t₂ t₁ ℓ₂ ℓ₁
      ![p 2, p 1, p 0, p 3 + t₃])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 1 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 2 0 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring

private theorem goodDiamond5_induced_edgeT₁_ACDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 2, 0]) (network2_quartetCF .minor (s + ℓ₁) γ t₃ t₂ ℓ₂ (t₁ + ℓ₁)
      ![p 3, p 4, p 2, p 0])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_edgeT₁_BCDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) ∧
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 1 + s) (t₂ + t₃)
      ![p 1 + t₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_pendantC_ABCD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 1, 0, 3]) (network3_quartetCF .pendantA s γ t₂ t₁ ℓ₂ ℓ₁
      ![p 2, p 1, p 0, p 3 + t₃])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 1 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 2 0 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring

private theorem goodDiamond5_induced_pendantC_ACDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 2, 0]) (network2_quartetCF .pendantC s γ t₃ t₂ ℓ₂ (t₁ + ℓ₁)
      ![p 3, p 4, p 2, p 0])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_pendantC_BCDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) ∧
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![2, 1, 3, 4]) (quartetTree_quartetCF_all .pendantA s (t₂ + t₃)
      ![p 2, p 1 + t₁, p 3, p 4])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 1 0 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 1 2 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_edgeT₂_ABCD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 1, 0, 3]) (network3_quartetCF .internal s γ t₂ t₁ ℓ₂ ℓ₁
      ![p 2, p 1, p 0, p 3 + t₃])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 1 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 2 0 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring

private theorem goodDiamond5_induced_edgeT₂_ACDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 2, 0]) (network2_quartetCF .cycleEdge (t₂ - s) γ t₃ t₂ ℓ₂ (t₁ + ℓ₁)
      ![p 3, p 4, p 2, p 0])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_edgeT₂_BCDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) ∧
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .internal s (t₂ + t₃)
      ![p 1 + t₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_edgeT₃_ABCD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 1, 0, 3]) (network3_quartetCF .pendantD (p 3 + t₃ - s) γ t₂ t₁ ℓ₂ ℓ₁
      ![p 2, p 1, p 0, p 3 + t₃])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 1 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 2 0 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring

private theorem goodDiamond5_induced_edgeT₃_ACDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 2, 0]) (network2_quartetCF .internal (t₃ - s) γ t₃ t₂ ℓ₂ (t₁ + ℓ₁)
      ![p 3, p 4, p 2, p 0])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_edgeT₃_BCDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) ∧
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .internal (s + t₂) (t₂ + t₃)
      ![p 1 + t₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_pendantD_ABCD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 1, 0, 3]) (network3_quartetCF .pendantD s γ t₂ t₁ ℓ₂ ℓ₁
      ![p 2, p 1, p 0, p 3 + t₃])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 1 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 2 0 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring

private theorem goodDiamond5_induced_pendantD_ACDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 2, 0]) (network2_quartetCF .pendantA s γ t₃ t₂ ℓ₂ (t₁ + ℓ₁)
      ![p 3, p 4, p 2, p 0])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_pendantD_BCDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) ∧
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![3, 4, 1, 2]) (quartetTree_quartetCF_all .pendantA s (t₂ + t₃)
      ![p 3, p 4, p 1 + t₁, p 2])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_pendantE_ABCD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 1, 0, 3]) (network3_quartetCF .pendantD (p 3) γ t₂ t₁ ℓ₂ ℓ₁
      ![p 2, p 1, p 0, p 3 + t₃])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 1 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 2 0 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring

private theorem goodDiamond5_induced_pendantE_ACDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![4, 3, 2, 0]) (network2_quartetCF .pendantA s γ t₃ t₂ ℓ₂ (t₁ + ℓ₁)
      ![p 4, p 3, p 2, p 0])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_pendantE_BCDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) ∧
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![4, 3, 1, 2]) (quartetTree_quartetCF_all .pendantA s (t₂ + t₃)
      ![p 4, p 3, p 1 + t₁, p 2])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_hyb₁_ABCD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 1, 0, 3]) (network3_quartetCF .minor s γ t₂ t₁ ℓ₂ ℓ₁
      ![p 2, p 1, p 0, p 3 + t₃])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 1 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 2 0 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring

private theorem goodDiamond5_induced_hyb₁_ACDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 2, 0]) (network2_quartetCF .minor s γ t₃ t₂ ℓ₂ (t₁ + ℓ₁)
      ![p 3, p 4, p 2, p 0])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_hyb₁_BCDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) ∧
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 1) (t₂ + t₃)
      ![p 1 + t₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_hyb₂_ABCD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 1, 0, 3]) (network3_quartetCF .major s γ t₂ t₁ ℓ₂ ℓ₁
      ![p 2, p 1, p 0, p 3 + t₃])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 1 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 2 0 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring

private theorem goodDiamond5_induced_hyb₂_ACDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 2, 0]) (network2_quartetCF .major s γ t₃ t₂ ℓ₂ (t₁ + ℓ₁)
      ![p 3, p 4, p 2, p 0])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem goodDiamond5_induced_hyb₂_BCDE (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) ∧
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  have H := quartetCF_of_induced_cf3 (N := goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .internal t₂ (t₂ + t₃)
      ![p 1 + t₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [goodDiamond5]; induced_eval)
    (by simp only [goodDiamond5]; induced_eval; leaves_nodup)
    (by simp only [goodDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

/-- **The good diamond of Fig. 4 on five taxa** (`snaq:direction`): the quartet CFs of the 4-taxon
sets `ABCD`, `ACDE` and `BCDE` that distinguish it from the bad diamond I, for every placement of
the root. Each CF is that of the 4-taxon network induced on its four taxa: Network 3 on `ABCD`,
Network 2 on `ACDE`, the quartet tree on `BCDE`. -/
theorem goodDiamond5_quartetCF (r : RootGood5) (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  cases r with
  | pendantB =>
    obtain ⟨a₁, a₂, a₃⟩ := goodDiamond5_induced_pendantB_ABCD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂⟩ := goodDiamond5_induced_pendantB_ACDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂⟩ := goodDiamond5_induced_pendantB_BCDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, c₁, c₂⟩
  | edgeT₁ =>
    obtain ⟨a₁, a₂, a₃⟩ := goodDiamond5_induced_edgeT₁_ABCD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂⟩ := goodDiamond5_induced_edgeT₁_ACDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂⟩ := goodDiamond5_induced_edgeT₁_BCDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, c₁, c₂⟩
  | pendantC =>
    obtain ⟨a₁, a₂, a₃⟩ := goodDiamond5_induced_pendantC_ABCD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂⟩ := goodDiamond5_induced_pendantC_ACDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂⟩ := goodDiamond5_induced_pendantC_BCDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, c₁, c₂⟩
  | edgeT₂ =>
    obtain ⟨a₁, a₂, a₃⟩ := goodDiamond5_induced_edgeT₂_ABCD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂⟩ := goodDiamond5_induced_edgeT₂_ACDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂⟩ := goodDiamond5_induced_edgeT₂_BCDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, c₁, c₂⟩
  | edgeT₃ =>
    obtain ⟨a₁, a₂, a₃⟩ := goodDiamond5_induced_edgeT₃_ABCD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂⟩ := goodDiamond5_induced_edgeT₃_ACDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂⟩ := goodDiamond5_induced_edgeT₃_BCDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, c₁, c₂⟩
  | pendantD =>
    obtain ⟨a₁, a₂, a₃⟩ := goodDiamond5_induced_pendantD_ABCD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂⟩ := goodDiamond5_induced_pendantD_ACDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂⟩ := goodDiamond5_induced_pendantD_BCDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, c₁, c₂⟩
  | pendantE =>
    obtain ⟨a₁, a₂, a₃⟩ := goodDiamond5_induced_pendantE_ABCD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂⟩ := goodDiamond5_induced_pendantE_ACDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂⟩ := goodDiamond5_induced_pendantE_BCDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, c₁, c₂⟩
  | hyb₁ =>
    obtain ⟨a₁, a₂, a₃⟩ := goodDiamond5_induced_hyb₁_ABCD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂⟩ := goodDiamond5_induced_hyb₁_ACDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂⟩ := goodDiamond5_induced_hyb₁_BCDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, c₁, c₂⟩
  | hyb₂ =>
    obtain ⟨a₁, a₂, a₃⟩ := goodDiamond5_induced_hyb₂_ABCD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂⟩ := goodDiamond5_induced_hyb₂_ACDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂⟩ := goodDiamond5_induced_hyb₂_BCDE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, c₁, c₂⟩

/-! ### The direct computation -/

private theorem goodDiamond5_pendantB_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantB_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantB_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantB_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantB_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantB_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantB_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₁_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantC_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₂_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_edgeT₃_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .edgeT₃ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantD_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_pendantE_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .pendantE s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₁_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₁ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_ABCD_AB (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_ABCD_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_ABCD_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_ACDE_AC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_ACDE_AD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_BCDE_BC (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem goodDiamond5_hyb₂_BCDE_BD (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 .hyb₂ s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  simp only [Net.quartetCF_toPhylo, goodDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **The good diamond on five taxa, by the direct computation.** The quartet CFs of
`goodDiamond5_quartetCF`, by the direct computation of the expected score of the four lineages
(`External.AllmanDegnanRhodes2011.cf_prove`). This argument is simpler than the paper's and is
recorded in the report's list of simpler proofs; it is not the paper's argument, which reads the CFs
of each 4-taxon set off the 4-taxon network induced on it. -/
theorem goodDiamond5_quartetCF_direct (r : RootGood5) (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      γ * (1 - 2 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      γ * (1 / 3 * Real.exp (-t₁)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      γ * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 - 2 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      γ * (1 / 3 * Real.exp (-t₂ - t₃)) + (1 - γ) * (1 / 3 * Real.exp (-t₃)) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂ - t₃) ∧
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂ - t₃) := by
  cases r
  · exact ⟨goodDiamond5_pendantB_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantB_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantB_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantB_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantB_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantB_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantB_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_edgeT₁_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₁_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₁_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₁_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₁_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₁_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₁_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_pendantC_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantC_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantC_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantC_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantC_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantC_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantC_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_edgeT₂_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₂_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₂_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₂_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₂_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₂_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₂_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_edgeT₃_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₃_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₃_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₃_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₃_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₃_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_edgeT₃_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_pendantD_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantD_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantD_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantD_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantD_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantD_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantD_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_pendantE_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantE_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantE_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantE_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantE_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantE_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_pendantE_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_hyb₁_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₁_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₁_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₁_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₁_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₁_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₁_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩
  · exact ⟨goodDiamond5_hyb₂_ABCD_AB s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₂_ABCD_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₂_ABCD_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₂_ACDE_AC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₂_ACDE_AD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₂_BCDE_BC s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p, goodDiamond5_hyb₂_BCDE_BD s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p⟩

end Snaq
