module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model
public import Snaq.Quartets.Induced
public import Snaq.Quartets.Network2
public import Snaq.Quartets.Network3
public import Snaq.Quartets.QuartetTree

/-! # The 5-taxon network of S1 Text, §2.1 (Table S1)

The quartet CFs of `Snaq.badDiamond5`, for every placement of the root, by the argument of S1 Text,
§2.1: the CFs of four taxa are those of the 4-taxon network induced on them, given in §1.1
(`Snaq.quartetCF_of_induced_cf3`). Removing `D` or `E` leaves the 4-cycle whose hybrid node is the
parent of `B`, Network 3 relabelled (`Snaq.network3_quartetCF`). Removing `A` or `C` suppresses a
parent of the hybrid node and leaves a 3-cycle above `B` with the cherry `DE` on one side, Network 2
relabelled (`Snaq.network2_quartetCF`; with `γ` and `1 - γ` exchanged when `C` is removed). Removing
`B` leaves the hybrid node with nothing below: the induced network is the quartet tree `AC|DE` with
internal edge `t₁₁` (`Snaq.quartetTree_quartetCF_all`).

`badDiamond5_quartetCF_direct` gives the same CFs by the direct computation of the expected score
of the four lineages (`External.AllmanDegnanRhodes2011.cf_prove`), a simpler argument that is not
the paper's. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

/-! ### The networks induced on the 4-taxon sets -/

private theorem badDiamond5_induced_pendantA_ABCD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![3, 2, 1, 0]) (network3_quartetCF .pendantD s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 3 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_pendantA_ABCE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![4, 2, 1, 0]) (network3_quartetCF .pendantD s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 4 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_pendantA_ABDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 0, 1]) (network2_quartetCF .pendantC s (1 - γ) t₁₁ t₁ (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, p 0, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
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

private theorem badDiamond5_induced_pendantA_ACDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![0, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA s t₁₁
      ![p 0 + t₁, p 2 + t₀, p 3, p 4])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_pendantA_BCDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![3, 4, 2, 1]) (network2_quartetCF .major ℓ₁ γ t₁₁ t₀ (t₁ + ℓ₁) ℓ₂
      ![p 3, p 4, p 2, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem badDiamond5_induced_edgeT₁_ABCD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![3, 2, 1, 0]) (network3_quartetCF .internal (t₁ - s) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 3 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_edgeT₁_ABCE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![4, 2, 1, 0]) (network3_quartetCF .internal (t₁ - s) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 4 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_edgeT₁_ABDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 0, 1]) (network2_quartetCF .cycleEdge (t₁ - s) (1 - γ) t₁₁ t₁ (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, p 0, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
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

private theorem badDiamond5_induced_edgeT₁_ACDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![0, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 0 + s) t₁₁
      ![p 0 + t₁, p 2 + t₀, p 3, p 4])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_edgeT₁_BCDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![3, 4, 2, 1]) (network2_quartetCF .major (s + ℓ₁) γ t₁₁ t₀ (t₁ + ℓ₁) ℓ₂
      ![p 3, p 4, p 2, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem badDiamond5_induced_edgeT₀_ABCD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![3, 2, 1, 0]) (network3_quartetCF .edgeB s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 3 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_edgeT₀_ABCE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![4, 2, 1, 0]) (network3_quartetCF .edgeB s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 4 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_edgeT₀_ABDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 0, 1]) (network2_quartetCF .major (t₀ + ℓ₂ - s) (1 - γ) t₁₁ t₁ (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, p 0, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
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

private theorem badDiamond5_induced_edgeT₀_ACDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![2, 0, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 2 + t₀ - s) t₁₁
      ![p 2 + t₀, p 0 + t₁, p 3, p 4])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 1 0 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 1 2 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 1 3 0 2 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem badDiamond5_induced_edgeT₀_BCDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![3, 4, 2, 1]) (network2_quartetCF .cycleEdge s γ t₁₁ t₀ (t₁ + ℓ₁) ℓ₂
      ![p 3, p 4, p 2, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem badDiamond5_induced_pendantC_ABCD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![3, 2, 1, 0]) (network3_quartetCF .pendantB s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 3 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_pendantC_ABCE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![4, 2, 1, 0]) (network3_quartetCF .pendantB s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 4 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_pendantC_ABDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 0, 1]) (network2_quartetCF .major ℓ₂ (1 - γ) t₁₁ t₁ (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, p 0, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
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

private theorem badDiamond5_induced_pendantC_ACDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![2, 0, 3, 4]) (quartetTree_quartetCF_all .pendantA s t₁₁
      ![p 2 + t₀, p 0 + t₁, p 3, p 4])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 1 0 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 1 2 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 1 3 0 2 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem badDiamond5_induced_pendantC_BCDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![3, 4, 2, 1]) (network2_quartetCF .pendantC s γ t₁₁ t₀ (t₁ + ℓ₁) ℓ₂
      ![p 3, p 4, p 2, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem badDiamond5_induced_edgeT₁₁_ABCD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![3, 2, 1, 0]) (network3_quartetCF .pendantA (p 3 + t₁₁ - s) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 3 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_edgeT₁₁_ABCE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![4, 2, 1, 0]) (network3_quartetCF .pendantA (p 4 + t₁₁ - s) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 4 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_edgeT₁₁_ABDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 0, 1]) (network2_quartetCF .internal (t₁₁ - s) (1 - γ) t₁₁ t₁ (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, p 0, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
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

private theorem badDiamond5_induced_edgeT₁₁_ACDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![2, 0, 3, 4]) (quartetTree_quartetCF_all .internal s t₁₁
      ![p 2 + t₀, p 0 + t₁, p 3, p 4])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 1 0 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 1 2 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 1 3 0 2 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem badDiamond5_induced_edgeT₁₁_BCDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![3, 4, 2, 1]) (network2_quartetCF .internal (t₁₁ - s) γ t₁₁ t₀ (t₁ + ℓ₁) ℓ₂
      ![p 3, p 4, p 2, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem badDiamond5_induced_pendantD_ABCD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![3, 2, 1, 0]) (network3_quartetCF .pendantA s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 3 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_pendantD_ABCE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![4, 2, 1, 0]) (network3_quartetCF .pendantA (p 4) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 4 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_pendantD_ABDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 0, 1]) (network2_quartetCF .pendantA s (1 - γ) t₁₁ t₁ (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, p 0, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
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

private theorem badDiamond5_induced_pendantD_ACDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 2, 0]) (quartetTree_quartetCF_all .pendantA s t₁₁
      ![p 3, p 4, p 2 + t₀, p 0 + t₁])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem badDiamond5_induced_pendantD_BCDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![3, 4, 2, 1]) (network2_quartetCF .pendantA s γ t₁₁ t₀ (t₁ + ℓ₁) ℓ₂
      ![p 3, p 4, p 2, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem badDiamond5_induced_pendantE_ABCD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![3, 2, 1, 0]) (network3_quartetCF .pendantA (p 3) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 3 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_pendantE_ABCE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![4, 2, 1, 0]) (network3_quartetCF .pendantA s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 4 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_pendantE_ABDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![4, 3, 0, 1]) (network2_quartetCF .pendantA s (1 - γ) t₁₁ t₁ (t₀ + ℓ₂) ℓ₁
      ![p 4, p 3, p 0, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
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

private theorem badDiamond5_induced_pendantE_ACDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![4, 3, 2, 0]) (quartetTree_quartetCF_all .pendantA s t₁₁
      ![p 4, p 3, p 2 + t₀, p 0 + t₁])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_pendantE_BCDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![4, 3, 2, 1]) (network2_quartetCF .pendantA s γ t₁₁ t₀ (t₁ + ℓ₁) ℓ₂
      ![p 4, p 3, p 2, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring

private theorem badDiamond5_induced_major_ABCD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![3, 2, 1, 0]) (network3_quartetCF .major s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 3 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_major_ABCE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![4, 2, 1, 0]) (network3_quartetCF .major s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 4 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_major_ABDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 0, 1]) (network2_quartetCF .minor s (1 - γ) t₁₁ t₁ (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, p 0, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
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

private theorem badDiamond5_induced_major_ACDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![0, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 0) t₁₁
      ![p 0 + t₁, p 2 + t₀, p 3, p 4])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_major_BCDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![3, 4, 2, 1]) (network2_quartetCF .major s γ t₁₁ t₀ (t₁ + ℓ₁) ℓ₂
      ![p 3, p 4, p 2, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

private theorem badDiamond5_induced_minor_ABCD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![3, 2, 1, 0]) (network3_quartetCF .minor s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 3 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_minor_ABCE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![4, 2, 1, 0]) (network3_quartetCF .minor s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 4 + t₁₁, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network3]; induced_eval; net_eq)
    (by simp only [network3, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem badDiamond5_induced_minor_ABDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 0, 1]) (network2_quartetCF .major s (1 - γ) t₁₁ t₁ (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, p 0, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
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

private theorem badDiamond5_induced_minor_ACDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![2, 0, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 2) t₁₁
      ![p 2 + t₀, p 0 + t₁, p 3, p 4])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 1 0 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 1 2 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 1 3 0 2 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem badDiamond5_induced_minor_BCDE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  have H := quartetCF_of_induced_cf3 (N := badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![3, 4, 2, 1]) (network2_quartetCF .minor s γ t₁₁ t₀ (t₁ + ℓ₁) ℓ₂
      ![p 3, p 4, p 2, p 1])
    (by decide) (by decide) (by simp only [badDiamond5]; induced_eval)
    (by simp only [badDiamond5]; induced_eval; leaves_nodup)
    (by simp only [badDiamond5, network2]; induced_eval; net_eq)
    (by simp only [network2, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
    exp_ring
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
    exp_ring
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
    exp_ring

/-- **Table S1** (`snaq:net5taxa`; S1 Text, §2.1): the 15 quartet CFs of the 5-taxon network (the
bad diamond I), for every placement of the root, with the labels of the 4-taxon sets and quartets
corrected (the second block of Table S1 is `ABCE`, the third `ABDE` with the quartets `AB|DE`,
`AD|BE`, `AE|BD`, and the fifth has `BC|DE`, `BD|CE`, `BE|CD`). Each CF is that of the 4-taxon
network induced on its four taxa: Network 3 on `ABCD` and `ABCE`, Network 2 on `ABDE` and `BCDE`,
the quartet tree on `ACDE`. -/
theorem badDiamond5_quartetCF (r : RootBad5) (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  cases r with
  | pendantA =>
    obtain ⟨a₁, a₂, a₃⟩ := badDiamond5_induced_pendantA_ABCD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := badDiamond5_induced_pendantA_ABCE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := badDiamond5_induced_pendantA_ABDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := badDiamond5_induced_pendantA_ACDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := badDiamond5_induced_pendantA_BCDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | edgeT₁ =>
    obtain ⟨a₁, a₂, a₃⟩ := badDiamond5_induced_edgeT₁_ABCD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := badDiamond5_induced_edgeT₁_ABCE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := badDiamond5_induced_edgeT₁_ABDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := badDiamond5_induced_edgeT₁_ACDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := badDiamond5_induced_edgeT₁_BCDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | edgeT₀ =>
    obtain ⟨a₁, a₂, a₃⟩ := badDiamond5_induced_edgeT₀_ABCD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := badDiamond5_induced_edgeT₀_ABCE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := badDiamond5_induced_edgeT₀_ABDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := badDiamond5_induced_edgeT₀_ACDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := badDiamond5_induced_edgeT₀_BCDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | pendantC =>
    obtain ⟨a₁, a₂, a₃⟩ := badDiamond5_induced_pendantC_ABCD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := badDiamond5_induced_pendantC_ABCE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := badDiamond5_induced_pendantC_ABDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := badDiamond5_induced_pendantC_ACDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := badDiamond5_induced_pendantC_BCDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | edgeT₁₁ =>
    obtain ⟨a₁, a₂, a₃⟩ := badDiamond5_induced_edgeT₁₁_ABCD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := badDiamond5_induced_edgeT₁₁_ABCE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := badDiamond5_induced_edgeT₁₁_ABDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := badDiamond5_induced_edgeT₁₁_ACDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := badDiamond5_induced_edgeT₁₁_BCDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | pendantD =>
    obtain ⟨a₁, a₂, a₃⟩ := badDiamond5_induced_pendantD_ABCD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := badDiamond5_induced_pendantD_ABCE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := badDiamond5_induced_pendantD_ABDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := badDiamond5_induced_pendantD_ACDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := badDiamond5_induced_pendantD_BCDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | pendantE =>
    obtain ⟨a₁, a₂, a₃⟩ := badDiamond5_induced_pendantE_ABCD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := badDiamond5_induced_pendantE_ABCE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := badDiamond5_induced_pendantE_ABDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := badDiamond5_induced_pendantE_ACDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := badDiamond5_induced_pendantE_BCDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | major =>
    obtain ⟨a₁, a₂, a₃⟩ := badDiamond5_induced_major_ABCD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := badDiamond5_induced_major_ABCE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := badDiamond5_induced_major_ABDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := badDiamond5_induced_major_ACDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := badDiamond5_induced_major_BCDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | minor =>
    obtain ⟨a₁, a₂, a₃⟩ := badDiamond5_induced_minor_ABCD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := badDiamond5_induced_minor_ABCE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := badDiamond5_induced_minor_ABDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := badDiamond5_induced_minor_ACDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := badDiamond5_induced_minor_BCDE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩

/-! ### The direct computation -/

private theorem badDiamond5_pendantA_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantA_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantA s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₀_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₀ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantC_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_edgeT₁₁_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .edgeT₁₁ s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantD_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_pendantE_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .pendantE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_major_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .major s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABCD_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABCD_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABCD_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABCE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABCE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABCE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABDE_AB (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ABDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ACDE_AC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ACDE_AD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_ACDE_AE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_BCDE_BC (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_BCDE_BD (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem badDiamond5_minor_BCDE_BE (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 .minor s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  simp only [Net.quartetCF_toPhylo, badDiamond5, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **Table S1, by the direct computation.** The quartet CFs of `badDiamond5_quartetCF`, by the
direct computation of the expected score of the four lineages
(`External.AllmanDegnanRhodes2011.cf_prove`). This argument is simpler than the paper's and is
recorded in the report's list of simpler proofs; it is not the paper's argument, which reads the CFs
of each 4-taxon set off the 4-taxon network induced on it. -/
theorem badDiamond5_quartetCF_direct (r : RootBad5) (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁ - t₁₁)) + γ * (1 / 3 * Real.exp (-t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₁₁) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁₁)) + γ * (1 - 2 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) ∧
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      (1 - γ) * (1 / 3 * Real.exp (-t₁₁)) + γ * (1 / 3 * Real.exp (-t₀ - t₁₁)) := by
  cases r
  · exact ⟨badDiamond5_pendantA_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantA_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_edgeT₁_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_edgeT₀_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₀_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_pendantC_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantC_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_edgeT₁₁_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_edgeT₁₁_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_pendantD_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantD_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_pendantE_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_pendantE_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_major_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_major_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩
  · exact ⟨badDiamond5_minor_ABCD_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABCD_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABCD_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABCE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABCE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABCE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABDE_AB s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ABDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ACDE_AC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ACDE_AD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_ACDE_AE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_BCDE_BC s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_BCDE_BD s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p, badDiamond5_minor_BCDE_BE s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p⟩

end Snaq
