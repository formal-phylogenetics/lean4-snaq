module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model
public import Snaq.Quartets.Induced
public import Snaq.Quartets.Network2
public import Snaq.Quartets.Network5
public import Snaq.Quartets.QuartetTree

/-! # A 5-taxon network with a 3-cycle

The quartet CFs of `Snaq.threeCycle5`, for every placement of the root, by the argument of S1 Text,
§2.1: the CFs of four taxa are those of the 4-taxon network induced on them
(`Snaq.quartetCF_of_induced_cf3`). Removing `C`, `D` or `E` leaves a 3-cycle above `A` with `B` on
its minor side and a cherry on its major side, Network 2 relabelled (`Snaq.network2_quartetCF`).
Removing `B` suppresses the minor parent of the hybrid node and leaves a 2-cycle on the pendant edge
of `A`, Network 5 relabelled (`Snaq.network5_quartetCF`). Removing `A` leaves the hybrid node with
nothing below: the induced network is the quartet tree `BC|DE` with internal edge `t₂`
(`Snaq.quartetTree_quartetCF_all`).

With `X = 1 - γ + γe^{-t₀}`, the probability that the lineages of `A` and `B` reach the node `v`
without coalescing, the CFs are those of `fiveTaxonTree` with `e^{-u₁} = e^{-t₁} X` and `u₂ = t₂`.

`threeCycle5_quartetCF_direct` gives the same CFs by the direct computation of the expected score
of the four lineages (`External.AllmanDegnanRhodes2011.cf_prove`), a simpler argument that is not
the paper's. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

/-! ### The networks induced on the 4-taxon sets -/

private theorem threeCycle5_induced_edgeT₀_ABCD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 3, 1, 0]) (network2_quartetCF .cycleEdge (t₀ - s) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 2, p 3 + t₂, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_edgeT₀_ABCE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![2, 4, 1, 0]) (network2_quartetCF .cycleEdge (t₀ - s) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 2, p 4 + t₂, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_edgeT₀_ABDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 1, 0]) (network2_quartetCF .cycleEdge (t₀ - s) γ (t₁ + t₂) t₀ ℓ₁ ℓ₂
      ![p 3, p 4, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_edgeT₀_ACDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 0, 2]) (network5_quartetCF .hyb₁ (s + ℓ₂) γ t₂ t₁ (p 0) (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, 0, p 2])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network5]; induced_eval; net_eq)
    (by simp only [network5, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_edgeT₀_BCDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 1 + s) t₂
      ![p 1 + t₀ + t₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_pendantB_ABCD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 3, 1, 0]) (network2_quartetCF .pendantC s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 2, p 3 + t₂, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_pendantB_ABCE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![2, 4, 1, 0]) (network2_quartetCF .pendantC s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 2, p 4 + t₂, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_pendantB_ABDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 1, 0]) (network2_quartetCF .pendantC s γ (t₁ + t₂) t₀ ℓ₁ ℓ₂
      ![p 3, p 4, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_pendantB_ACDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 0, 2]) (network5_quartetCF .hyb₁ ℓ₂ γ t₂ t₁ (p 0) (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, 0, p 2])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network5]; induced_eval; net_eq)
    (by simp only [network5, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_pendantB_BCDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA s t₂
      ![p 1 + t₀ + t₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_edgeT₁_ABCD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 3, 1, 0]) (network2_quartetCF .internal (t₁ - s) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 2, p 3 + t₂, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_edgeT₁_ABCE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![2, 4, 1, 0]) (network2_quartetCF .internal (t₁ - s) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 2, p 4 + t₂, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_edgeT₁_ABDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 1, 0]) (network2_quartetCF .internal (t₁ + t₂ - s) γ (t₁ + t₂) t₀ ℓ₁ ℓ₂
      ![p 3, p 4, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_edgeT₁_ACDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 0, 2]) (network5_quartetCF .edgeC (t₁ - s) γ t₂ t₁ (p 0) (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, 0, p 2])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network5]; induced_eval; net_eq)
    (by simp only [network5, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_edgeT₁_BCDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 1 + s + t₀) t₂
      ![p 1 + t₀ + t₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_pendantC_ABCD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 3, 1, 0]) (network2_quartetCF .pendantA s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 2, p 3 + t₂, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_pendantC_ABCE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![2, 4, 1, 0]) (network2_quartetCF .pendantA s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 2, p 4 + t₂, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_pendantC_ABDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 1, 0]) (network2_quartetCF .internal t₂ γ (t₁ + t₂) t₀ ℓ₁ ℓ₂
      ![p 3, p 4, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_pendantC_ACDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 0, 2]) (network5_quartetCF .pendantD s γ t₂ t₁ (p 0) (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, 0, p 2])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network5]; induced_eval; net_eq)
    (by simp only [network5, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_pendantC_BCDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![2, 1, 3, 4]) (quartetTree_quartetCF_all .pendantA s t₂
      ![p 2, p 1 + t₀ + t₁, p 3, p 4])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 1 0 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 1 2 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 1 3 0 2 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem threeCycle5_induced_edgeT₂_ABCD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![3, 2, 1, 0]) (network2_quartetCF .pendantA (p 3 + t₂ - s) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 3 + t₂, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_edgeT₂_ABCE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![4, 2, 1, 0]) (network2_quartetCF .pendantA (p 4 + t₂ - s) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 4 + t₂, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_edgeT₂_ABDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 1, 0]) (network2_quartetCF .internal (t₂ - s) γ (t₁ + t₂) t₀ ℓ₁ ℓ₂
      ![p 3, p 4, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_edgeT₂_ACDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 0, 2]) (network5_quartetCF .internal (t₂ - s) γ t₂ t₁ (p 0) (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, 0, p 2])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network5]; induced_eval; net_eq)
    (by simp only [network5, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_edgeT₂_BCDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![2, 1, 3, 4]) (quartetTree_quartetCF_all .internal s t₂
      ![p 2, p 1 + t₀ + t₁, p 3, p 4])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 1 0 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 1 2 0 3 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 1 3 0 2 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem threeCycle5_induced_pendantD_ABCD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![3, 2, 1, 0]) (network2_quartetCF .pendantA s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 3 + t₂, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_pendantD_ABCE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![4, 2, 1, 0]) (network2_quartetCF .pendantA (p 4) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 4 + t₂, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_pendantD_ABDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 1, 0]) (network2_quartetCF .pendantA s γ (t₁ + t₂) t₀ ℓ₁ ℓ₂
      ![p 3, p 4, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_pendantD_ACDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 0, 2]) (network5_quartetCF .pendantA s γ t₂ t₁ (p 0) (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, 0, p 2])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network5]; induced_eval; net_eq)
    (by simp only [network5, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_pendantD_BCDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![3, 4, 2, 1]) (quartetTree_quartetCF_all .pendantA s t₂
      ![p 3, p 4, p 2, p 1 + t₀ + t₁])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem threeCycle5_induced_pendantE_ABCD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![3, 2, 1, 0]) (network2_quartetCF .pendantA (p 3) γ t₁ t₀ ℓ₁ ℓ₂
      ![p 3 + t₂, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_pendantE_ABCE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![4, 2, 1, 0]) (network2_quartetCF .pendantA s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 4 + t₂, p 2, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_pendantE_ABDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![4, 3, 1, 0]) (network2_quartetCF .pendantA s γ (t₁ + t₂) t₀ ℓ₁ ℓ₂
      ![p 4, p 3, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_pendantE_ACDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![4, 3, 0, 2]) (network5_quartetCF .pendantA s γ t₂ t₁ (p 0) (t₀ + ℓ₂) ℓ₁
      ![p 4, p 3, 0, p 2])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network5]; induced_eval; net_eq)
    (by simp only [network5, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]

private theorem threeCycle5_induced_pendantE_BCDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![4, 3, 2, 1]) (quartetTree_quartetCF_all .pendantA s t₂
      ![p 4, p 3, p 2, p 1 + t₀ + t₁])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 3 2 1 0 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 3 1 2 0 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 3 0 2 1 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_major_ABCD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 3, 1, 0]) (network2_quartetCF .major s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 2, p 3 + t₂, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_major_ABCE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![2, 4, 1, 0]) (network2_quartetCF .major s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 2, p 4 + t₂, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_major_ABDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 1, 0]) (network2_quartetCF .major s γ (t₁ + t₂) t₀ ℓ₁ ℓ₂
      ![p 3, p 4, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_major_ACDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 0, 2]) (network5_quartetCF .hyb₂ s γ t₂ t₁ (p 0) (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, 0, p 2])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network5]; induced_eval; net_eq)
    (by simp only [network5, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_major_BCDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 1 + t₀) t₂
      ![p 1 + t₀ + t₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_minor_ABCD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 4)
    (σ := ![2, 3, 1, 0]) (network2_quartetCF .minor s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 2, p 3 + t₂, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_minor_ABCE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 3)
    (σ := ![2, 4, 1, 0]) (network2_quartetCF .minor s γ t₁ t₀ ℓ₁ ℓ₂
      ![p 2, p 4 + t₂, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_minor_ABDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 2)
    (σ := ![3, 4, 1, 0]) (network2_quartetCF .minor s γ (t₁ + t₂) t₀ ℓ₁ ℓ₂
      ![p 3, p 4, p 1, p 0])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network2]; induced_eval; net_eq)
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

private theorem threeCycle5_induced_minor_ACDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 1)
    (σ := ![3, 4, 0, 2]) (network5_quartetCF .hyb₁ s γ t₂ t₁ (p 0) (t₀ + ℓ₂) ℓ₁
      ![p 3, p 4, 0, p 2])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, network5]; induced_eval; net_eq)
    (by simp only [network5, Net.toPhylo, Side.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 2 3 0 1 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 2 0 3 1 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 2 1 3 0 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

private theorem threeCycle5_induced_minor_BCDE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  have H := quartetCF_of_induced_cf3 (N := threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p) (x := 0)
    (σ := ![1, 2, 3, 4]) (quartetTree_quartetCF_all .pendantA (p 1) t₂
      ![p 1 + t₀ + t₁, p 2, p 3, p 4])
    (by decide) (by decide) (by simp only [threeCycle5]; induced_eval)
    (by simp only [threeCycle5]; induced_eval; leaves_nodup)
    (by simp only [threeCycle5, quartetTree]; induced_eval; net_eq)
    (by simp only [quartetTree, Net.toPhylo]; leaves_nodup)
  refine ⟨?_, ?_, ?_⟩
  · refine (H 0 1 2 3 (by decide)).trans ?_
    rw [cf3_left (by decide)]
  · refine (H 0 2 1 3 (by decide)).trans ?_
    rw [cf3_mid (by decide) (by decide)]
  · refine (H 0 3 1 2 (by decide)).trans ?_
    rw [cf3_right (by decide) (by decide)]

/-- **The quartet CFs of `threeCycle5`** (finding on `snaq:id5all`), for every placement of the
root, with `X = 1 - γ + γe^{-t₀}`: on `ABCD`, `ABCE` and `ABDE`, those of a tree whose internal path
between the cherry `AB` and the other two taxa has `e^{-t}` multiplied by `X`; on `ACDE` and `BCDE`,
those of the tree `(A, C, (D, E))` with internal edge `t₂`. Each CF is that of the 4-taxon network
induced on its four taxa: Network 2 on `ABCD`, `ABCE` and `ABDE`, Network 5 on `ACDE`, the quartet
tree on `BCDE`. -/
theorem threeCycle5_quartetCF (r : RootCycle5) (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  cases r with
  | edgeT₀ =>
    obtain ⟨a₁, a₂, a₃⟩ := threeCycle5_induced_edgeT₀_ABCD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := threeCycle5_induced_edgeT₀_ABCE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := threeCycle5_induced_edgeT₀_ABDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := threeCycle5_induced_edgeT₀_ACDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := threeCycle5_induced_edgeT₀_BCDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | pendantB =>
    obtain ⟨a₁, a₂, a₃⟩ := threeCycle5_induced_pendantB_ABCD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := threeCycle5_induced_pendantB_ABCE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := threeCycle5_induced_pendantB_ABDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := threeCycle5_induced_pendantB_ACDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := threeCycle5_induced_pendantB_BCDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | edgeT₁ =>
    obtain ⟨a₁, a₂, a₃⟩ := threeCycle5_induced_edgeT₁_ABCD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := threeCycle5_induced_edgeT₁_ABCE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := threeCycle5_induced_edgeT₁_ABDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := threeCycle5_induced_edgeT₁_ACDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := threeCycle5_induced_edgeT₁_BCDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | pendantC =>
    obtain ⟨a₁, a₂, a₃⟩ := threeCycle5_induced_pendantC_ABCD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := threeCycle5_induced_pendantC_ABCE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := threeCycle5_induced_pendantC_ABDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := threeCycle5_induced_pendantC_ACDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := threeCycle5_induced_pendantC_BCDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | edgeT₂ =>
    obtain ⟨a₁, a₂, a₃⟩ := threeCycle5_induced_edgeT₂_ABCD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := threeCycle5_induced_edgeT₂_ABCE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := threeCycle5_induced_edgeT₂_ABDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := threeCycle5_induced_edgeT₂_ACDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := threeCycle5_induced_edgeT₂_BCDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | pendantD =>
    obtain ⟨a₁, a₂, a₃⟩ := threeCycle5_induced_pendantD_ABCD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := threeCycle5_induced_pendantD_ABCE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := threeCycle5_induced_pendantD_ABDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := threeCycle5_induced_pendantD_ACDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := threeCycle5_induced_pendantD_BCDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | pendantE =>
    obtain ⟨a₁, a₂, a₃⟩ := threeCycle5_induced_pendantE_ABCD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := threeCycle5_induced_pendantE_ABCE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := threeCycle5_induced_pendantE_ABDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := threeCycle5_induced_pendantE_ACDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := threeCycle5_induced_pendantE_BCDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | major =>
    obtain ⟨a₁, a₂, a₃⟩ := threeCycle5_induced_major_ABCD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := threeCycle5_induced_major_ABCE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := threeCycle5_induced_major_ABDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := threeCycle5_induced_major_ACDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := threeCycle5_induced_major_BCDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩
  | minor =>
    obtain ⟨a₁, a₂, a₃⟩ := threeCycle5_induced_minor_ABCD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨b₁, b₂, b₃⟩ := threeCycle5_induced_minor_ABCE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨c₁, c₂, c₃⟩ := threeCycle5_induced_minor_ABDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨d₁, d₂, d₃⟩ := threeCycle5_induced_minor_ACDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    obtain ⟨e₁, e₂, e₃⟩ := threeCycle5_induced_minor_BCDE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p
    exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃⟩

/-! ### The direct computation -/

private theorem threeCycle5_edgeT₀_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₀_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₀ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantB_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₁_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₁ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantC_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_edgeT₂_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .edgeT₂ s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantD_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_pendantE_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .pendantE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_major_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .major s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABCD_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABCD_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABCD_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABCE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABCE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABCE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABDE_AB (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ABDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ACDE_AC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ACDE_AD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_ACDE_AE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_BCDE_BC (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_BCDE_BD (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem threeCycle5_minor_BCDE_BE (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 .minor s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  simp only [Net.quartetCF_toPhylo, threeCycle5, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **The quartet CFs of `threeCycle5`, by the direct computation.** The quartet CFs of
`threeCycle5_quartetCF`, by the direct computation of the expected score of the four lineages
(`External.AllmanDegnanRhodes2011.cf_prove`). This argument is simpler than the paper's and is
recorded in the report's list of simpler proofs; it is not the paper's argument, which reads the CFs
of each 4-taxon set off the 4-taxon network induced on it. -/
theorem threeCycle5_quartetCF_direct (r : RootCycle5) (s γ t₀ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 5 → ℝ) :
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 4 =
      1 - 2 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 4 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 2 =
      1 / 3 * Real.exp (-t₁) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 3 4 =
      1 - 2 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 4 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 1 3 =
      1 / 3 * Real.exp (-t₁ - t₂) * (1 - γ + γ * Real.exp (-t₀)) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 4 2 3 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 2 3 4 =
      1 - 2 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 3 2 4 =
      1 / 3 * Real.exp (-t₂) ∧
    (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 1 4 2 3 =
      1 / 3 * Real.exp (-t₂) := by
  cases r
  · exact ⟨threeCycle5_edgeT₀_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₀_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_pendantB_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantB_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_edgeT₁_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₁_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_pendantC_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantC_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_edgeT₂_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_edgeT₂_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_pendantD_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantD_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_pendantE_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_pendantE_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_major_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_major_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨threeCycle5_minor_ABCD_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABCD_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABCD_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABCE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABCE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABCE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABDE_AB s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ABDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ACDE_AC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ACDE_AD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_ACDE_AE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_BCDE_BC s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_BCDE_BD s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p, threeCycle5_minor_BCDE_BE s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p⟩

end Snaq
