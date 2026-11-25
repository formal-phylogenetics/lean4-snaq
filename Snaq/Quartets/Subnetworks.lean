module

public import Snaq.Quartets.Network1
public import Snaq.Quartets.Network2
public import Snaq.Quartets.Network3
public import Snaq.Quartets.Network4
public import Snaq.Quartets.QuartetTree

/-! # Subnetwork equivalence for quartet CFs (S1 Text, §1.2)

With `zᵢ = 1 - e^{-tᵢ}`, S1 Text replaces each cycle of a 4-taxon network by an edge of transformed
length `t̃₁` with the same quartet CFs ("type 1", Subnetworks 1, 2 and 4), or writes the CFs of the
4-cycle in the `zᵢ` ("type 2", Subnetwork 3):

* `subnetwork1`: `e^{-t̃₁} = 1 + γz₃ - γ²z₄ - γ²z₃ - (1-γ)²z₂` (Network 1);
* `subnetwork2`: `e^{-t̃₁} = 1 - γz₂` (Network 2);
* `subnetwork3`: `3CF_{AB|CD} = 1 + 2(1-γ)z₁ - γz₂`, `3CF_{AC|BD} = 1 - (1-γ)z₁ - γz₂`,
  `3CF_{AD|BC} = 1 + 2γz₂ - (1-γ)z₁` (Network 3);
* `subnetwork4`: `e^{-t̃₁} = e^{-t₂}[1 - γ²z₄ - (1-γ)²z₃]` (Network 4).

The equivalent network is the quartet tree `AB|CD` whose internal edge is the edge `t₁` lengthened
by `t̃₁`. The identities hold for all real lengths. For Networks 2 and 4, with lengths `≥ 0` and
`γ ∈ [0, 1]`, the internal edge `t₁ + t̃₁` is `≥ 0`, a tree (`network2_treelike`,
`network4_treelike`). For Network 1 it can be negative: `network1_not_treelike` gives parameters
for which no quartet tree of any topology has the CFs of Network 1, and `network1_treelike_iff`
says exactly when one does.

The formula of S1 Text for Subnetwork 3 has `1 - 2(1-γ)z₁ - γz₂` for `3CF_{AB|CD}` (the three would
not sum to `3`) and exchanges `CF_{AC|BD}` and `CF_{AD|BC}`, as for Network 3. -/

@[expose] public section

namespace Snaq

open Real

/-- **Subnetwork 1** (`snaq:sub1`; S1 Text, §1.2). If
`e^{-t̃₁} = 1 + γz₃ - γ²z₄ - γ²z₃ - (1-γ)²z₂` (`zᵢ = 1 - e^{-tᵢ}`), Network 1 and the quartet tree
`AB|CD` with internal edge `t₁ + t̃₁` have the same quartet CFs, for every placement of the root on
either. -/
theorem subnetwork1 (r : Root1) (r' : RootTree) (s s' γ t₁ t₂ t₃ t₄ τ : ℝ) (p p' : Fin 4 → ℝ)
    (ht : exp (-τ) = 1 + γ * (1 - exp (-t₃)) - γ ^ 2 * (1 - exp (-t₄)) -
      γ ^ 2 * (1 - exp (-t₃)) - (1 - γ) ^ 2 * (1 - exp (-t₂))) :
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 1 2 3 ∧
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 2 1 3 ∧
    (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 := by
  obtain ⟨h1, h2, h3⟩ := network1_quartetCF r s γ t₁ t₂ t₃ t₄ p
  obtain ⟨k1, k2, k3⟩ := quartetTree_quartetCF_all r' s' (t₁ + τ) p'
  have e : exp (-(t₁ + τ)) = exp (-t₁) * exp (-τ) := by rw [← exp_add]; ring_nf
  have e2 : exp (-t₁ - t₂) = exp (-t₁) * exp (-t₂) := by rw [← exp_add]; ring_nf
  have e3 : exp (-t₁ - t₃) = exp (-t₁) * exp (-t₃) := by rw [← exp_add]; ring_nf
  have e4 : exp (-t₁ - t₄) = exp (-t₁) * exp (-t₄) := by rw [← exp_add]; ring_nf
  rw [h1, h2, h3, k1, k2, k3, e, ht, e2, e3, e4]
  refine ⟨by ring, by ring, by ring⟩

/-- **Subnetwork 2** (`snaq:sub2`; S1 Text, §1.2). If `e^{-t̃₁} = 1 - γz₂`, Network 2 and the quartet
tree `AB|CD` with internal edge `t₁ + t̃₁` have the same quartet CFs. -/
theorem subnetwork2 (r : Root2) (r' : RootTree) (s s' γ t₁ t₂ ℓ₁ ℓ₂ τ : ℝ) (p p' : Fin 4 → ℝ)
    (ht : exp (-τ) = 1 - γ * (1 - exp (-t₂))) :
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 1 2 3 ∧
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 2 1 3 ∧
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 := by
  obtain ⟨h1, h2, h3⟩ := network2_quartetCF r s γ t₁ t₂ ℓ₁ ℓ₂ p
  obtain ⟨k1, k2, k3⟩ := quartetTree_quartetCF_all r' s' (t₁ + τ) p'
  have e : exp (-(t₁ + τ)) = exp (-t₁) * exp (-τ) := by rw [← exp_add]; ring_nf
  have e2 : exp (-t₁ - t₂) = exp (-t₁) * exp (-t₂) := by rw [← exp_add]; ring_nf
  rw [h1, h2, h3, k1, k2, k3, e, ht, e2]
  refine ⟨by ring, by ring, by ring⟩

/-- **Subnetwork 3** (`snaq:sub3`; S1 Text, §1.2), with the misprints corrected: with
`zᵢ = 1 - e^{-tᵢ}`, the quartet CFs of Network 3 are `3CF_{AB|CD} = 1 + 2(1-γ)z₁ - γz₂`,
`3CF_{AC|BD} = 1 - (1-γ)z₁ - γz₂` and `3CF_{AD|BC} = 1 + 2γz₂ - (1-γ)z₁`. -/
theorem subnetwork3 (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    3 * (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 + 2 * (1 - γ) * (1 - exp (-t₁)) - γ * (1 - exp (-t₂)) ∧
    3 * (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 - (1 - γ) * (1 - exp (-t₁)) - γ * (1 - exp (-t₂)) ∧
    3 * (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 + 2 * γ * (1 - exp (-t₂)) - (1 - γ) * (1 - exp (-t₁)) := by
  obtain ⟨h1, h2, h3⟩ := network3_quartetCF r s γ t₁ t₂ ℓ₁ ℓ₂ p
  rw [h1, h2, h3]
  refine ⟨by ring, by ring, by ring⟩

/-- **Subnetwork 4** (`snaq:sub4`; S1 Text, §1.2). If `e^{-t̃₁} = e^{-t₂}[1 - γ²z₄ - (1-γ)²z₃]`,
Network 4 and the quartet tree `AB|CD` with internal edge `t₁ + t̃₁` have the same quartet CFs. -/
theorem subnetwork4 (r : Root4) (r' : RootTree) (s s' γ t₁ t₂ t₃ t₄ τ : ℝ) (p p' : Fin 4 → ℝ)
    (ht : exp (-τ) = exp (-t₂) * (1 - γ ^ 2 * (1 - exp (-t₄)) - (1 - γ) ^ 2 * (1 - exp (-t₃)))) :
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 1 2 3 ∧
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 2 1 3 ∧
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 := by
  obtain ⟨h1, h2, h3⟩ := network4_quartetCF r s γ t₁ t₂ t₃ t₄ p
  obtain ⟨k1, k2, k3⟩ := quartetTree_quartetCF_all r' s' (t₁ + τ) p'
  have e : exp (-(t₁ + τ)) = exp (-t₁) * exp (-τ) := by rw [← exp_add]; ring_nf
  have e2 : exp (-t₁ - t₂) = exp (-t₁) * exp (-t₂) := by rw [← exp_add]; ring_nf
  have e3 : exp (-t₁ - t₂ - t₃) = exp (-t₁) * exp (-t₂) * exp (-t₃) := by
    rw [← exp_add, ← exp_add]; ring_nf
  have e4 : exp (-t₁ - t₂ - t₄) = exp (-t₁) * exp (-t₂) * exp (-t₄) := by
    rw [← exp_add, ← exp_add]; ring_nf
  rw [h1, h2, h3, k1, k2, k3, e, ht, e2, e3, e4]
  refine ⟨by ring, by ring, by ring⟩

end Snaq
