module

public import Snaq.Defs
public import Snaq.Quartets.Network1
public import Snaq.Quartets.Network2
public import Snaq.Quartets.Network3
public import Snaq.Quartets.Network4
public import Snaq.Quartets.Network5
public import Snaq.Quartets.Subnetworks
public import Snaq.Quartets.MainText
public import Snaq.Identifiability.FourTaxa
public import Snaq.Identifiability.FiveTaxa
public import Snaq.Pseudolikelihood
public import Snaq.Search
public import Snaq.TriplesQuartets
public import Snaq.TriplesQuartetsNumerics

/-! # SNaQ (Solís-Lemus, Ané 2016): the proofs of the statements of record

Restates each theorem of `Snaq.Challenge` word for word, in the namespace `SnaqChallenge`, and
proves it from the library. It is the entry point of the library: it imports every module of the
paper's library. -/

@[expose] public noncomputable section

namespace SnaqChallenge

open Snaq Real

/-- **The quartet CFs of a species tree, for all real lengths** (`snaq:treeCF`): for every
placement of the root on the quartet tree `AB|CD` with internal edge `t`,
`CF_{AB|CD} = 1 - (2/3)e^{-t}` and `CF_{AC|BD} = CF_{AD|BC} = (1/3)e^{-t}`, by the computation of
`External.AllmanDegnanRhodes2011.cf_prove`. For positive lengths, `quartetTree_quartetCF` reads the
same formulas off Allman, Degnan, Rhodes 2011. -/
theorem quartetTree_quartetCF_all (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree r s t p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-t) ∧
    (quartetTree r s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) ∧
    (quartetTree r s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) :=
  Snaq.quartetTree_quartetCF_all r s t p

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
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₄)) :=
  Snaq.network1_quartetCF r s γ t₁ t₂ t₃ t₄ p

/-- **Network 2** (`snaq:net2`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 3-cycle whose hybrid node is the parent of `D` are
`CF_{AB|CD} = (1-γ)(1 - ⅔e^{-t₁}) + γ(1 - ⅔e^{-t₁-t₂})` and
`CF_{AC|BD} = CF_{AD|BC} = (1-γ)⅓e^{-t₁} + γ⅓e^{-t₁-t₂}`. -/
theorem network2_quartetCF (r : Root2) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) ∧
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) ∧
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₁ - t₂)) :=
  Snaq.network2_quartetCF r s γ t₁ t₂ ℓ₁ ℓ₂ p

/-- **Network 3** (`snaq:net3`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 4-cycle whose hybrid node is the parent of `C`, with major parent the node of `D` and minor
parent the node of `B`, are
`CF_{AB|CD} = (1-γ)(1 - ⅔e^{-t₁}) + γ⅓e^{-t₂}`, `CF_{AC|BD} = (1-γ)⅓e^{-t₁} + γ⅓e^{-t₂}` and
`CF_{AD|BC} = (1-γ)⅓e^{-t₁} + γ(1 - ⅔e^{-t₂})`.

Correction of a misprint: S1 Text gives the formulas of `CF_{AC|BD}` and `CF_{AD|BC}` the other way
round. In its figure, the minor parent of the hybrid node lies on the pendant edge of `B`, so the
displayed tree of the minor hybrid edge has `B` and `C` as sisters, and its split `AD|BC` gets
`γ(1 - ⅔e^{-t₂})`. -/
theorem network3_quartetCF (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) ∧
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 / 3 * Real.exp (-t₂)) ∧
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (1 - γ) * (1 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₂)) :=
  Snaq.network3_quartetCF r s γ t₁ t₂ ℓ₁ ℓ₂ p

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
          γ ^ 2 * (1 / 3 * Real.exp (-t₁ - t₂ - t₄)) :=
  Snaq.network4_quartetCF r s γ t₁ t₂ t₃ t₄ p

/-- **Network 5** (`snaq:net5`; S1 Text, §1.1). For every placement of the root, the quartet CFs of
the 2-cycle on the pendant edge of `C` are those of the quartet tree `AB|CD` with internal edge
`t₁`: `CF_{AB|CD} = 1 - ⅔e^{-t₁}`, `CF_{AC|BD} = CF_{AD|BC} = ⅓e^{-t₁}`. -/
theorem network5_quartetCF (r : Root5) (s γ t₁ a b e₁ e₂ : ℝ) (p : Fin 4 → ℝ) :
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
        1 - 2 / 3 * Real.exp (-t₁) ∧
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
        1 / 3 * Real.exp (-t₁) ∧
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
        1 / 3 * Real.exp (-t₁) :=
  Snaq.network5_quartetCF r s γ t₁ a b e₁ e₂ p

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
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 :=
  Snaq.subnetwork1 r r' s s' γ t₁ t₂ t₃ t₄ τ p p' ht

/-- **Subnetwork 2** (`snaq:sub2`; S1 Text, §1.2). If `e^{-t̃₁} = 1 - γz₂`, Network 2 and the quartet
tree `AB|CD` with internal edge `t₁ + t̃₁` have the same quartet CFs. -/
theorem subnetwork2 (r : Root2) (r' : RootTree) (s s' γ t₁ t₂ ℓ₁ ℓ₂ τ : ℝ) (p p' : Fin 4 → ℝ)
    (ht : exp (-τ) = 1 - γ * (1 - exp (-t₂))) :
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 1 2 3 ∧
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 2 1 3 ∧
    (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 :=
  Snaq.subnetwork2 r r' s s' γ t₁ t₂ ℓ₁ ℓ₂ τ p p' ht

/-- **Subnetwork 3** (`snaq:sub3`; S1 Text, §1.2), with the misprints corrected: with
`zᵢ = 1 - e^{-tᵢ}`, the quartet CFs of Network 3 are `3CF_{AB|CD} = 1 + 2(1-γ)z₁ - γz₂`,
`3CF_{AC|BD} = 1 - (1-γ)z₁ - γz₂` and `3CF_{AD|BC} = 1 + 2γz₂ - (1-γ)z₁`. -/
theorem subnetwork3 (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    3 * (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      1 + 2 * (1 - γ) * (1 - exp (-t₁)) - γ * (1 - exp (-t₂)) ∧
    3 * (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      1 - (1 - γ) * (1 - exp (-t₁)) - γ * (1 - exp (-t₂)) ∧
    3 * (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      1 + 2 * γ * (1 - exp (-t₂)) - (1 - γ) * (1 - exp (-t₁)) :=
  Snaq.subnetwork3 r s γ t₁ t₂ ℓ₁ ℓ₂ p

/-- **Subnetwork 4** (`snaq:sub4`; S1 Text, §1.2). If `e^{-t̃₁} = e^{-t₂}[1 - γ²z₄ - (1-γ)²z₃]`,
Network 4 and the quartet tree `AB|CD` with internal edge `t₁ + t̃₁` have the same quartet CFs. -/
theorem subnetwork4 (r : Root4) (r' : RootTree) (s s' γ t₁ t₂ t₃ t₄ τ : ℝ) (p p' : Fin 4 → ℝ)
    (ht : exp (-τ) = exp (-t₂) * (1 - γ ^ 2 * (1 - exp (-t₄)) - (1 - γ) ^ 2 * (1 - exp (-t₃)))) :
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 1 2 3 ∧
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 2 1 3 ∧
    (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
      (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 :=
  Snaq.subnetwork4 r r' s s' γ t₁ t₂ t₃ t₄ τ p p' ht

/-- **Network 2 has the quartet CFs of a tree** (`snaq:undetect4`): for `γ ∈ [0, 1]` and lengths
`t₁, t₂ ≥ 0`, there is `τ` with `t₁ + τ ≥ 0` (`τ = t̃₁` of `subnetwork2`) such that Network 2 and
the quartet tree `AB|CD` with internal edge `t₁ + τ` have the same quartet CFs. -/
theorem network2_treelike (r : Root2) (r' : RootTree) (s s' γ t₁ t₂ ℓ₁ ℓ₂ : ℝ)
    (p p' : Fin 4 → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    ∃ τ, 0 ≤ t₁ + τ ∧
      (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 1 2 3 ∧
      (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 2 1 3 ∧
      (network2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 :=
  Snaq.network2_treelike r r' s s' γ t₁ t₂ ℓ₁ ℓ₂ p p' hγ₀ hγ₁ ht₁ ht₂

/-- **Network 4 has the quartet CFs of a tree** (`snaq:undetect4`): for `γ ∈ [0, 1]` and lengths
`≥ 0`, there is `τ` with `t₁ + τ ≥ 0` such that Network 4 and the quartet tree with internal edge
`t₁ + τ` have the same quartet CFs. -/
theorem network4_treelike (r : Root4) (r' : RootTree) (s s' γ t₁ t₂ t₃ t₄ : ℝ)
    (p p' : Fin 4 → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (ht₄ : 0 ≤ t₄) :
    ∃ τ, 0 ≤ t₁ + τ ∧
      (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 1 2 3 ∧
      (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 2 1 3 ∧
      (network4 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 :=
  Snaq.network4_treelike r r' s s' γ t₁ t₂ t₃ t₄ p p' hγ₀ hγ₁ ht₁ ht₂ ht₃ ht₄

/-- **Network 5 has the quartet CFs of a tree** (`snaq:undetect4`): those of the quartet tree with
internal edge `t₁`. -/
theorem network5_treelike (r : Root5) (r' : RootTree) (s s' γ t₁ a b e₁ e₂ : ℝ)
    (p p' : Fin 4 → ℝ) :
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
        (quartetTree r' s' t₁ p').quartetCF 0 1 2 3 ∧
      (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
        (quartetTree r' s' t₁ p').quartetCF 0 2 1 3 ∧
      (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
        (quartetTree r' s' t₁ p').quartetCF 0 3 1 2 :=
  Snaq.network5_treelike r r' s s' γ t₁ a b e₁ e₂ p p'

/-- **When Network 1 is tree-like** (`snaq:undetect4`, corrected). For `γ ∈ [0, 1]` and `t₃ ≥ 0`, Network 1 has the quartet CFs of
the quartet tree `AB|CD` with some internal edge `t ≥ 0` if and only if
`e^{-t₁} e^{-t̃₁} ≤ 1`, that is, `t₁ + t̃₁ ≥ 0` for the transformed length of S1 Text; then
`t = t₁ + t̃₁`. -/
theorem network1_treelike_iff (r : Root1) (r' : RootTree) (s s' γ t₁ t₂ t₃ t₄ : ℝ)
    (p p' : Fin 4 → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (ht₃ : 0 ≤ t₃) :
    (∃ t, 0 ≤ t ∧
      (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
        (quartetTree r' s' t p').quartetCF 0 1 2 3 ∧
      (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 =
        (quartetTree r' s' t p').quartetCF 0 2 1 3 ∧
      (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 3 1 2 =
        (quartetTree r' s' t p').quartetCF 0 3 1 2) ↔
    exp (-t₁) * network1Transform γ t₂ t₃ t₄ ≤ 1 :=
  Snaq.network1_treelike_iff r r' s s' γ t₁ t₂ t₃ t₄ p p' hγ₀ hγ₁ ht₃

/-- **Network 1 is not always tree-like** (`snaq:undetect4`, a finding: the main text's "the same holds true for all
4-taxon networks with `k = 2` or `3`" and the "type 1" equivalence of Subnetwork 1 in S1 Text
fail). With `γ = 1/2`, `t₁ = log(10/9)`, `t₃ = log 2` and hybrid edges of length `0` (A1 holds:
the tree edges `t₁, t₃` are positive), Network 1 has the quartet CFs `13/40, 27/80, 27/80`, for
every placement of the root. No quartet tree has them: not `AB|CD` with internal edge `≥ 0`, whose
two equal CFs are at most `1/3`, and not `AC|BD` or `AD|BC`, with any internal edge. The
transformed length of S1 Text has `e^{-t̃₁} = 9/8`, so that `t₁ + t̃₁ < 0`. -/
theorem network1_not_treelike (r : Root1) (s : ℝ) (p : Fin 4 → ℝ) :
    (network1 r s (1 / 2) (log (10 / 9)) 0 (log 2) 0 p).quartetCF 0 1 2 3 = 13 / 40 ∧
    (network1 r s (1 / 2) (log (10 / 9)) 0 (log 2) 0 p).quartetCF 0 2 1 3 = 27 / 80 ∧
    (network1 r s (1 / 2) (log (10 / 9)) 0 (log 2) 0 p).quartetCF 0 3 1 2 = 27 / 80 ∧
    (∀ (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ), 0 ≤ t →
      (quartetTree r' s' t p').quartetCF 0 2 1 3 ≠ 27 / 80) ∧
    (∀ (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ),
      (quartetTreeAC r' s' t p').quartetCF 0 1 2 3 ≠ 13 / 40 ∨
        (quartetTreeAC r' s' t p').quartetCF 0 3 1 2 ≠ 27 / 80) ∧
    (∀ (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ),
      (quartetTreeAD r' s' t p').quartetCF 0 1 2 3 ≠ 13 / 40 ∨
        (quartetTreeAD r' s' t p').quartetCF 0 2 1 3 ≠ 27 / 80) ∧
    network1Transform (1 / 2) 0 (log 2) 0 = 9 / 8 ∧
    log (10 / 9) + -log (network1Transform (1 / 2) 0 (log 2) 0) < 0 :=
  Snaq.network1_not_treelike r s p

/-- **The 4-cycle is detectable from four taxa** (`snaq:detect4`). Under A1 (`γ ∈ (0, 1)`,
`t₁, t₂ > 0`), no quartet tree with internal edge `t ≥ 0`, of any of the three topologies, has the
quartet CFs of Network 3: `CF_{AC|BD}` is below `1/3` and below the two other CFs, while the tree
`AB|CD` has `CF_{AC|BD} = CF_{AD|BC}`, the tree `AC|BD` has `CF_{AC|BD} ≥ 1/3`, and the tree
`AD|BC` has `CF_{AB|CD} = CF_{AC|BD}`. -/
theorem network3_detectable (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (r' : RootTree) (s' t : ℝ) (p' : Fin 4 → ℝ)
    (ht : 0 ≤ t) :
    (quartetTree r' s' t p').cfTriple ≠ (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).cfTriple ∧
    (quartetTreeAC r' s' t p').cfTriple ≠ (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).cfTriple ∧
    (quartetTreeAD r' s' t p').cfTriple ≠ (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).cfTriple :=
  Snaq.network3_detectable r s γ t₁ t₂ ℓ₁ ℓ₂ p hγ₀ hγ₁ ht₁ ht₂ r' s' t p' ht

/-- **The diamonds of Fig. 4 are indistinguishable from four taxa** (`snaq:diamond4`): with the same
parameters, the good diamond and the bad diamond I have the same quartet CFs. -/
theorem diamond4_indistinguishable (r r' : Root3) (s s' γ₁ t₁ t₂ ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ)
    (p p' : Fin 4 → ℝ) :
    (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (badDiamond4 r' s' γ₁ t₁ t₂ ℓ₁' ℓ₂' p').quartetCF 0 1 2 3 ∧
      (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (badDiamond4 r' s' γ₁ t₁ t₂ ℓ₁' ℓ₂' p').quartetCF 0 2 1 3 ∧
      (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (badDiamond4 r' s' γ₁ t₁ t₂ ℓ₁' ℓ₂' p').quartetCF 0 3 1 2 :=
  Snaq.diamond4_indistinguishable r r' s s' γ₁ t₁ t₂ ℓ₁ ℓ₂ ℓ₁' ℓ₂' p p'

/-- **`γᵢ(1 - e^{-tᵢ})` are identifiable from four taxa** (`snaq:diamond4`): the quartet CFs of the
good diamond (or of the bad diamond I) determine `x₁ = γ₁(1 - e^{-t₁})` and
`x₂ = (1 - γ₁)(1 - e^{-t₂})`. -/
theorem diamond4_x_identifiable (r : Root3) (s γ₁ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    let N := goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p
    γ₁ * (1 - exp (-t₁)) = N.quartetCF 0 1 2 3 - N.quartetCF 0 2 1 3 ∧
      (1 - γ₁) * (1 - exp (-t₂)) = N.quartetCF 0 3 1 2 - N.quartetCF 0 2 1 3 :=
  Snaq.diamond4_x_identifiable r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p

/-- **`(γ₁, t₁, t₂)` is not identifiable from four taxa** (`snaq:diamond4`): for every parameter
`(γ₁, t₁, t₂)` satisfying A1 there is another one satisfying A1, with a different `γ₁`, that gives
the good diamond (and the bad diamond I) the same quartet CFs. -/
theorem diamond4_not_identifiable (γ₁ t₁ t₂ : ℝ) (hγ₀ : 0 < γ₁) (hγ₁ : γ₁ < 1) (ht₁ : 0 < t₁)
    (ht₂ : 0 < t₂) :
    ∃ γ₁' t₁' t₂', γ₁' ≠ γ₁ ∧ 0 < γ₁' ∧ γ₁' < 1 ∧ 0 < t₁' ∧ 0 < t₂' ∧
      ∀ (r r' : Root3) (s s' ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ) (p p' : Fin 4 → ℝ),
        (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
            (goodDiamond4 r' s' γ₁' t₁' t₂' ℓ₁' ℓ₂' p').quartetCF 0 1 2 3 ∧
          (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
            (goodDiamond4 r' s' γ₁' t₁' t₂' ℓ₁' ℓ₂' p').quartetCF 0 2 1 3 ∧
          (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
            (goodDiamond4 r' s' γ₁' t₁' t₂' ℓ₁' ℓ₂' p').quartetCF 0 3 1 2 :=
  Snaq.diamond4_not_identifiable γ₁ t₁ t₂ hγ₀ hγ₁ ht₁ ht₂

/-- **The 5-taxon network is identifiable from the tree** (`snaq:id5`; S1 Text, §2.1). For `γ > 0`
and `t₀ > 0`, the 5-taxon network and the 5-taxon tree, with any lengths and any placements of the
roots, do not have the same quartet CFs: on `ABCD`, the tree has `CF_{AC|BD} = CF_{AD|BC}`, and
the network has `CF_{AD|BC} - CF_{AC|BD} = γ(1 - e^{-t₀})`. -/
theorem badDiamond5_ne_fiveTaxonTree (r : RootBad5) (r' : RootTree5) (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ s' u₁ u₂ : ℝ)
    (p p' : Fin 5 → ℝ) (hγ : 0 < γ) (ht₀ : 0 < t₀) :
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).cf15 ≠ (fiveTaxonTree r' s' u₁ u₂ p').cf15 :=
  Snaq.badDiamond5_ne_fiveTaxonTree r r' s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ s' u₁ u₂ p p' hγ ht₀

/-- **`x`, `y` and `t₁₁` are identifiable** (`snaq:par5`): the quartet CFs of the 5-taxon network
determine `x = γ(1 - e^{-t₀})`, `y = (1 - γ)(1 - e^{-t₁})` and `e^{-t₁₁}`. -/
theorem badDiamond5_reparam_identifiable (r : RootBad5) (s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ)
    (p : Fin 5 → ℝ) :
    let c := (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF
    γ * (1 - exp (-t₀)) = c 0 3 1 2 - c 0 2 1 3 ∧
      (1 - γ) * (1 - exp (-t₁)) = c 0 1 2 3 - c 0 2 1 3 ∧ exp (-t₁₁) = 3 * c 0 3 2 4 :=
  Snaq.badDiamond5_reparam_identifiable r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p

/-- **`(γ, t₀, t₁, t₁₁)` is not identifiable** (`snaq:par5`; S1 Text, §3.1): for every parameter
satisfying A1 there is another one satisfying A1, with a different `γ`, that gives the 5-taxon
network the same quartet CFs. -/
theorem badDiamond5_not_identifiable (γ t₀ t₁ t₁₁ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (ht₀ : 0 < t₀)
    (ht₁ : 0 < t₁) :
    ∃ γ' t₀' t₁', γ' ≠ γ ∧ 0 < γ' ∧ γ' < 1 ∧ 0 < t₀' ∧ 0 < t₁' ∧
      ∀ (r r' : RootBad5) (s s' ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ) (p p' : Fin 5 → ℝ),
        (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).cf15 =
          (badDiamond5 r' s' γ' t₀' t₁' t₁₁ ℓ₁' ℓ₂' p').cf15 :=
  Snaq.badDiamond5_not_identifiable γ t₀ t₁ t₁₁ hγ₀ hγ₁ ht₀ ht₁

/-- **The direction of the hybridization is identifiable from five taxa** (`snaq:direction`; main
text). With `D₂` sampled, the good diamond and the bad diamond I of Fig. 4 do not have the same
quartet CFs, for any parameters of the bad diamond and all parameters of the good diamond with
`γ ∈ (0, 1)` and `t₂ > 0`. The quartet CFs of `ABCD`, `ACDE` and `BCDE` would force
`γ(1 - γ)(1 - e^{-t₂})² = 0`. -/
theorem goodDiamond5_ne_badDiamond5 (r : RootGood5) (r' : RootBad5) (s γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ)
    (s' γ' t₀' t₁' t₁₁' ℓ₁' ℓ₂' : ℝ) (p p' : Fin 5 → ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ht₂ : 0 < t₂) :
    (goodDiamond5 r s γ t₁ t₂ t₃ ℓ₁ ℓ₂ p).cf15 ≠
      (badDiamond5 r' s' γ' t₀' t₁' t₁₁' ℓ₁' ℓ₂' p').cf15 :=
  Snaq.goodDiamond5_ne_badDiamond5 r r' s γ t₁ t₂ t₃ ℓ₁ ℓ₂ s' γ' t₀' t₁' t₁₁' ℓ₁' ℓ₂' p p' hγ₀ hγ₁ ht₂

/-- **A 5-taxon network with a 3-cycle that is not identifiable from the tree** (finding on
`snaq:id5all`; S1 Text, §2.1). For all parameters of `threeCycle5` with `γ ∈ (0, 1)` and positive
tree edges `t₀`, `t₁`, `t₂`, there are positive lengths `u₁`, `u₂` for which `fiveTaxonTree`, the tree
obtained by removing either hybrid edge, has the same quartet CFs, whatever the placements of the
roots. S1 Text concludes that every 5-taxon network with one hybridization and `k ≥ 3` is
generically identifiable from the tree under these conditions. -/
theorem threeCycle5_not_identifiable (γ t₀ t₁ t₂ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (ht₀ : 0 < t₀)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ 0 < u₂ ∧ ∀ (r : RootCycle5) (r' : RootTree5) (s ℓ₁ ℓ₂ s' : ℝ)
      (p p' : Fin 5 → ℝ),
      (threeCycle5 r s γ t₀ t₁ t₂ ℓ₁ ℓ₂ p).cf15 = (fiveTaxonTree r' s' u₁ u₂ p').cf15 :=
  Snaq.threeCycle5_not_identifiable γ t₀ t₁ t₂ hγ₀ hγ₁ ht₀ ht₁ ht₂

end SnaqChallenge
