module

public import Snaq.Quartets.Subnetworks
public import Snaq.Quartets.Network5

/-! # Detecting a hybridization from four taxa (main text, "Detecting the presence of a
hybridization")

The main text: "On `n = 4` taxa, we already showed that the network in Fig. 2 is equivalent to a
tree with some appropriate internal branch length. In fact, the same holds true for all 4-taxon
networks with `k = 2` or `3` nodes in their reticulation cycle: these reticulations cannot be
detected. If `k = 4` … the presence of the hybridization can be detected based on the quartet CFs.
However, networks with the same unrooted topology are unidentifiable from each other from only 4
taxa, like the 2 networks in Fig. 4 … only `γᵢ(1-e^{-tᵢ})` for `i = 1, 2` are identifiable."

The 4-taxon networks with `k ≤ 3` and one hybridization are Networks 1, 2, 4 and 5 of S1 Text.

* Networks 2, 4 and 5 have the quartet CFs of a quartet tree with internal edge `≥ 0`, for lengths
  `≥ 0` and `γ ∈ [0, 1]` (`network2_treelike`, `network4_treelike`, `network5_treelike`).
* Network 1 does not always: `network1_not_treelike` gives lengths (`γ = 1/2`, `t₁ = log(10/9)`,
  `t₃ = log 2`, hybrid edges of length `0`) for which its quartet CFs are `13/40, 27/80, 27/80`,
  those of no quartet tree of any topology with internal edge `≥ 0`; the transformed length of
  S1 Text is then negative, `t₁ + t̃₁ < 0`. `network1_treelike_iff` says exactly when Network 1 has
  the CFs of a tree. The main text's statement is false for Network 1 in that region (the
  "anomalous" 3₂-cycle of Ané, Fogg, Allman, Baños and Rhodes 2024).
* Network 3, the 4-cycle, under A1 (`γ ∈ (0,1)`, `t₁, t₂ > 0`), has three distinct quartet CFs,
  which no quartet tree has (`network3_detectable`).
* The good diamond and the bad diamond I of Fig. 4, on `A, B, C, D₁`, have the same quartet CFs
  (`diamond4_indistinguishable`); these are functions of `xᵢ = γᵢ(1-e^{-tᵢ})` alone, which they
  determine (`diamond4_cf`, `diamond4_x_identifiable`), while `(γ₁, t₁, t₂)` is not determined
  (`diamond4_not_identifiable`). -/

@[expose] public noncomputable section

namespace Snaq

open Real

/-! ### Networks 2, 4 and 5: the CFs of a tree -/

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
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 := by
  set X := 1 - γ * (1 - exp (-t₂)) with hX
  have he : exp (-t₂) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hX0 : 0 < X := by
    have := exp_pos (-t₂)
    nlinarith
  have hX1 : X ≤ 1 := by nlinarith
  refine ⟨-log X, ?_, subnetwork2 r r' s s' γ t₁ t₂ ℓ₁ ℓ₂ _ p p' ?_⟩
  · have := log_nonpos hX0.le hX1
    linarith
  · rw [neg_neg, exp_log hX0]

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
        (quartetTree r' s' (t₁ + τ) p').quartetCF 0 3 1 2 := by
  set X := exp (-t₂) * (1 - γ ^ 2 * (1 - exp (-t₄)) - (1 - γ) ^ 2 * (1 - exp (-t₃))) with hX
  have e2 : exp (-t₂) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have e3 : exp (-t₃) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have e4 : exp (-t₄) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have p2 := exp_pos (-t₂)
  have p3 := exp_pos (-t₃)
  have p4 := exp_pos (-t₄)
  have hY0 : 0 < 1 - γ ^ 2 * (1 - exp (-t₄)) - (1 - γ) ^ 2 * (1 - exp (-t₃)) := by
    have : 1 - γ ^ 2 * (1 - exp (-t₄)) - (1 - γ) ^ 2 * (1 - exp (-t₃)) =
        2 * γ * (1 - γ) + γ ^ 2 * exp (-t₄) + (1 - γ) ^ 2 * exp (-t₃) := by ring
    rw [this]
    rcases eq_or_lt_of_le hγ₀ with h | h
    · subst h; simp; linarith
    · have : 0 < γ ^ 2 * exp (-t₄) := by positivity
      nlinarith [sq_nonneg (1 - γ)]
  have hY1 : 1 - γ ^ 2 * (1 - exp (-t₄)) - (1 - γ) ^ 2 * (1 - exp (-t₃)) ≤ 1 := by
    nlinarith [sq_nonneg γ, sq_nonneg (1 - γ)]
  have hX0 : 0 < X := mul_pos p2 hY0
  have hX1 : X ≤ 1 := by nlinarith
  refine ⟨-log X, ?_, subnetwork4 r r' s s' γ t₁ t₂ t₃ t₄ _ p p' ?_⟩
  · have := log_nonpos hX0.le hX1
    linarith
  · rw [neg_neg, exp_log hX0]

/-- **Network 5 has the quartet CFs of a tree** (`snaq:undetect4`): those of the quartet tree with
internal edge `t₁`. -/
theorem network5_treelike (r : Root5) (r' : RootTree) (s s' γ t₁ a b e₁ e₂ : ℝ)
    (p p' : Fin 4 → ℝ) :
    (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 1 2 3 =
        (quartetTree r' s' t₁ p').quartetCF 0 1 2 3 ∧
      (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 2 1 3 =
        (quartetTree r' s' t₁ p').quartetCF 0 2 1 3 ∧
      (network5 r s γ t₁ a b e₁ e₂ p).quartetCF 0 3 1 2 =
        (quartetTree r' s' t₁ p').quartetCF 0 3 1 2 := by
  obtain ⟨h1, h2, h3⟩ := network5_quartetCF r s γ t₁ a b e₁ e₂ p
  obtain ⟨k1, k2, k3⟩ := quartetTree_quartetCF r' s' t₁ p'
  exact ⟨h1.trans k1.symm, h2.trans k2.symm, h3.trans k3.symm⟩

/-! ### Network 1: not always the CFs of a tree -/

/-- The transformed length of S1 Text for Network 1: `e^{-t̃₁}` of `subnetwork1`. -/
def network1Transform (γ t₂ t₃ t₄ : ℝ) : ℝ :=
  1 + γ * (1 - exp (-t₃)) - γ ^ 2 * (1 - exp (-t₄)) - γ ^ 2 * (1 - exp (-t₃)) -
    (1 - γ) ^ 2 * (1 - exp (-t₂))

/-- **Network 1 is not always tree-like** (finding: the main text's "the same holds true for all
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
    log (10 / 9) + -log (network1Transform (1 / 2) 0 (log 2) 0) < 0 := by
  obtain ⟨h1, h2, h3⟩ := network1_quartetCF r s (1 / 2) (log (10 / 9)) 0 (log 2) 0 p
  have a1 : exp (-log (10 / 9)) = 9 / 10 := by
    rw [exp_neg, exp_log (by norm_num)]; norm_num
  have a2 : exp (-log (10 / 9) - 0) = 9 / 10 := by rw [sub_zero, a1]
  have a3 : exp (-log (10 / 9) - log 2) = 9 / 20 := by
    rw [sub_eq_add_neg, exp_add, a1, exp_neg, exp_log (by norm_num)]; norm_num
  have a4 : exp (-log 2) = 1 / 2 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  have hT : network1Transform (1 / 2) 0 (log 2) 0 = 9 / 8 := by
    simp only [network1Transform, a4, neg_zero, exp_zero]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hT, ?_⟩
  · rw [h1, a2, a3, a1]; norm_num
  · rw [h2, a1, a2, a4]; norm_num
  · rw [h3, a1, a2, a4]; norm_num
  · intro r' s' t p' ht
    rw [(quartetTree_quartetCF r' s' t p').2.1]
    have : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
    intro h
    linarith
  · intro r' s' t p'
    obtain ⟨k1, -, k3⟩ := quartetTreeAC_quartetCF r' s' t p'
    by_cases hA : (quartetTreeAC r' s' t p').quartetCF 0 1 2 3 = 13 / 40
    · right; rw [k3, ← k1, hA]; norm_num
    · exact Or.inl hA
  · intro r' s' t p'
    obtain ⟨k1, k2, -⟩ := quartetTreeAD_quartetCF r' s' t p'
    by_cases hA : (quartetTreeAD r' s' t p').quartetCF 0 1 2 3 = 13 / 40
    · right; rw [k2, ← k1, hA]; norm_num
    · exact Or.inl hA
  · rw [hT]
    have : log (10 / 9) < log (9 / 8) := log_lt_log (by norm_num) (by norm_num)
    linarith

/-- **When Network 1 is tree-like.** For `γ ∈ [0, 1]` and `t₃ ≥ 0`, Network 1 has the quartet CFs of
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
    exp (-t₁) * network1Transform γ t₂ t₃ t₄ ≤ 1 := by
  set X := network1Transform γ t₂ t₃ t₄ with hXdef
  have hXeq : X = (1 - γ) ^ 2 * exp (-t₂) + γ * (1 - γ) * (3 - exp (-t₃)) + γ ^ 2 * exp (-t₄) := by
    rw [hXdef, network1Transform]; ring
  have e3 : exp (-t₃) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have p2 := exp_pos (-t₂)
  have p4 := exp_pos (-t₄)
  have hX0 : 0 < X := by
    rw [hXeq]
    have h3 : 0 ≤ γ * (1 - γ) * (3 - exp (-t₃)) :=
      mul_nonneg (mul_nonneg hγ₀ (by linarith)) (by linarith)
    rcases eq_or_lt_of_le hγ₀ with h | h
    · subst h; simp; linarith
    · have : 0 < γ ^ 2 * exp (-t₄) := by positivity
      nlinarith [sq_nonneg (1 - γ), mul_nonneg (sq_nonneg (1 - γ)) p2.le]
  have hmin : (network1 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 2 1 3 = 1 / 3 * (exp (-t₁) * X) := by
    rw [(network1_quartetCF r s γ t₁ t₂ t₃ t₄ p).2.1, hXeq]
    have e2 : exp (-t₁ - t₂) = exp (-t₁) * exp (-t₂) := by rw [← exp_add]; ring_nf
    have e4 : exp (-t₁ - t₄) = exp (-t₁) * exp (-t₄) := by rw [← exp_add]; ring_nf
    rw [e2, e4]; ring
  constructor
  · rintro ⟨t, ht, -, h2, -⟩
    rw [hmin, (quartetTree_quartetCF r' s' t p').2.1] at h2
    have : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
    linarith
  · intro h
    have hpos : 0 < exp (-t₁) * X := mul_pos (exp_pos _) hX0
    refine ⟨-log (exp (-t₁) * X), by have := log_nonpos hpos.le h; linarith, ?_⟩
    obtain ⟨k1, k2, k3⟩ := subnetwork1 r r' s s' γ t₁ t₂ t₃ t₄ (-log X) p p'
      (by rw [neg_neg, exp_log hX0, hXdef, network1Transform])
    have hlog : t₁ + -log X = -log (exp (-t₁) * X) := by
      rw [log_mul (exp_pos _).ne' hX0.ne', log_exp]; ring
    rw [hlog] at k1 k2 k3
    exact ⟨k1, k2, k3⟩

/-! ### Network 3: the 4-cycle is detectable -/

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
    (quartetTreeAD r' s' t p').cfTriple ≠ (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).cfTriple := by
  obtain ⟨h1, h2, h3⟩ := network3_quartetCF r s γ t₁ t₂ ℓ₁ ℓ₂ p
  have e1 : exp (-t₁) < 1 := exp_lt_one_iff.2 (by linarith)
  have e2 : exp (-t₂) < 1 := exp_lt_one_iff.2 (by linarith)
  have et : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have q1 : 0 < (1 - γ) * (1 - exp (-t₁)) := mul_pos (by linarith) (by linarith)
  have q2 : 0 < γ * (1 - exp (-t₂)) := mul_pos hγ₀ (by linarith)
  simp only [Net.cfTriple, ne_eq, Prod.mk.injEq, not_and]
  refine ⟨fun _ hb hc => ?_, fun _ hb _ => ?_, fun ha hb _ => ?_⟩
  · rw [(quartetTree_quartetCF r' s' t p').2.1, h2] at hb
    rw [(quartetTree_quartetCF r' s' t p').2.2, h3] at hc
    nlinarith
  · rw [(quartetTreeAC_quartetCF r' s' t p').2.1, h2] at hb
    nlinarith
  · rw [(quartetTreeAD_quartetCF r' s' t p').1, h1] at ha
    rw [(quartetTreeAD_quartetCF r' s' t p').2.1, h2] at hb
    nlinarith

/-! ### The diamonds of Fig. 4 on four taxa -/

/-- **The good diamond of Fig. 4** on `A, B, C, D₁` (taxa `0, 1, 2, 3`, `D₁ = 3`): the 4-cycle
whose hybrid node is the parent of `A`, with parents the node of `B` (hybrid edge of inheritance
`γ₁`) and the node of `D₁` (inheritance `1 - γ₁`), the node of `C` joined to the node of `B` by
`t₁` and to the node of `D₁` by `t₂`. It is Network 3 relabelled. -/
def goodDiamond4 (r : Root3) (s γ₁ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  (network3 r s γ₁ t₂ t₁ ℓ₁ ℓ₂ p).relabel ![2, 1, 0, 3]

/-- **The bad diamond I of Fig. 4** on `A, B, C, D₁`: the 4-cycle whose hybrid node is the parent of
`B`, with parents the node of `A` (inheritance `γ₁`) and the node of `C` (inheritance `1 - γ₁`),
the node of `D₁` joined to the node of `A` by `t₁` and to the node of `C` by `t₂`. -/
def badDiamond4 (r : Root3) (s γ₁ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  (network3 r s γ₁ t₂ t₁ ℓ₁ ℓ₂ p).relabel ![3, 0, 1, 2]

private theorem inj_good : Function.Injective (![2, 1, 0, 3] : Fin 4 → Fin 4) := by decide
private theorem inj_bad : Function.Injective (![3, 0, 1, 2] : Fin 4 → Fin 4) := by decide

theorem network3_nodup (r : Root3) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (network3 r s γ t₁ t₂ ℓ₁ ℓ₂ p).toPhylo.leaves.Nodup := by
  cases r <;> simp [network3, Net.toPhylo, Side.toPhylo, Phylogenetics.Net.leaves,
    Phylogenetics.Side.leaves]

/-- **The quartet CFs of the diamonds of Fig. 4 on four taxa** (`snaq:diamond4`). With
`x₁ = γ₁(1 - e^{-t₁})` and `x₂ = (1 - γ₁)(1 - e^{-t₂})`, both the good diamond and the bad
diamond I have `3CF_{AB|CD} = 1 + 2x₁ - x₂`, `3CF_{AC|BD} = 1 - x₁ - x₂` and
`3CF_{AD|BC} = 1 + 2x₂ - x₁`, for every placement of the root. -/
theorem diamond4_cf (r : Root3) (s γ₁ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    let x₁ := γ₁ * (1 - exp (-t₁))
    let x₂ := (1 - γ₁) * (1 - exp (-t₂))
    (3 * (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 = 1 + 2 * x₁ - x₂ ∧
      3 * (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 = 1 - x₁ - x₂ ∧
      3 * (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 = 1 + 2 * x₂ - x₁) ∧
    (3 * (badDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 = 1 + 2 * x₁ - x₂ ∧
      3 * (badDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 = 1 - x₁ - x₂ ∧
      3 * (badDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 = 1 + 2 * x₂ - x₁) := by
  intro x₁ x₂
  set N := network3 r s γ₁ t₂ t₁ ℓ₁ ℓ₂ p with hN
  have hnd := network3_nodup r s γ₁ t₂ t₁ ℓ₁ ℓ₂ p
  obtain ⟨n1, n2, n3⟩ := subnetwork3 r s γ₁ t₂ t₁ ℓ₁ ℓ₂ p
  -- the good diamond: `σ = ![2, 1, 0, 3]`
  have g1 := Net.quartetCF_relabel _ inj_good N 2 1 0 3
  have g2 := Net.quartetCF_relabel _ inj_good N 2 0 1 3
  have g3 := Net.quartetCF_relabel _ inj_good N 2 3 1 0
  -- the bad diamond: `σ = ![3, 0, 1, 2]`
  have b1 := Net.quartetCF_relabel _ inj_bad N 1 2 3 0
  have b2 := Net.quartetCF_relabel _ inj_bad N 1 3 2 0
  have b3 := Net.quartetCF_relabel _ inj_bad N 1 0 2 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two] at g1 g2 g3 b1 b2 b3
  -- the splits of `N` that they are
  have s1 : N.quartetCF 2 1 0 3 = N.quartetCF 0 3 1 2 := by
    rw [Net.quartetCF_swap_pairs N hnd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), Net.quartetCF_swap_right N hnd (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
  have s2 : N.quartetCF 2 0 1 3 = N.quartetCF 0 2 1 3 := by
    rw [Net.quartetCF_swap_left N hnd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
  have s3 : N.quartetCF 2 3 1 0 = N.quartetCF 0 1 2 3 := by
    rw [Net.quartetCF_swap_pairs N hnd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), Net.quartetCF_swap_left N hnd (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
  have s4 : N.quartetCF 1 2 3 0 = N.quartetCF 0 3 1 2 := by
    rw [Net.quartetCF_swap_pairs N hnd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), Net.quartetCF_swap_left N hnd (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
  have s5 : N.quartetCF 1 3 2 0 = N.quartetCF 0 2 1 3 := by
    rw [Net.quartetCF_swap_pairs N hnd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), Net.quartetCF_swap_left N hnd (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
  have s6 : N.quartetCF 1 0 2 3 = N.quartetCF 0 1 2 3 := by
    rw [Net.quartetCF_swap_left N hnd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [goodDiamond4, ← hN, g1, s1, n3]; ring
  · rw [goodDiamond4, ← hN, g2, s2, n2]; ring
  · rw [goodDiamond4, ← hN, g3, s3, n1]; ring
  · rw [badDiamond4, ← hN, b1, s4, n3]; ring
  · rw [badDiamond4, ← hN, b2, s5, n2]; ring
  · rw [badDiamond4, ← hN, b3, s6, n1]; ring

/-- **The diamonds of Fig. 4 are indistinguishable from four taxa** (`snaq:diamond4`): with the same
parameters, the good diamond and the bad diamond I have the same quartet CFs. -/
theorem diamond4_indistinguishable (r r' : Root3) (s s' γ₁ t₁ t₂ ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ)
    (p p' : Fin 4 → ℝ) :
    (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (badDiamond4 r' s' γ₁ t₁ t₂ ℓ₁' ℓ₂' p').quartetCF 0 1 2 3 ∧
      (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (badDiamond4 r' s' γ₁ t₁ t₂ ℓ₁' ℓ₂' p').quartetCF 0 2 1 3 ∧
      (goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (badDiamond4 r' s' γ₁ t₁ t₂ ℓ₁' ℓ₂' p').quartetCF 0 3 1 2 := by
  obtain ⟨⟨g1, g2, g3⟩, -⟩ := diamond4_cf r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p
  obtain ⟨-, ⟨b1, b2, b3⟩⟩ := diamond4_cf r' s' γ₁ t₁ t₂ ℓ₁' ℓ₂' p'
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **`γᵢ(1 - e^{-tᵢ})` are identifiable from four taxa** (`snaq:diamond4`): the quartet CFs of the
good diamond (or of the bad diamond I) determine `x₁ = γ₁(1 - e^{-t₁})` and
`x₂ = (1 - γ₁)(1 - e^{-t₂})`. -/
theorem diamond4_x_identifiable (r : Root3) (s γ₁ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    let N := goodDiamond4 r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p
    γ₁ * (1 - exp (-t₁)) = N.quartetCF 0 1 2 3 - N.quartetCF 0 2 1 3 ∧
      (1 - γ₁) * (1 - exp (-t₂)) = N.quartetCF 0 3 1 2 - N.quartetCF 0 2 1 3 := by
  intro N
  obtain ⟨⟨g1, g2, g3⟩, -⟩ := diamond4_cf r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p
  constructor <;> linarith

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
            (goodDiamond4 r' s' γ₁' t₁' t₂' ℓ₁' ℓ₂' p').quartetCF 0 3 1 2 := by
  set z₁ := 1 - exp (-t₁) with hz₁
  set z₂ := 1 - exp (-t₂) with hz₂
  have hz₁0 : 0 < z₁ := by have := exp_lt_one_iff.2 (by linarith : -t₁ < 0); linarith
  have hz₁1 : z₁ < 1 := by have := exp_pos (-t₁); linarith
  have hz₂0 : 0 < z₂ := by have := exp_lt_one_iff.2 (by linarith : -t₂ < 0); linarith
  have hz₂1 : z₂ < 1 := by have := exp_pos (-t₂); linarith
  set x₁ := γ₁ * z₁
  set x₂ := (1 - γ₁) * z₂
  -- `γ₁` lies in the open interval `(x₁, 1 - x₂)`; move it to the midpoint of `(x₁, γ₁)`
  have hx₁ : x₁ < γ₁ := by nlinarith
  have hx₂ : x₂ < 1 - γ₁ := by nlinarith
  set γ' := (x₁ + γ₁) / 2 with hγ'
  have hγ'lo : x₁ < γ' := by linarith
  have hγ'hi : γ' < γ₁ := by linarith
  have hx₁0 : 0 < x₁ := mul_pos hγ₀ hz₁0
  have hx₂0 : 0 < x₂ := mul_pos (by linarith) hz₂0
  -- the new lengths: `z₁' = x₁/γ'`, `z₂' = x₂/(1 - γ')`
  have hγ'0 : 0 < γ' := by linarith
  have hγ'1 : γ' < 1 := by linarith
  set w₁ := 1 - x₁ / γ'
  set w₂ := 1 - x₂ / (1 - γ')
  have hw₁0 : 0 < w₁ := by
    have : x₁ / γ' < 1 := (div_lt_one hγ'0).2 hγ'lo
    linarith
  have hw₁1 : w₁ < 1 := by have := div_pos hx₁0 hγ'0; linarith
  have hw₂0 : 0 < w₂ := by
    have : x₂ / (1 - γ') < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have hw₂1 : w₂ < 1 := by have := div_pos hx₂0 (by linarith : (0:ℝ) < 1 - γ'); linarith
  refine ⟨γ', -log w₁, -log w₂, hγ'hi.ne, hγ'0, hγ'1, by linarith [log_neg hw₁0 hw₁1],
    by linarith [log_neg hw₂0 hw₂1], fun r r' s s' ℓ₁ ℓ₂ ℓ₁' ℓ₂' p p' => ?_⟩
  obtain ⟨⟨g1, g2, g3⟩, -⟩ := diamond4_cf r s γ₁ t₁ t₂ ℓ₁ ℓ₂ p
  obtain ⟨⟨k1, k2, k3⟩, -⟩ := diamond4_cf r' s' γ' (-log w₁) (-log w₂) ℓ₁' ℓ₂' p'
  simp only [neg_neg, exp_log hw₁0, exp_log hw₂0] at k1 k2 k3
  have hX₁ : γ' * (1 - w₁) = x₁ := by
    simp only [w₁]; field_simp; ring
  have hX₂ : (1 - γ') * (1 - w₂) = x₂ := by
    have : (1 : ℝ) - γ' ≠ 0 := by linarith
    simp only [w₂]; field_simp; ring
  rw [hX₁, hX₂] at k1 k2 k3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Snaq
