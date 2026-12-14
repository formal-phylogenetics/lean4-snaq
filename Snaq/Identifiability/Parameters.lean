module

public import Snaq.Identifiability.Defs
public import Snaq.Components.Pairs
import Snaq.Identifiability.Inversion
import Phylogenetics.ForMathlib.Analysis.AnalyticZeroSet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Identifiability of branch lengths and inheritance probabilities on `n` taxa (main text;
S1 Text, §3.2-3.3)

The main text: "If `n ≥ 5` ... If `k ≥ 5`, all the parameters are identifiable. If `k ≤ 3`,
parameters are not identifiable. If `k = 4`, parameters are identifiable if either `n₀ ≥ 2` (or
`n₂`, symmetrically), or if both `n₁` and `n₃ ≥ 2` ... a good diamond. Parameters are not all
identifiable in the remaining 2 cases, which we call bad diamonds I and II." "Practical
consequences": for a good triangle "we enforced `t₁₂ = 0` to make the other 6 parameters
identifiable"; for bad diamonds I the composite parameters `γ(1 - e^{-t₀})` and
`(1-γ)(1 - e^{-t₁})` are identifiable; for bad diamonds II "we set `t₁₃ = 0` and kept the other 5
parameters". S1 Text, §3.2, adds which lengths are irrelevant, and §3.3 extends the results to
level-1 networks with several hybridizations through transformed branch lengths.

The quartet CFs of `N` depend on the parameters of the cycle `Ω` through its inheritance probability
`Ω.γ`, its edge lengths `Ω.edgeLen m` and, for each component with two taxa or more, the separations
of its pairs of taxa `Snaq.cyclePairSep Ω i a b` (`Snaq.quartetCF_eq_pairCycleCF`). The separation
of a pair is the paper's transformed length `t̃₁ᵢ = -log π` of the edge to the component (S1 Text,
§3.3); for a pair of an attached tree whose path meets at its root, `π = e^{-t₁ᵢ}`. The statements
below are about these quantities, for every rooting and for level-1 networks with any number of
hybridizations; the positions and lengths are as in `Snaq.Identifiability.Detection` (the paper's
`n₀, …, n_{k-2}` at positions `1, …, k-1`, the hybrid component at `0`).

The paper establishes the identifiability results by counting algebraically independent equations
with Macaulay2 (S1 Text, §3.1), which gives finitely many solutions, not uniqueness (E11). The proofs
here identify the parameters from explicit quartet CFs. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real

universe u

local notation "PNet" => Phylogenetics.Net

variable {X : Type u} [DecidableEq X]

/-! ### `k ≥ 5` and `k = 4`: identifiable -/

/-- **For `k ≥ 5` all the parameters are identifiable** (`snaq:paramsN`, `snaq:parK`; main text;
S1 Text, §3.2-3.3): two networks under A1 with cycles of the same components and the same quartet
CFs have the same inheritance probability, the same lengths of the tree edges of the cycle, the
same lengths of the hybrid edges if the hybrid component has two taxa or more, and the same
separation of every pair of taxa of a component.

The paper counts algebraically independent equations with Macaulay2 (S1 Text, §3.1-3.2); the
argument here inverts explicit CFs, one taxon `tᵢ` of each component at position `i`, following the
steps of S1 Text for `k = 5`. (1) The tree edges `w_m`, `2 ≤ m ≤ d - 3`: the quartet of the
components at `m - 1, m, m + 1, m + 2` has CF `1 - (2/3) x_m` (`Snaq.pcf_tree`). (2) `γ` and `w₁`:
`CF(t₀t₃|t₁t₂) - CF(t₀t₂|t₁t₃) = (1-γ)(1 - x₂)` and `CF(t₀t₁|t₂t₃) - CF(t₀t₂|t₁t₃) = γ(1 - x₁)`
(`Snaq.pcf_hyb_diffs`). (3) `w_{d-2}`: the same difference for the hybrid component and the
components at `d - 3, d - 2, d - 1` is `(1-γ)(1 - x_{d-2})`. (4) The separations, and the hybrid
edges from a pair of the hybrid component, by `Snaq.identify_rest`. -/
theorem cycle_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : 5 ≤ Ω.size)
    (N₂ : PNet X) (Ω₂ : N₂.Cycle) (hA₂ : A1 N₂) (hc : Ω₂.components = Ω.components)
    (h : SameCFs N N₂) :
    Ω₂.γ = Ω.γ ∧ (∀ m, 1 ≤ m → m ≤ Ω.size - 2 → Ω₂.edgeLen m = Ω.edgeLen m) ∧
      (2 ≤ #(Ω.component 0) →
        Ω₂.edgeLen 0 = Ω.edgeLen 0 ∧ Ω₂.edgeLen (Ω.size - 1) = Ω.edgeLen (Ω.size - 1)) ∧
      ∀ i < Ω.size, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        cyclePairSep Ω₂ i a b = cyclePairSep Ω i a b := by
  have hN := hA.1
  have hN₂ := hA₂.1
  have hR := hA.2.1
  set d := Ω.size with hd
  have ht : ∀ i, i < d → ∃ t, t ∈ Ω.component i := fun i hi => component_nonempty Ω hN hR hi
  obtain ⟨hγ₀, hγ₁⟩ := gamma_mem_of_A1 Ω hA
  have hxlt : ∀ m, 1 ≤ m → m ≤ d - 2 → exp (-Ω.edgeLen m) < 1 := fun m h1 h2 =>
    exp_neg_lt_one (edgeLen_pos_of_A1 Ω hA.2.2.1 h1 h2)
  have hsucc : ∀ (w : ℕ → ℝ) (a b : ℕ), b = a + 1 → pathLen w a b = w a := fun w a b hb => by
    rw [hb, pathLen_succ]
  -- (1) the tree edges between the components `1, …, d - 1`
  have hmid : ∀ m, 2 ≤ m → m ≤ d - 3 → Ω₂.edgeLen m = Ω.edgeLen m := by
    intro m hm2 hm3
    obtain ⟨t₀, ht₀⟩ := ht (m - 1) (by omega)
    obtain ⟨t₁, ht₁⟩ := ht m (by omega)
    obtain ⟨t₂, ht₂⟩ := ht (m + 1) (by omega)
    obtain ⟨t₃, ht₃⟩ := ht (m + 2) (by omega)
    have E := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := m - 1) (p₁ := m) (p₂ := m + 1)
      (p₃ := m + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ht₀ ht₁ ht₂ ht₃
    rw [pcf_tree _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      pcf_tree _ _ _ _ (by omega) (by omega) (by omega) (by omega), pathLen_succ,
      pathLen_succ] at E
    exact neg_injective (exp_injective (by linarith))
  -- (2) `γ` and `w₁`, from the components `0, 1, 2, 3`
  obtain ⟨t₀, ht₀⟩ := ht 0 (by omega)
  obtain ⟨t₁, ht₁⟩ := ht 1 (by omega)
  obtain ⟨t₂, ht₂⟩ := ht 2 (by omega)
  obtain ⟨t₃, ht₃⟩ := ht 3 (by omega)
  have eA := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 1) (p₂ := 2) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) ht₀ ht₁ ht₂ ht₃
  have eB := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 2) (p₂ := 1) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) ht₀ ht₂ ht₁ ht₃
  have eC := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 3) (p₂ := 1) (p₃ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) ht₀ ht₃ ht₁ ht₂
  obtain ⟨dA, dC⟩ := pcf_hyb_diffs d (by omega) Ω.γ Ω.edgeLen 0
  obtain ⟨dA₂, dC₂⟩ := pcf_hyb_diffs d (by omega) Ω₂.γ Ω₂.edgeLen 0
  have hx1 := hxlt 1 le_rfl (by omega)
  have hx2 := hxlt 2 (by norm_num) (by omega)
  have hw2 := hmid 2 le_rfl (by omega)
  have XA : Ω₂.γ * (1 - exp (-Ω₂.edgeLen 1)) = Ω.γ * (1 - exp (-Ω.edgeLen 1)) := by linarith
  have YC : (1 - Ω₂.γ) * (1 - exp (-Ω₂.edgeLen 2)) = (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) := by
    linarith
  have hγ : Ω₂.γ = Ω.γ := by
    rw [hw2] at YC
    have := mul_right_cancel₀ (by linarith : (1 - exp (-Ω.edgeLen 2)) ≠ 0) YC
    linarith
  have hw1 : Ω₂.edgeLen 1 = Ω.edgeLen 1 := by
    rw [hγ] at XA
    have := mul_left_cancel₀ hγ₀.ne' XA
    exact neg_injective (exp_injective (by linarith))
  -- (3) `w_{d-2}`, from the hybrid component and the components `d - 3, d - 2, d - 1`
  have hwl : Ω₂.edgeLen (d - 2) = Ω.edgeLen (d - 2) := by
    obtain ⟨s₁, hs₁⟩ := ht (d - 3) (by omega)
    obtain ⟨s₂, hs₂⟩ := ht (d - 2) (by omega)
    obtain ⟨s₃, hs₃⟩ := ht (d - 1) (by omega)
    have fB := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := d - 2) (p₂ := d - 3)
      (p₃ := d - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ht₀ hs₂ hs₁ hs₃
    have fC := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := d - 1) (p₂ := d - 3)
      (p₃ := d - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ht₀ hs₃ hs₁ hs₂
    rw [pcf_hyb_b _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      pcf_hyb_b _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      hsucc _ (d - 2) (d - 1) (by omega), hsucc _ (d - 2) (d - 1) (by omega), hγ] at fB
    rw [pcf_hyb_c _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      pcf_hyb_c _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      hsucc _ (d - 2) (d - 1) (by omega), hsucc _ (d - 2) (d - 1) (by omega), hγ] at fC
    have e : (1 - Ω.γ) * exp (-Ω₂.edgeLen (d - 2)) = (1 - Ω.γ) * exp (-Ω.edgeLen (d - 2)) := by
      linarith
    exact neg_injective (exp_injective (mul_left_cancel₀ (by linarith) e))
  have hw : ∀ m, 1 ≤ m → m ≤ d - 2 → Ω₂.edgeLen m = Ω.edgeLen m := fun m h1 h2 => by
    rcases Nat.lt_or_ge m 2 with hm | hm
    · obtain rfl : m = 1 := by omega
      exact hw1
    · rcases Nat.lt_or_ge m (d - 2) with hm' | hm'
      · exact hmid m hm (by omega)
      · obtain rfl : m = d - 2 := by omega
        exact hwl
  -- (4) the separations and the hybrid edges
  obtain ⟨hhyb, hsep⟩ := identify_rest Ω Ω₂ hA hA₂ hc h (by omega) hγ hw
  exact ⟨hγ, hw, hhyb, hsep⟩

/-- The quantity whose vanishing makes the parameters of a 4-cycle with two taxa below its hybrid
node degenerate (`Snaq.fourCycle_identifiable_of_opposite`, `Snaq.badDiamond2_identifiable`):
`D = (1-γ)((1 - e^{-w₂}) + (1 - e^{-w₃})) - γ((1 - e^{-w₀}) + (1 - e^{-w₁}))`, the edges of the
cycle being `w₀` (hybrid edge of `γ`), `w₁`, `w₂`, `w₃` (hybrid edge of `1 - γ`). -/
def diamondD (γ w₀ w₁ w₂ w₃ : ℝ) : ℝ :=
  (1 - γ) * ((1 - exp (-w₂)) + (1 - exp (-w₃))) - γ * ((1 - exp (-w₀)) + (1 - exp (-w₁)))

/-- **A good diamond with a large component next to a hybrid edge is identifiable**
(`snaq:paramsN`, `snaq:parK`; main text; S1 Text, §3.2): for `k = 4`, if `n₀ ≥ 2` or `n₂ ≥ 2` (the
components at positions `1` and `3`, next to the hybrid edges), the parameters are identifiable as
for `k ≥ 5`, for every parameter under A1.

The argument inverts explicit CFs (the paper's is a count of independent equations). With one
taxon `tᵢ` of each component, `x = γ(1 - x₁)` and `y = (1-γ)(1 - x₂)` are the differences of
`Snaq.pcf_hyb_diffs`. For a pair `u, u'` at position `1`, `CF(uu'|t₂t₃) = 1 - (2/3) π x₁`
(`Snaq.pcf_pair_low`) and `CF(uu'|t₀t₂) = 1 - (2/3) π (γ + (1-γ) x₁)` (`Snaq.pcf_pair_hyb_low`):
their difference gives `π x`, so `π`, then `x₁` (`π > 0`, `Snaq.cyclePairSep_pos`), `γ` and `x₂`.
A pair at position `3` gives `π x₂` and `π y` in the same way (`Snaq.pcf_pair_high`,
`Snaq.pcf_pair_hyb_high`). The separations and the hybrid edges follow by
`Snaq.identify_rest`. -/
theorem fourCycle_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 4)
    (hgood : 2 ≤ #(Ω.component 1) ∨ 2 ≤ #(Ω.component 3))
    (N₂ : PNet X) (Ω₂ : N₂.Cycle) (hA₂ : A1 N₂) (hc : Ω₂.components = Ω.components)
    (h : SameCFs N N₂) :
    Ω₂.γ = Ω.γ ∧ Ω₂.edgeLen 1 = Ω.edgeLen 1 ∧ Ω₂.edgeLen 2 = Ω.edgeLen 2 ∧
      (2 ≤ #(Ω.component 0) → Ω₂.edgeLen 0 = Ω.edgeLen 0 ∧ Ω₂.edgeLen 3 = Ω.edgeLen 3) ∧
      ∀ i < 4, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        cyclePairSep Ω₂ i a b = cyclePairSep Ω i a b := by
  have hN := hA.1
  have hN₂ := hA₂.1
  have hR := hA.2.1
  have ht : ∀ i, i < 4 → ∃ t, t ∈ Ω.component i := fun i hi =>
    component_nonempty Ω hN hR (by omega)
  obtain ⟨hγ₀, hγ₁⟩ := gamma_mem_of_A1 Ω hA
  obtain ⟨hγ₀', hγ₁'⟩ := gamma_mem_of_A1 Ω₂ hA₂
  have hx1 := exp_neg_lt_one (edgeLen_pos_of_A1 Ω hA.2.2.1 (m := 1) le_rfl (by omega))
  have hx2 := exp_neg_lt_one (edgeLen_pos_of_A1 Ω hA.2.2.1 (m := 2) (by norm_num) (by omega))
  have hy1 := exp_neg_lt_one (edgeLen_pos_of_A1 Ω₂ hA₂.2.2.1 (m := 1) le_rfl
    (by rw [size_eq_of_components Ω hc]; omega))
  have hy2 := exp_neg_lt_one (edgeLen_pos_of_A1 Ω₂ hA₂.2.2.1 (m := 2) (by norm_num)
    (by rw [size_eq_of_components Ω hc]; omega))
  -- `x` and `y`
  obtain ⟨t₀, ht₀⟩ := ht 0 (by norm_num)
  obtain ⟨t₁, ht₁⟩ := ht 1 (by norm_num)
  obtain ⟨t₂, ht₂⟩ := ht 2 (by norm_num)
  obtain ⟨t₃, ht₃⟩ := ht 3 (by norm_num)
  have eA := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 1) (p₂ := 2) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) ht₀ ht₁ ht₂ ht₃
  have eB := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 2) (p₂ := 1) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) ht₀ ht₂ ht₁ ht₃
  have eC := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 3) (p₂ := 1) (p₃ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) ht₀ ht₃ ht₁ ht₂
  obtain ⟨dA, dC⟩ := pcf_hyb_diffs Ω.size (by omega) Ω.γ Ω.edgeLen 0
  obtain ⟨dA₂, dC₂⟩ := pcf_hyb_diffs Ω.size (by omega) Ω₂.γ Ω₂.edgeLen 0
  have XA : Ω₂.γ * (1 - exp (-Ω₂.edgeLen 1)) = Ω.γ * (1 - exp (-Ω.edgeLen 1)) := by linarith
  have YC : (1 - Ω₂.γ) * (1 - exp (-Ω₂.edgeLen 2)) = (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) := by
    linarith
  have p12 : ∀ w : ℕ → ℝ, pathLen w 1 2 = w 1 := fun w => pathLen_succ w 1
  have p23 : ∀ w : ℕ → ℝ, pathLen w 2 3 = w 2 := fun w => pathLen_succ w 2
  -- `γ`, `w₁`, `w₂` from a pair next to a hybrid edge
  have hmain : Ω₂.γ = Ω.γ ∧ Ω₂.edgeLen 1 = Ω.edgeLen 1 ∧ Ω₂.edgeLen 2 = Ω.edgeLen 2 := by
    rcases hgood with h1 | h3
    · obtain ⟨u, hu, u', hu', huu⟩ := one_lt_card.1 h1
      have Ea := sameCF_pair h hN hN₂ Ω Ω₂ hc (r := 1) (j := 2) (k := 3) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hu hu' huu ht₂ ht₃
      have Eb := sameCF_pair h hN hN₂ Ω Ω₂ hc (r := 1) (j := 0) (k := 2) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hu hu' huu ht₀ ht₂
      rw [pcf_pair_low _ _ _ _ le_rfl (by norm_num) (by norm_num),
        pcf_pair_low _ _ _ _ le_rfl (by norm_num) (by norm_num), p12, p12] at Ea
      rw [pcf_pair_hyb_low _ _ _ _ le_rfl (by norm_num) (by omega),
        pcf_pair_hyb_low _ _ _ _ le_rfl (by norm_num) (by omega), p12, p12] at Eb
      have hq := cyclePairSep_pos Ω hN hA.weak (by omega) hu hu' huu
      set q := cyclePairSep Ω 1 u u'
      set q' := cyclePairSep Ω₂ 1 u u'
      -- `q x = q' x`, so `q = q'`
      have hX : 0 < Ω.γ * (1 - exp (-Ω.edgeLen 1)) := mul_pos hγ₀ (by linarith)
      have e1 : q' * (Ω.γ * (1 - exp (-Ω.edgeLen 1))) = q * (Ω.γ * (1 - exp (-Ω.edgeLen 1))) := by
        linear_combination (3 / 2 : ℝ) * Eb - (3 / 2 : ℝ) * Ea - q' * XA
      have hqq := mul_right_cancel₀ hX.ne' e1
      have hw1 : Ω₂.edgeLen 1 = Ω.edgeLen 1 := by
        rw [hqq] at Ea
        exact neg_injective (exp_injective (mul_left_cancel₀ hq.ne' (by linarith)))
      rw [hw1] at XA
      have hγ := mul_right_cancel₀ (by linarith : (1 - exp (-Ω.edgeLen 1)) ≠ 0) XA
      rw [hγ] at YC
      refine ⟨hγ, hw1, neg_injective (exp_injective ?_)⟩
      have := mul_left_cancel₀ (by linarith : (1 - Ω.γ) ≠ 0) YC
      linarith
    · obtain ⟨u, hu, u', hu', huu⟩ := one_lt_card.1 h3
      have Ea := sameCF_pair h hN hN₂ Ω Ω₂ hc (r := 3) (j := 1) (k := 2) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hu hu' huu ht₁ ht₂
      have Eb := sameCF_pair h hN hN₂ Ω Ω₂ hc (r := 3) (j := 0) (k := 2) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hu hu' huu ht₀ ht₂
      rw [pcf_pair_high _ _ _ _ le_rfl (by norm_num) (by norm_num),
        pcf_pair_high _ _ _ _ le_rfl (by norm_num) (by norm_num), p23, p23] at Ea
      rw [pcf_pair_hyb_high _ _ _ _ (by norm_num) (by norm_num) (by omega),
        pcf_pair_hyb_high _ _ _ _ (by norm_num) (by norm_num) (by omega), p23, p23] at Eb
      have hq := cyclePairSep_pos Ω hN hA.weak (by omega) hu hu' huu
      set q := cyclePairSep Ω 3 u u'
      set q' := cyclePairSep Ω₂ 3 u u'
      have hY : 0 < (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) := mul_pos (by linarith) (by linarith)
      have e1 : q' * ((1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2))) =
          q * ((1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2))) := by
        linear_combination (3 / 2 : ℝ) * Eb - (3 / 2 : ℝ) * Ea - q' * YC
      have hqq := mul_right_cancel₀ hY.ne' e1
      have hw2 : Ω₂.edgeLen 2 = Ω.edgeLen 2 := by
        rw [hqq] at Ea
        exact neg_injective (exp_injective (mul_left_cancel₀ hq.ne' (by linarith)))
      rw [hw2] at YC
      have hγ' := mul_right_cancel₀ (by linarith : (1 - exp (-Ω.edgeLen 2)) ≠ 0) YC
      have hγ : Ω₂.γ = Ω.γ := by linarith
      rw [hγ] at XA
      refine ⟨hγ, neg_injective (exp_injective ?_), hw2⟩
      have := mul_left_cancel₀ hγ₀.ne' XA
      linarith
  obtain ⟨hγ, hw1, hw2⟩ := hmain
  have hw : ∀ m, 1 ≤ m → m ≤ Ω.size - 2 → Ω₂.edgeLen m = Ω.edgeLen m := fun m h1 h2 => by
    rcases Nat.lt_or_ge m 2 with hm | hm
    · obtain rfl : m = 1 := by omega
      exact hw1
    · obtain rfl : m = 2 := by omega
      exact hw2
  obtain ⟨hhyb, hsep⟩ := identify_rest Ω Ω₂ hA hA₂ hc h (by omega) hγ hw
  rw [hk] at hhyb hsep
  exact ⟨hγ, hw1, hw2, hhyb, hsep⟩

/-- **A good diamond with large opposite components is generically identifiable**
(`snaq:paramsN`, `snaq:parK`; main text, "or if both `n₁` and `n₃ ≥ 2`"): for `k = 4`, if the
hybrid component and the component opposite the hybrid node have two taxa or more, the parameters
are identifiable wherever `diamondD ≠ 0`, a set whose complement is null
(`Snaq.diamondD_null`); where `diamondD = 0` and the components next to the hybrid edges have one
taxon, they are not (`Snaq.fourCycle_not_identifiable_of_diamondD`).

The argument (the formalization's own; the paper counts equations): take `h, h'` in the hybrid
component, `b, b'` at position `2`, `a` at `1` and `c` at `3`. The CF differences of `h, a, b, c` give
`x = γ(1 - x₁)` and `y = (1-γ)(1 - x₂)`; `CF(bb'|ac) = 1 - (2/3) π₂` gives `π₂`, which is positive
(`Snaq.cyclePairSep_pos`); the quartets
`hh'|ab`, `hh'|ac`, `hh'|bc` give `F₁₂, F₁₃, F₂₃` (`Snaq.pcf_hybPair`) and `hh'|bb'` gives `π₂ H`
(`Snaq.pcf_hybPair_pair`). Eliminating `π₀ γ² x₀` and `π₀ (1-γ)² x₃` gives two equations in `γ` and
`π₀` (`Snaq.gd_identity`), and eliminating `π₀` an equation `(γ - G) π₀ x³ y³ D = 0` for any
candidate `G` (`Snaq.gd_gamma`): `γ` is determined where `D ≠ 0`, then `x₁, x₂`, and the rest by
`Snaq.identify_rest`. -/
theorem fourCycle_identifiable_of_opposite (N : PNet X) (Ω : N.Cycle) (hA : A1 N)
    (hk : Ω.size = 4) (h0 : 2 ≤ #(Ω.component 0)) (h2 : 2 ≤ #(Ω.component 2))
    (hD : diamondD Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) (Ω.edgeLen 3) ≠ 0)
    (N₂ : PNet X) (Ω₂ : N₂.Cycle) (hA₂ : A1 N₂) (hc : Ω₂.components = Ω.components)
    (h : SameCFs N N₂) :
    Ω₂.γ = Ω.γ ∧ (∀ m < 4, Ω₂.edgeLen m = Ω.edgeLen m) ∧
      ∀ i < 4, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        cyclePairSep Ω₂ i a b = cyclePairSep Ω i a b := by
  have hN := hA.1
  have hN₂ := hA₂.1
  have hR := hA.2.1
  obtain ⟨hγ₀, hγ₁⟩ := gamma_mem_of_A1 Ω hA
  have hx1 := exp_neg_lt_one (edgeLen_pos_of_A1 Ω hA.2.2.1 (m := 1) le_rfl (by omega))
  have hx2 := exp_neg_lt_one (edgeLen_pos_of_A1 Ω hA.2.2.1 (m := 2) (by norm_num) (by omega))
  obtain ⟨p, hp, p', hp', hpp⟩ := one_lt_card.1 h0
  obtain ⟨b, hb, b', hb', hbb⟩ := one_lt_card.1 h2
  obtain ⟨a, ha⟩ := component_nonempty Ω hN hR (i := 1) (by omega)
  obtain ⟨c, hc3⟩ := component_nonempty Ω hN hR (i := 3) (by omega)
  -- `x` and `y`
  have eA := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 1) (p₂ := 2) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) hp ha hb hc3
  have eB := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 2) (p₂ := 1) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) hp hb ha hc3
  have eC := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 3) (p₂ := 1) (p₃ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) hp hc3 ha hb
  obtain ⟨dA, dC⟩ := pcf_hyb_diffs Ω.size (by omega) Ω.γ Ω.edgeLen 0
  obtain ⟨dA₂, dC₂⟩ := pcf_hyb_diffs Ω.size (by omega) Ω₂.γ Ω₂.edgeLen 0
  have XA : Ω₂.γ * (1 - exp (-Ω₂.edgeLen 1)) = Ω.γ * (1 - exp (-Ω.edgeLen 1)) := by linarith
  have YC : (1 - Ω₂.γ) * (1 - exp (-Ω₂.edgeLen 2)) = (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) := by
    linarith
  -- the separation of `b, b'`
  have E2 := sameCF_pair h hN hN₂ Ω Ω₂ hc (r := 2) (j := 1) (k := 3) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hb hb' hbb ha hc3
  rw [pcf_pair_mid _ _ _ _ le_rfl (by norm_num) (by norm_num),
    pcf_pair_mid _ _ _ _ le_rfl (by norm_num) (by norm_num)] at E2
  have hπ₂ : cyclePairSep Ω₂ 2 b b' = cyclePairSep Ω 2 b b' := by linarith
  have hπ₂pos := cyclePairSep_pos Ω hN hA.weak (by omega) hb hb' hbb
  have hπ₀pos := cyclePairSep_pos Ω hN hA.weak (by omega) hp hp' hpp
  -- the pair `h, h'` with single taxa, and with `b, b'`
  have E12 := sameCF_pair h hN hN₂ Ω Ω₂ hc (r := 0) (j := 1) (k := 2) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hp' hpp ha hb
  have E13 := sameCF_pair h hN hN₂ Ω Ω₂ hc (r := 0) (j := 1) (k := 3) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hp' hpp ha hc3
  have E23 := sameCF_pair h hN hN₂ Ω Ω₂ hc (r := 0) (j := 2) (k := 3) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hp' hpp hb hc3
  have EH := sameCF_two h hN hN₂ Ω Ω₂ hc (r := 0) (s := 2) (by norm_num) (by omega) (by omega)
    hp hp' hpp hb hb' hbb
  rw [hk, pcf_hybPair _ _ _ _ le_rfl (by norm_num) (by norm_num),
    pcf_hybPair _ _ _ _ le_rfl (by norm_num) (by norm_num)] at E12
  rw [hk, pcf_hybPair _ _ _ _ le_rfl (by norm_num) (by norm_num),
    pcf_hybPair _ _ _ _ le_rfl (by norm_num) (by norm_num)] at E13
  rw [hk, pcf_hybPair _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
    pcf_hybPair _ _ _ _ (by norm_num) (by norm_num) (by norm_num)] at E23
  rw [hk, pcf_hybPair_pair _ _ _ _ (by norm_num) (by norm_num),
    pcf_hybPair_pair _ _ _ _ (by norm_num) (by norm_num)] at EH
  simp only [ite_true, show (2 : ℕ) ≠ 0 by norm_num, ite_false, hπ₂] at EH
  obtain ⟨p01, p02, p12, p13, p23, p24, p34⟩ := exp_pathLen_four Ω.edgeLen
  obtain ⟨q01, q02, q12, q13, q23, q24, q34⟩ := exp_pathLen_four Ω₂.edgeLen
  rw [p01, p24, p12, q01, q24, q12] at E12
  rw [p01, p34, p13, q01, q34, q13] at E13
  rw [p02, p34, p23, q02, q34, q23] at E23
  rw [p02, p24, q02, q24] at EH
  set g := Ω.γ
  set g' := Ω₂.γ
  set x0 := exp (-Ω.edgeLen 0)
  set x1 := exp (-Ω.edgeLen 1)
  set x2 := exp (-Ω.edgeLen 2)
  set x3 := exp (-Ω.edgeLen 3)
  set y0 := exp (-Ω₂.edgeLen 0)
  set y1 := exp (-Ω₂.edgeLen 1)
  set y2 := exp (-Ω₂.edgeLen 2)
  set y3 := exp (-Ω₂.edgeLen 3)
  set W := cyclePairSep Ω 0 p p'
  set V := cyclePairSep Ω₂ 0 p p'
  set π₂ := cyclePairSep Ω 2 b b'
  -- the observables
  have hF12 : V * (g' ^ 2 * y0 + (1 - g') ^ 2 * (y2 * y3) + g' * (1 - g') * (3 - y1)) =
      W * (g ^ 2 * x0 + (1 - g) ^ 2 * (x2 * x3) + g * (1 - g) * (3 - x1)) := by linarith
  have hF13 : V * (g' ^ 2 * y0 + (1 - g') ^ 2 * y3 + g' * (1 - g') * (3 - y1 * y2)) =
      W * (g ^ 2 * x0 + (1 - g) ^ 2 * x3 + g * (1 - g) * (3 - x1 * x2)) := by linarith
  have hF23 : V * (g' ^ 2 * (y0 * y1) + (1 - g') ^ 2 * y3 + g' * (1 - g') * (3 - y2)) =
      W * (g ^ 2 * (x0 * x1) + (1 - g) ^ 2 * x3 + g * (1 - g) * (3 - x2)) := by linarith
  have hH : V * (g' ^ 2 * (y0 * y1) + (1 - g') ^ 2 * (y2 * y3) + 2 * g' * (1 - g')) =
      W * (g ^ 2 * (x0 * x1) + (1 - g) ^ 2 * (x2 * x3) + 2 * g * (1 - g)) := by
    have e : π₂ * (V * (g' ^ 2 * (y0 * y1) + (1 - g') ^ 2 * (y2 * y3) + 2 * g' * (1 - g'))) =
        π₂ * (W * (g ^ 2 * (x0 * x1) + (1 - g) ^ 2 * (x2 * x3) + 2 * g * (1 - g))) := by
      linear_combination (3 / 2 : ℝ) * EH
    exact mul_left_cancel₀ hπ₂pos.ne' e
  -- `γ`
  obtain ⟨i1, i2⟩ := gd_identity g' y0 y1 y2 y3 V
  rw [hF12, hF13, hF23, XA, YC] at i1
  rw [hF12, hF13, hF23, hH, XA, YC] at i2
  have key := gd_gamma g x0 x1 x2 x3 W g' V i1 i2
  have hX : g * (1 - x1) ≠ 0 := (mul_pos hγ₀ (by linarith)).ne'
  have hY : (1 - g) * (1 - x2) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  have hγ : g' = g := by
    rcases mul_eq_zero.1 key with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · rcases mul_eq_zero.1 h'' with h''' | h'''
        · rcases mul_eq_zero.1 h''' with h4 | h4
          · linarith
          · exact absurd h4 hπ₀pos.ne'
        · exact absurd h''' (pow_ne_zero _ hX)
      · exact absurd h'' (pow_ne_zero _ hY)
    · exact absurd h' hD
  have hw1 : Ω₂.edgeLen 1 = Ω.edgeLen 1 := by
    rw [hγ] at XA
    have := mul_left_cancel₀ hγ₀.ne' XA
    exact neg_injective (exp_injective (by linarith))
  have hw2 : Ω₂.edgeLen 2 = Ω.edgeLen 2 := by
    rw [hγ] at YC
    have := mul_left_cancel₀ (by linarith : (1 - g) ≠ 0) YC
    exact neg_injective (exp_injective (by linarith))
  have hw : ∀ m, 1 ≤ m → m ≤ Ω.size - 2 → Ω₂.edgeLen m = Ω.edgeLen m := fun m h1 h2 => by
    rcases Nat.lt_or_ge m 2 with hm | hm
    · obtain rfl : m = 1 := by omega
      exact hw1
    · obtain rfl : m = 2 := by omega
      exact hw2
  obtain ⟨hhyb, hsep⟩ := identify_rest Ω Ω₂ hA hA₂ hc h (by omega) hγ hw
  obtain ⟨hw0, hw3⟩ := hhyb h0
  rw [hk] at hw3 hsep
  refine ⟨hγ, fun m hm => ?_, hsep⟩
  interval_cases m
  · exact hw0
  · exact hw1
  · exact hw2
  · exact hw3

/-- **The set where `diamondD` vanishes is null** (the generic sense of the paper): in the
coordinates `(γ, w₀, w₁, w₂, w₃)`. `diamondD` is analytic and nonzero at `(0, 0, 0, 1, 0)`
(`AnalyticOnNhd.volume_setOf_eq_zero`). -/
theorem diamondD_null :
    MeasureTheory.volume {v : Fin 5 → ℝ | diamondD (v 0) (v 1) (v 2) (v 3) (v 4) = 0} = 0 := by
  refine AnalyticOnNhd.volume_setOf_eq_zero (fun v _ => ?_) ⟨![0, 0, 0, 1, 0], ?_⟩
  · have hc : ∀ i : Fin 5, AnalyticAt ℝ (fun v : Fin 5 → ℝ => v i) v := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).analyticAt v
    have he : ∀ i : Fin 5, AnalyticAt ℝ (fun v : Fin 5 → ℝ => 1 - exp (-v i)) v := fun i =>
      analyticAt_const.sub (analyticAt_rexp.comp (hc i).neg)
    exact ((analyticAt_const.sub (hc 0)).mul ((he 3).add (he 4))).sub
      ((hc 0).mul ((he 1).add (he 2)))
  · have h1 : exp (-1 : ℝ) < 1 := exp_lt_one_iff.2 (by norm_num)
    simp only [diamondD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, neg_zero,
      exp_zero, sub_self, sub_zero, zero_mul, one_mul, add_zero]
    linarith

/-- **Where `diamondD` vanishes, a diamond with large hybrid and opposite components and one taxon
next to the hybrid edges is not identifiable**: such a network with all edges of positive length
has the quartet CFs of a network under A1 with a cycle of the same components and another
inheritance probability. -/
theorem fourCycle_not_identifiable_of_diamondD (N : PNet X) (Ω : N.Cycle) (hA : A1Pos N)
    (hk : Ω.size = 4) (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1)
    (hD : diamondD Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) (Ω.edgeLen 3) = 0) :
    NotIdentifiable N Ω := by
  sorry

/-! ### Bad diamond I -/

/-- **Bad diamond I: the CFs are functions of `x`, `y` and the separations of the large
component** (`snaq:practical`, `snaq:par5` on `n` taxa; S1 Text, §3.1: "The quartet CFs can be
expressed in terms of the following 3 parameters only ... `x = γ(1 - e^{-t₀})`,
`y = (1-γ)(1 - e^{-t₁})` and `t₁₁`"). In a bad diamond I (`k = 4`, `n₁ ≥ 2` at position `2`, the
other components of one taxon), two networks with the same `x`, `y` and separations of the pairs of
the large component have the same CF on every set of four taxa with at most two in each
component. The argument: both CFs are `Snaq.pairCycleCF` with the same separations; the lineage of
the hybrid component, alone there, sees as the internal path of its quartet tree the edge `w₁` on
the side of `γ`, `w₂` on the other side, or no edge, and the CF reads `γ(1 - x₁)` and
`(1-γ)(1 - x₂)` only (`Snaq.badDiamond1_hybSum`). -/
theorem badDiamond1_reparam (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup) (N₂ : PNet X)
    (Ω₂ : N₂.Cycle) (hN₂ : N₂.leaves.Nodup) (hk : Ω.size = 4) (h0 : #(Ω.component 0) = 1)
    (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1)
    (hc : Ω₂.components = Ω.components)
    (hx : Ω₂.γ * (1 - exp (-Ω₂.edgeLen 1)) = Ω.γ * (1 - exp (-Ω.edgeLen 1)))
    (hy : (1 - Ω₂.γ) * (1 - exp (-Ω₂.edgeLen 2)) = (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)))
    (hπ : ∀ a ∈ Ω.component 2, ∀ b ∈ Ω.component 2, a ≠ b →
      cyclePairSep Ω₂ 2 a b = cyclePairSep Ω 2 a b)
    (x : Fin 4 → X) (hx_inj : Function.Injective x) (pos : Fin 4 → ℕ)
    (hpos : ∀ l, pos l < 4) (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = N₂.quartetCF (x 0) (x 1) (x 2) (x 3) := by
  have hS := size_eq_of_components Ω hc
  have hC := component_eq_of_components Ω hc
  -- one lineage at each of the positions `0, 1, 3`
  have hsingle : ∀ l l', l ≠ l' → pos l = pos l' → pos l = 2 := fun l l' hll hp => by
    by_contra h2
    have hcard : #(Ω.component (pos l)) = 1 := by
      have := hpos l
      interval_cases hpl : pos l
      · exact h0
      · exact h1
      · exact absurd rfl h2
      · exact h3
    obtain ⟨z, hz⟩ := card_eq_one.1 hcard
    have e1 := hmem l
    have e2 := hmem l'
    rw [hz] at e1
    rw [← hp, hz] at e2
    exact hll (hx_inj ((mem_singleton.1 e1).trans (mem_singleton.1 e2).symm))
  -- the same separations serve both networks: the pairs are at position `2`
  obtain ⟨ρ, hρN⟩ := exists_sep Ω x pos htwo
  have hρN₂ : ∀ l l', l < l' → pos l = pos l' →
      ρ (pos l) = cyclePairSep Ω₂ (pos l) (x l) (x l') := fun l l' hll hp => by
    have h2 := hsingle l l' hll.ne hp
    rw [hρN l l' hll hp, h2, hπ (x l) (h2 ▸ hmem l) (x l') (h2 ▸ hp ▸ hmem l')
      (hx_inj.ne hll.ne)]
  rw [quartetCF_eq_pairCycleCF N hN Ω x hx_inj pos (fun l => hk ▸ hpos l) hmem htwo ρ hρN,
    quartetCF_eq_pairCycleCF N₂ hN₂ Ω₂ x hx_inj pos (fun l => by rw [hS, hk]; exact hpos l)
      (fun l => by rw [hC]; exact hmem l) htwo ρ hρN₂, hS, hk]
  exact pairCycleCF_eq_of_hybSum (badDiamond1_hybSum pos hpos hsingle hx hy)

/-- **Bad diamond I: `x`, `y` and the separations of the large component are identifiable**
(`snaq:practical`; S1 Text, §3.1, on `n` taxa). The argument: with taxa `h, a, b, c` at the
positions `0, 1, 2, 3`, `CF(h a | b c) - CF(h b | a c) = x` and `CF(h c | a b) - CF(h b | a c) = y`
(`Snaq.pcf_hyb_diffs`); a pair `b, b'` of the large component gives `CF(b b' | a c) = 1 - (2/3) π`
(`Snaq.pcf_pair_mid`). -/
theorem badDiamond1_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 4)
    (h0 : #(Ω.component 0) = 1) (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1)
    (h2 : 2 ≤ #(Ω.component 2)) (N₂ : PNet X) (Ω₂ : N₂.Cycle) (hA₂ : A1 N₂)
    (hc : Ω₂.components = Ω.components) (h : SameCFs N N₂) :
    Ω₂.γ * (1 - exp (-Ω₂.edgeLen 1)) = Ω.γ * (1 - exp (-Ω.edgeLen 1)) ∧
      (1 - Ω₂.γ) * (1 - exp (-Ω₂.edgeLen 2)) = (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) ∧
      ∀ a ∈ Ω.component 2, ∀ b ∈ Ω.component 2, a ≠ b →
        cyclePairSep Ω₂ 2 a b = cyclePairSep Ω 2 a b := by
  obtain ⟨t, ht⟩ := card_eq_one.1 h0
  obtain ⟨a, ha⟩ := card_eq_one.1 h1
  obtain ⟨c, hc3⟩ := card_eq_one.1 h3
  have ht' : t ∈ Ω.component 0 := ht ▸ mem_singleton_self t
  have ha' : a ∈ Ω.component 1 := ha ▸ mem_singleton_self a
  have hc' : c ∈ Ω.component 3 := hc3 ▸ mem_singleton_self c
  obtain ⟨b, hb⟩ : (Ω.component 2).Nonempty := card_pos.1 (by omega)
  have hN := hA.1
  have hN₂ := hA₂.1
  have eA := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 1) (p₂ := 2) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) ht' ha' hb hc'
  have eB := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 2) (p₂ := 1) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) ht' hb ha' hc'
  have eC := sameCF_single h hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 3) (p₂ := 1) (p₃ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) ht' hc' ha' hb
  obtain ⟨dA, dC⟩ := pcf_hyb_diffs Ω.size (by omega) Ω.γ Ω.edgeLen 0
  obtain ⟨dA₂, dC₂⟩ := pcf_hyb_diffs Ω.size (by omega) Ω₂.γ Ω₂.edgeLen 0
  refine ⟨by linarith, by linarith, fun p hp p' hp' hpp => ?_⟩
  have E := sameCF_pair h hN hN₂ Ω Ω₂ hc (r := 2) (j := 1) (k := 3) (by norm_num) (by norm_num)
    (by norm_num) (by omega) (by omega) (by omega) hp hp' hpp ha' hc'
  rw [pcf_pair_mid _ _ _ _ le_rfl (by norm_num) (by norm_num),
    pcf_pair_mid _ _ _ _ le_rfl (by norm_num) (by norm_num)] at E
  linarith

/-- **Bad diamond I: `(γ, t₀, t₁)` is not identifiable** (`snaq:paramsN`, `snaq:parK`): every bad
diamond I under A1 has the quartet CFs of a network of the same shape under A1 with another
inheritance probability. -/
theorem badDiamond1_not_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 4)
    (h0 : #(Ω.component 0) = 1) (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1)
    (h2 : 2 ≤ #(Ω.component 2)) :
    NotIdentifiable N Ω := by
  sorry

/-! ### Bad diamond II -/

/-- **Bad diamond II: not identifiable** (`snaq:paramsN`, `snaq:parK`; S1 Text, §3.2: "6 parameters
are needed around the hybridization and we found only 5 algebraically independent equations"):
`k = 4`, `n₃ ≥ 2` (the hybrid component), the other components of one taxon. -/
theorem badDiamond2_not_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1Pos N) (hk : Ω.size = 4)
    (h0 : 2 ≤ #(Ω.component 0)) (h1 : #(Ω.component 1) = 1) (h2 : #(Ω.component 2) = 1)
    (h3 : #(Ω.component 3) = 1) :
    NotIdentifiable N Ω := by
  sorry

/-- **Bad diamond II with `t₁₃ = 0`: the other 5 parameters are identifiable**
(`snaq:practical`; main text, "For bad diamonds II, we set `t₁₃ = 0` and kept the other 5
parameters `(γ, t₀, t₁, t₂, t₃)`"). With `t₁₃ = 0`, two taxa `h, h'` of the hybrid component whose
paths meet at its root reach the hybrid node apart: their separation is `1`. Two such networks with
the same quartet CFs have the same inheritance probability and the same edge lengths of the cycle,
wherever `diamondD ≠ 0` (a set whose complement is null, `Snaq.diamondD_null`; where it vanishes
they are not identifiable).

The argument (the paper counts equations; this inversion is the formalization's own): with taxa
`t₁, t₂, t₃` of the other components, `x = γ(1 - x₁)` and `y = (1-γ)(1 - x₂)` are CF differences
(`Snaq.pcf_hyb_diffs`), and the quartets `h h' | tᵢ tⱼ` give
`Fᵢⱼ = γ² P(0, i) + (1-γ)² P(j, 4) + γ(1-γ)(3 - P(i, j))` (`Snaq.pcf_hybPair`). Eliminating
`x₀, x₃` leaves an equation linear in `γ`, with coefficient `x y diamondD` (`Snaq.bd2_identity`), so
`γ` is determined, then `x₁, x₂, x₃, x₀` (`Snaq.bd2_unique`). -/
theorem badDiamond2_identifiable (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup)
    (hk : Ω.size = 4) (h1 : #(Ω.component 1) = 1) (h2 : #(Ω.component 2) = 1)
    (h3 : #(Ω.component 3) = 1) (hγ₀ : 0 < Ω.γ) (hγ₁ : Ω.γ < 1)
    (hw : ∀ m < 4, 0 ≤ Ω.edgeLen m) (hw₁ : 0 < Ω.edgeLen 1) (hw₂ : 0 < Ω.edgeLen 2)
    (N₂ : PNet X) (Ω₂ : N₂.Cycle) (hN₂ : N₂.leaves.Nodup) (hγ₂₀ : 0 < Ω₂.γ) (hγ₂₁ : Ω₂.γ < 1)
    (hw₂' : ∀ m < 4, 0 ≤ Ω₂.edgeLen m) (hc : Ω₂.components = Ω.components)
    {h h' : X} (hh : h ∈ Ω.component 0) (hh' : h' ∈ Ω.component 0) (hne : h ≠ h')
    (hπ : cyclePairSep Ω 0 h h' = 1) (hπ₂ : cyclePairSep Ω₂ 0 h h' = 1)
    (hD : diamondD Ω.γ (Ω.edgeLen 0) (Ω.edgeLen 1) (Ω.edgeLen 2) (Ω.edgeLen 3) ≠ 0)
    (hs : SameCFs N N₂) :
    Ω₂.γ = Ω.γ ∧ ∀ m < 4, Ω₂.edgeLen m = Ω.edgeLen m := by
  obtain ⟨t₁, ht₁⟩ := card_eq_one.1 h1
  obtain ⟨t₂, ht₂⟩ := card_eq_one.1 h2
  obtain ⟨t₃, ht₃⟩ := card_eq_one.1 h3
  have ht₁' : t₁ ∈ Ω.component 1 := ht₁ ▸ mem_singleton_self t₁
  have ht₂' : t₂ ∈ Ω.component 2 := ht₂ ▸ mem_singleton_self t₂
  have ht₃' : t₃ ∈ Ω.component 3 := ht₃ ▸ mem_singleton_self t₃
  -- `x` and `y`
  have eA := sameCF_single hs hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 1) (p₂ := 2) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) hh ht₁' ht₂' ht₃'
  have eB := sameCF_single hs hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 2) (p₂ := 1) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) hh ht₂' ht₁' ht₃'
  have eC := sameCF_single hs hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 3) (p₂ := 1) (p₃ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) hh ht₃' ht₁' ht₂'
  obtain ⟨dA, dC⟩ := pcf_hyb_diffs Ω.size (by omega) Ω.γ Ω.edgeLen 0
  obtain ⟨dA₂, dC₂⟩ := pcf_hyb_diffs Ω.size (by omega) Ω₂.γ Ω₂.edgeLen 0
  have XA : Ω₂.γ * (1 - exp (-Ω₂.edgeLen 1)) = Ω.γ * (1 - exp (-Ω.edgeLen 1)) := by linarith
  have YC : (1 - Ω₂.γ) * (1 - exp (-Ω₂.edgeLen 2)) = (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) := by
    linarith
  -- the pair `h, h'` with two single taxa
  have E12 := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 0) (j := 1) (k := 2) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hh hh' hne ht₁' ht₂'
  have E13 := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 0) (j := 1) (k := 3) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hh hh' hne ht₁' ht₃'
  have E23 := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 0) (j := 2) (k := 3) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hh hh' hne ht₂' ht₃'
  rw [hk, pcf_hybPair _ _ _ _ le_rfl (by norm_num) (by norm_num),
    pcf_hybPair _ _ _ _ le_rfl (by norm_num) (by norm_num), hπ, hπ₂] at E12
  rw [hk, pcf_hybPair _ _ _ _ le_rfl (by norm_num) (by norm_num),
    pcf_hybPair _ _ _ _ le_rfl (by norm_num) (by norm_num), hπ, hπ₂] at E13
  rw [hk, pcf_hybPair _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
    pcf_hybPair _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hπ, hπ₂] at E23
  obtain ⟨p01, p02, p12, p13, p23, p24, p34⟩ := exp_pathLen_four Ω.edgeLen
  obtain ⟨q01, q02, q12, q13, q23, q24, q34⟩ := exp_pathLen_four Ω₂.edgeLen
  rw [p01, p24, p12, q01, q24, q12] at E12
  rw [p01, p34, p13, q01, q34, q13] at E13
  rw [p02, p34, p23, q02, q34, q23] at E23
  have hx1 := exp_neg_lt_one hw₁
  have hx2 := exp_neg_lt_one hw₂
  obtain ⟨hg, h0, h1', h2', h3'⟩ := bd2_unique (g := Ω.γ) (g' := Ω₂.γ)
    (x0 := exp (-Ω.edgeLen 0)) (x3 := exp (-Ω.edgeLen 3)) (y0 := exp (-Ω₂.edgeLen 0))
    (y3 := exp (-Ω₂.edgeLen 3)) XA YC
    (by linarith) (by linarith) (by linarith) hγ₀.ne' (by linarith) (by linarith) (by linarith)
    hD
  refine ⟨hg, fun m hm => ?_⟩
  interval_cases m
  · exact neg_injective (exp_injective h0)
  · exact neg_injective (exp_injective h1')
  · exact neg_injective (exp_injective h2')
  · exact neg_injective (exp_injective h3')

/-! ### `k ≤ 3`: not identifiable -/

/-- **For `k = 2` the parameters are not identifiable** (`snaq:paramsN`; main text, "If `k ≤ 3`,
parameters are not identifiable"). -/
theorem twoCycle_not_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1Pos N) (hk : Ω.size = 2) :
    NotIdentifiable N Ω := by
  sorry

/-- **For `k = 3` the parameters are not identifiable** (`snaq:paramsN`, `snaq:parK`; main text;
S1 Text, §3.2: "the parameters are not identifiable if `n ≤ 5`. If `n ≥ 6` and `nᵢ ≥ 2` for all
`i` ... 6 algebraically independent equations and 7 parameters. Thus, the 7 parameters are not
identifiable"), whatever the sizes of the components. -/
theorem threeCycle_not_identifiable (N : PNet X) (Ω : N.Cycle) (hA : A1Pos N) (hk : Ω.size = 3) :
    NotIdentifiable N Ω := by
  sorry

/-! ### Irrelevant lengths -/

/-- **Irrelevant lengths** (`snaq:irrelevant`; S1 Text, §3.2: "if `nᵢ = 1` then the branch leading
to subnetwork `i` is an external branch, and its length `t₁ᵢ` is irrelevant for any CF ... the hybrid
branch lengths ... are also irrelevant, as they only have 1 descendant"). The CF of four taxa with at
most two in each component of `Ω` is the same for two networks with cycles of the same components
that agree on `γ`, on the tree edges of the cycle, on the hybrid edges if the hybrid component has
two taxa or more, and on the separations of the pairs of taxa: the edges to components of one
taxon, and the hybrid edges of a hybrid component of one taxon, do not enter. The argument: both
CFs are `Snaq.pairCycleCF` with the same separations (`Snaq.exists_sep`), and the CF of a quartet
tree on the unfolded cycle reads the edges between its two middle positions only
(`Snaq.pathCF_congr_of`, `Snaq.pairCycleCF_congr_w`). -/
theorem irrelevant_lengths (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup) (N₂ : PNet X)
    (Ω₂ : N₂.Cycle) (hN₂ : N₂.leaves.Nodup) (hc : Ω₂.components = Ω.components)
    (hγ : Ω₂.γ = Ω.γ) (hw : ∀ m, 1 ≤ m → m ≤ Ω.size - 2 → Ω₂.edgeLen m = Ω.edgeLen m)
    (hhyb : 2 ≤ #(Ω.component 0) →
      Ω₂.edgeLen 0 = Ω.edgeLen 0 ∧ Ω₂.edgeLen (Ω.size - 1) = Ω.edgeLen (Ω.size - 1))
    (hπ : ∀ i < Ω.size, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
      cyclePairSep Ω₂ i a b = cyclePairSep Ω i a b)
    (x : Fin 4 → X) (hx_inj : Function.Injective x) (pos : Fin 4 → ℕ)
    (hpos : ∀ l, pos l < Ω.size) (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = N₂.quartetCF (x 0) (x 1) (x 2) (x 3) := by
  have hS := size_eq_of_components Ω hc
  have hC := component_eq_of_components Ω hc
  -- the same separations serve both networks
  obtain ⟨ρ, hρN⟩ := exists_sep Ω x pos htwo
  have hρN₂ : ∀ l l', l < l' → pos l = pos l' →
      ρ (pos l) = cyclePairSep Ω₂ (pos l) (x l) (x l') := fun l l' hll hp => by
    rw [hρN l l' hll hp, hπ (pos l) (hpos l) (x l) (hmem l) (x l') (hp ▸ hmem l')
      (hx_inj.ne hll.ne)]
  rw [quartetCF_eq_pairCycleCF N hN Ω x hx_inj pos hpos hmem htwo ρ hρN,
    quartetCF_eq_pairCycleCF N₂ hN₂ Ω₂ x hx_inj pos (fun l => hS ▸ hpos l)
      (fun l => by rw [hC]; exact hmem l) htwo ρ hρN₂, hS, hγ]
  refine (pairCycleCF_congr_w Ω.γ ρ pos hpos (fun m h1 h2 => hw m h1 h2)
    fun ⟨l, l', hll, h0, h0'⟩ => hhyb ?_).symm
  have hsub : ({x l, x l'} : Finset X) ⊆ Ω.component 0 := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact h0 ▸ hmem l
    · exact h0' ▸ hmem l'
  have := card_le_card hsub
  rwa [card_pair (hx_inj.ne hll)] at this

/-! ### Separations and branch lengths -/

/-- **The separation of two taxa across the root of a subnetwork is `e^{-t₁ᵢ}`** (S1 Text, §3.2-3.3:
the length `t₁ᵢ` of the edge to a subnetwork, and "a pair of taxa from subnetwork `i` ... separated
from the cycle by a branch of untransformed length `t₁ᵢ`"). For a subnetwork whose root is a tree
node, and a taxon on each side of it, the two lineages reach the root apart (each side sends its
lineage unchanged) and coalesce on the edge of length `b` above it with probability `1 - e^{-b}`. -/
theorem pairSep_tree (ℓ₁ ℓ₂ b : ℝ) (M₁ M₂ : PNet X) (hM : (Phylogenetics.Net.tree ℓ₁ M₁ ℓ₂ M₂).leaves.Nodup)
    {a a' : X} (ha : a ∈ M₁.taxa) (ha' : a' ∈ M₂.taxa) :
    pairSep (.tree ℓ₁ M₁ ℓ₂ M₂) b a a' = exp (-b) := by
  have hnd : (M₁.leaves ++ M₂.leaves).Nodup := hM
  have hdisj := List.disjoint_of_nodup_append hnd
  have ha₂ : a ∉ M₂.taxa := fun h =>
    hdisj (List.mem_toFinset.1 ha) (List.mem_toFinset.1 h)
  have ha'₁ : a' ∉ M₁.taxa := fun h =>
    hdisj (List.mem_toFinset.1 h) (List.mem_toFinset.1 ha')
  -- each side sends one lineage, unchanged
  have hs₁ : M₁.sampledForest ![a, a'] = {{0}} := by
    ext C
    simp only [Phylogenetics.Net.sampledForest, mem_image, mem_filter, mem_univ, true_and,
      mem_singleton]
    constructor
    · rintro ⟨l, hl, rfl⟩
      fin_cases l
      · rfl
      · exact absurd hl ha'₁
    · rintro rfl
      exact ⟨0, ha, rfl⟩
  have hs₂ : M₂.sampledForest ![a, a'] = {{1}} := by
    ext C
    simp only [Phylogenetics.Net.sampledForest, mem_image, mem_filter, mem_univ, true_and,
      mem_singleton]
    constructor
    · rintro ⟨l, hl, rfl⟩
      fin_cases l
      · exact absurd hl ha₂
      · rfl
    · rintro rfl
      exact ⟨1, ha', rfl⟩
  have hc₁ : #(univ.filter fun l => (![a, a'] : Fin 2 → X) l ∈ M₁.taxa) ≤ 1 := by
    refine card_le_one.2 fun l hl l' hl' => ?_
    simp only [mem_filter, mem_univ, true_and] at hl hl'
    fin_cases l <;> fin_cases l' <;> simp_all
  have hc₂ : #(univ.filter fun l => (![a, a'] : Fin 2 → X) l ∈ M₂.taxa) ≤ 1 := by
    refine card_le_one.2 fun l hl l' hl' => ?_
    simp only [mem_filter, mem_univ, true_and] at hl hl'
    fin_cases l <;> fin_cases l' <;> simp_all
  have hF₁ : IsForest ({{0}} : Finset (Finset (Fin 2))) := by
    refine ⟨by simp, by simp⟩
  have hF₂ : IsForest ({{1}} : Finset (Finset (Fin 2))) := by
    refine ⟨by simp, by simp⟩
  have hF : IsForest ({{0}, {1}} : Finset (Finset (Fin 2))) := by
    refine ⟨by simp, ?_⟩
    decide
  unfold pairSep
  simp only [Phylogenetics.Net.forestDist]
  rw [Phylogenetics.Net.forestDist_of_card_le_one M₁ _ hc₁,
    Phylogenetics.Net.forestDist_of_card_le_one M₂ _ hc₂, hs₁, hs₂,
    single_vecMul_kingmanTransition hF₁ (by decide), single_vecMul_kingmanTransition hF₂ (by decide),
    forestUnion_single_single,
    show ({{0}} ∪ {{1}} : Finset (Finset (Fin 2))) = {{0}, {1}} by decide,
    single_vecMul_kingmanTransition_two hF (A := {0}) (B := {1}) (by decide) (by decide)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_true]
  rw [ite_eq_right (by decide)]
  ring

/-- **The lengths `t₁ᵢ` of the edges to the subnetworks are identifiable where the separations
are** (`snaq:parK`; S1 Text, §3.2, "the length `t₁ᵢ` of the edge attaching subnetwork `i` is
identifiable"): if two cycles have, at position `i`, attached subnetworks whose roots are tree nodes
with the taxa `a` and `a'` on the two sides in both, and the same separation of `a, a'`, the edges
attaching them have the same length. With `Snaq.cycle_identifiable` and
`Snaq.fourCycle_identifiable` this identifies `t₁ᵢ`. -/
theorem stem_eq_of_cyclePairSep {N N₂ : PNet X} (Ω : N.Cycle) (Ω₂ : N₂.Cycle) (i : ℕ)
    {b b₂ ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ} {M₁ M₂ M₁' M₂' : PNet X}
    (hp : (cyclePendants Ω).getD i none = some (b, .tree ℓ₁ M₁ ℓ₂ M₂))
    (hp₂ : (cyclePendants Ω₂).getD i none = some (b₂, .tree ℓ₁' M₁' ℓ₂' M₂'))
    (hN : (Phylogenetics.Net.tree ℓ₁ M₁ ℓ₂ M₂).leaves.Nodup) (hN₂ : (Phylogenetics.Net.tree ℓ₁' M₁' ℓ₂' M₂').leaves.Nodup)
    {a a' : X} (ha : a ∈ M₁.taxa) (ha' : a' ∈ M₂.taxa) (ha₂ : a ∈ M₁'.taxa)
    (ha₂' : a' ∈ M₂'.taxa) (h : cyclePairSep Ω₂ i a a' = cyclePairSep Ω i a a') : b₂ = b := by
  simp only [cyclePairSep, hp, hp₂] at h
  rw [pairSep_tree ℓ₁' ℓ₂' b₂ M₁' M₂' hN₂ ha₂ ha₂', pairSep_tree ℓ₁ ℓ₂ b M₁ M₂ hN ha ha'] at h
  exact neg_injective (exp_injective h)

/-! ### The good triangle with `t₁₂ = 0` -/

/-- A cherry on the taxa `i, j`, with pendant edges of length `1`. -/
def cherry (i j : Fin 6) : PNet (Fin 6) := .tree 1 (.leaf i) 1 (.leaf j)

/-- **A good triangle on six taxa** (Fig. 5, `k = 3`, `n₀ = n₁ = n₂ = 2`): the cycle has the hybrid
edge of `γ` (length `θ 3`, the paper's `t₂`) from the node of the cherry `{2, 3}` (pendant edge
`θ 4`, `t₁₀`), the tree edge `θ 1` (`t₀`) to the node of the cherry `{4, 5}` (pendant edge `θ 5`,
`t₁₁`), and the hybrid edge `θ 2` (`t₁`) from that node; the hybrid node is the parent of the
cherry `{0, 1}` by an edge of length `ℓ` (`t₁₂`); `γ = θ 0`. The root is the middle of the tree
edge of the cycle. -/
def goodTriangle6 (θ : Fin 6 → ℝ) (ℓ : ℝ) : PNet (Fin 6) :=
  .cycle (θ 0) (.node (θ 1 / 2) (θ 4) (cherry 2 3) (.hyb (θ 3)))
    (.node (θ 1 / 2) (θ 5) (cherry 4 5) (.hyb (θ 2))) ℓ (cherry 0 1)

/-- The parameters of A1 for the good triangle with `t₁₂ = 0`: `γ ∈ (0, 1)` and positive lengths. -/
def GoodTriangleParam (θ : Fin 6 → ℝ) : Prop := θ 0 < 1 ∧ ∀ i, 0 < θ i

/-- **E5: with `t₁₂ = 0` the six other parameters of a good triangle are not identifiable**
(`snaq:practical`; refutes the main text's "we enforced `t₁₂ = 0` to make the other 6 parameters
identifiable" and the caption of Fig. 5, in the main text's sense of generic identifiability,
uniqueness off a set of measure zero, l. 612-615): on a nonempty open set of parameters, another
parameter vector gives the same quartet CFs. S1 Text, §3.1, takes finitely many solutions to mean
generic identifiability (E11); in that sense its "6 of them are identifiable if the remaining
parameter is known" (§3.2) holds, the map being 2-to-1 (`Snaq.goodTriangle_two_to_one`). -/
theorem goodTriangle_not_identifiable :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ θ ∈ U, GoodTriangleParam θ ∧
      ∃ θ', θ' ≠ θ ∧ GoodTriangleParam θ' ∧ SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0) := by
  sorry

/-- The denominator of `goodTriangleGamma`. -/
def goodTriangleDen (g y0 y1 y2 : ℝ) : ℝ :=
  g ^ 2 * y0 ^ 2 * y1 + 2 * g ^ 2 * y0 * y1 * y2 - 4 * g ^ 2 * y0 * y1 - g ^ 2 * y1 ^ 2 +
    g ^ 2 * y1 * y2 ^ 2 - 4 * g ^ 2 * y1 * y2 + 6 * g ^ 2 * y1 - g ^ 2 - 2 * g * y0 * y1 * y2 +
    2 * g * y0 * y1 + g * y1 ^ 2 - 2 * g * y1 * y2 ^ 2 + 6 * g * y1 * y2 - 6 * g * y1 + g +
    y1 * y2 ^ 2 - 2 * y1 * y2 + y1

/-- The involution of the good triangle with `t₁₂ = 0`, in the inheritance probability: with
`(y₀, y₁, y₂) = (e^{-t₂}, e^{-t₀}, e^{-t₁})` (the edges of the cycle from the hybrid edge of `γ`),
the other inheritance probability that gives the same quartet CFs. -/
def goodTriangleGamma (g y0 y1 y2 : ℝ) : ℝ :=
  -(g - 1) * (g * y0 + g * y1 + g * y2 - 3 * g - y2 + 1) *
      (g * y0 * y1 + g * y1 * y2 - g * y1 - g - y1 * y2 + y1) / goodTriangleDen g y0 y1 y2

/-- **The good triangle with `t₁₂ = 0` is 2-to-1** (`snaq:practical`, the corrected statement;
Allman, Baños, Garrote-López and Rhodes 2024, §6, "our computations (not shown) indicate that this
parameterization of CFs is 2-to-1"): if two parameter vectors give the same quartet CFs, their
inheritance probabilities are equal or related by `goodTriangleGamma` (where its denominator does
not vanish). -/
theorem goodTriangle_two_to_one (θ θ' : Fin 6 → ℝ) (hθ : GoodTriangleParam θ)
    (hθ' : GoodTriangleParam θ')
    (hD : goodTriangleDen (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) ≠ 0)
    (h : SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0)) :
    θ' 0 = θ 0 ∨ θ' 0 = goodTriangleGamma (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) := by
  sorry

/-- **In the good triangle with `t₁₂ = 0` the inheritance probability determines the other
parameters** (`snaq:practical`, the corrected statement): two parameter vectors with the same
quartet CFs and the same `γ` are equal. -/
theorem goodTriangle_eq_of_gamma (θ θ' : Fin 6 → ℝ) (hθ : GoodTriangleParam θ)
    (hθ' : GoodTriangleParam θ') (hγ : θ' 0 = θ 0)
    (h : SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0)) : θ' = θ := by
  sorry

end Snaq
