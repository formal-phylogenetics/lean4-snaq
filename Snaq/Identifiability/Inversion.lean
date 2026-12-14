module

public import Snaq.Identifiability.Separation

/-! # Reading the parameters of a cycle from its quartet CFs

The steps of the detection and identifiability arguments of `Snaq.Identifiability.Detection` and
`Snaq.Identifiability.Parameters`, from the closed forms of `Snaq.Identifiability.Closed`. Write
`x_m = e^{-w_m}` for the edges of the cycle.

* `Snaq.detectable_of_singles`: for `d ≥ 4`, the hybrid component and the components at positions
  `1, 2, 3`, one taxon each, give `CF(h a | b c) - CF(h b | a c) = γ (1 - x₁)` and
  `CF(h c | a b) - CF(h b | a c) = (1-γ)(1 - x₂)`; with the parameters of `N'` one of them
  vanishes. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real

universe u

local notation "PNet" => Phylogenetics.Net

variable {X : Type u} [DecidableEq X]

/-- `e^{-x} < 1` for `x > 0`. -/
theorem exp_neg_lt_one {x : ℝ} (hx : 0 < x) : exp (-x) < 1 :=
  Real.exp_lt_one_iff.2 (by linarith)

/-- **The differences of the CFs of four taxa, one in the hybrid component**, `d ≥ 4`: the CFs of
`h a | b c`, `h b | a c` and `h c | a b` for taxa at the positions `0, 1, 2, 3`. -/
theorem pcf_hyb_diffs (d : ℕ) (hd : 4 ≤ d) (γ : ℝ) (w ρ : ℕ → ℝ) :
    pairCycleCF d γ w ρ ![0, 1, 2, 3] - pairCycleCF d γ w ρ ![0, 2, 1, 3] =
        γ * (1 - exp (-w 1)) ∧
      pairCycleCF d γ w ρ ![0, 3, 1, 2] - pairCycleCF d γ w ρ ![0, 2, 1, 3] =
        (1 - γ) * (1 - exp (-w 2)) := by
  rw [pcf_hyb_a d γ w ρ (a := 1) (b := 2) (c := 3) le_rfl (by norm_num) (by norm_num) (by omega),
    pcf_hyb_b d γ w ρ (a := 1) (b := 2) (c := 3) le_rfl (by norm_num) (by norm_num) (by omega),
    pcf_hyb_c d γ w ρ (a := 1) (b := 2) (c := 3) le_rfl (by norm_num) (by norm_num) (by omega),
    show pathLen w 1 2 = w 1 from pathLen_succ w 1, show pathLen w 2 3 = w 2 from pathLen_succ w 2]
  constructor <;> ring

/-- **Detection from four taxa in four components** (`d ≥ 4`, the argument of
`Snaq.cycle_detectable`). If `γ ∈ (0, 1)` and the edges `w₁, w₂` of the cycle are positive, the two
differences of `Snaq.pcf_hyb_diffs` are nonzero for `N`, while a network with the parameters of
`N'` (`γ' = 0` or `1`) makes the first or the second vanish: no such network has the CFs of
`N`. -/
theorem detectable_of_singles (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup)
    (hR : NoRootTwoCycle N) (hk : 4 ≤ Ω.size) (hγ₀ : 0 < Ω.γ) (hγ₁ : Ω.γ < 1)
    (h1 : 0 < Ω.edgeLen 1) (h2 : 0 < Ω.edgeLen 2) : Detectable N Ω := by
  intro N₂ Ω₂ hc hA₂ hs
  have hN₂ := hA₂.1
  obtain ⟨h, hh⟩ := component_nonempty Ω hN hR (i := 0) (by omega)
  obtain ⟨a, ha⟩ := component_nonempty Ω hN hR (i := 1) (by omega)
  obtain ⟨b, hb⟩ := component_nonempty Ω hN hR (i := 2) (by omega)
  obtain ⟨c, hc'⟩ := component_nonempty Ω hN hR (i := 3) (by omega)
  have eA := sameCF_single hs hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 1) (p₂ := 2) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) hh ha hb hc'
  have eB := sameCF_single hs hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 2) (p₂ := 1) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) hh hb ha hc'
  have eC := sameCF_single hs hN hN₂ Ω Ω₂ hc 0 0 (p₀ := 0) (p₁ := 3) (p₂ := 1) (p₃ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) hh hc' ha hb
  obtain ⟨dA, dC⟩ := pcf_hyb_diffs Ω.size hk Ω.γ Ω.edgeLen 0
  obtain ⟨dA₂, dC₂⟩ := pcf_hyb_diffs Ω.size hk Ω₂.γ Ω₂.edgeLen 0
  have hx1 := exp_neg_lt_one h1
  have hx2 := exp_neg_lt_one h2
  rcases hA₂.2.2.2.1 with h0 | h1'
  · have hz : Ω₂.γ * (1 - exp (-Ω₂.edgeLen 1)) = 0 := by rw [h0, zero_mul]
    have : Ω.γ * (1 - exp (-Ω.edgeLen 1)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  · have hz : (1 - Ω₂.γ) * (1 - exp (-Ω₂.edgeLen 2)) = 0 := by rw [h1', sub_self, zero_mul]
    have : (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith

end Snaq
