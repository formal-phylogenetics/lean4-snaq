module

public import Snaq.Components.PairEval

/-! # The closed form at the parameters of the witnesses

Identities of `Snaq.pairCycleCFx` between the parameters of a cycle and those of the witnesses of
non-detectability and non-identifiability, at every placement of four lineages on the cycle with at
most two per component (and at most one on the components of one taxon). Each is checked by
evaluating the closed form at every placement (`Snaq.forall_pos`), from the relations that define
the new parameters. -/

@[expose] public noncomputable section

namespace Snaq

open Finset

/-! ### `k = 2` -/

set_option maxHeartbeats 4000000 in
/-- **A 2-cycle**: the CFs depend on the inheritance probability and the edges only through
`γ² x₀ + (1-γ)² x₁ + 2γ(1-γ)`, the probability that two lineages entering the cycle at the hybrid
node do not coalesce in it. -/
theorem pcf_two (γ γ' : ℝ) (x x' : ℕ → ℝ)
    (h : γ' ^ 2 * x' 0 + (1 - γ') ^ 2 * x' 1 + 2 * γ' * (1 - γ') =
      γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 1 + 2 * γ * (1 - γ)) :
    ∀ pos : Fin 4 → ℕ, (∀ l, pos l < 2) →
      (#(univ.filter fun l => pos l = 0) ≤ 2 ∧ #(univ.filter fun l => pos l = 1) ≤ 2) →
      ∀ π : ℕ → ℝ, pairCycleCFx 2 γ x π pos = pairCycleCFx 2 γ' x' (fun i => 1 * π i) pos := by
  refine forall_pos _ _ fun p₀ h₀ p₁ h₁ p₂ h₂ p₃ h₃ hC π => ?_
  interval_cases p₀ <;> interval_cases p₁ <;> interval_cases p₂ <;> interval_cases p₃ <;>
    first
    | exact absurd hC (by decide)
    | (conv_lhs => pcf_eval); (conv_rhs => pcf_eval)
      first
      | linear_combination (2 / 3 * π 0 * π 1) * h
      | linear_combination (-2 / 3 * π 0 * π 1) * h
      | linear_combination (1 / 3 * π 0 * π 1) * h
      | linear_combination (-1 / 3 * π 0 * π 1) * h

/-! ### `k = 3`, the hybrid node above one taxon -/

set_option maxHeartbeats 4000000 in
/-- **A 3-cycle with one taxon below the hybrid node and one at position `1`**: with the
inheritance probability `1` and `x₁' = γ x₁ + 1 - γ`, the closed form is unchanged. -/
theorem pcf_three_single₁ (γ : ℝ) (x x' : ℕ → ℝ) (h : x' 1 = γ * x 1 + 1 - γ) :
    ∀ pos : Fin 4 → ℕ, (∀ l, pos l < 3) →
      (#(univ.filter fun l => pos l = 0) ≤ 1 ∧ #(univ.filter fun l => pos l = 1) ≤ 1 ∧
        #(univ.filter fun l => pos l = 2) ≤ 2) →
      ∀ π : ℕ → ℝ, pairCycleCFx 3 γ x π pos = pairCycleCFx 3 1 x' (fun i => 1 * π i) pos := by
  refine forall_pos _ _ fun p₀ h₀ p₁ h₁ p₂ h₂ p₃ h₃ hC π => ?_
  interval_cases p₀ <;> interval_cases p₁ <;> interval_cases p₂ <;> interval_cases p₃ <;>
    first
    | exact absurd hC (by decide)
    | (conv_lhs => pcf_eval); (conv_rhs => pcf_eval); rw [h]; ring

set_option maxHeartbeats 4000000 in
/-- **A 3-cycle with one taxon below the hybrid node and one at position `2`**: with the
inheritance probability `0` and `x₁' = (1-γ) x₁ + γ`, the closed form is unchanged. -/
theorem pcf_three_single₂ (γ : ℝ) (x x' : ℕ → ℝ) (h : x' 1 = (1 - γ) * x 1 + γ) :
    ∀ pos : Fin 4 → ℕ, (∀ l, pos l < 3) →
      (#(univ.filter fun l => pos l = 0) ≤ 1 ∧ #(univ.filter fun l => pos l = 1) ≤ 2 ∧
        #(univ.filter fun l => pos l = 2) ≤ 1) →
      ∀ π : ℕ → ℝ, pairCycleCFx 3 γ x π pos = pairCycleCFx 3 0 x' (fun i => 1 * π i) pos := by
  refine forall_pos _ _ fun p₀ h₀ p₁ h₁ p₂ h₂ p₃ h₃ hC π => ?_
  interval_cases p₀ <;> interval_cases p₁ <;> interval_cases p₂ <;> interval_cases p₃ <;>
    first
    | exact absurd hC (by decide)
    | (conv_lhs => pcf_eval); (conv_rhs => pcf_eval); rw [h]; ring

set_option maxHeartbeats 4000000 in
/-- **A 3-cycle with one taxon at positions `1` and `2`**: with the inheritance probability `0`,
the closed form is unchanged if `Λ x₂' = γ² x₀ + (1-γ)² x₂ + γ(1-γ)(3 - x₁)`, the separations of
the hybrid component multiplied by `Λ`. -/
theorem pcf_three_large (γ Λ : ℝ) (x x' : ℕ → ℝ)
    (h : Λ * x' 2 = γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 2 + γ * (1 - γ) * (3 - x 1)) :
    ∀ pos : Fin 4 → ℕ, (∀ l, pos l < 3) →
      (#(univ.filter fun l => pos l = 0) ≤ 2 ∧ #(univ.filter fun l => pos l = 1) ≤ 1 ∧
        #(univ.filter fun l => pos l = 2) ≤ 1) →
      ∀ π : ℕ → ℝ, pairCycleCFx 3 γ x π pos =
        pairCycleCFx 3 0 x' (fun i => (if i = 0 then Λ else 1) * π i) pos := by
  refine forall_pos _ _ fun p₀ h₀ p₁ h₁ p₂ h₂ p₃ h₃ hC π => ?_
  interval_cases p₀ <;> interval_cases p₁ <;> interval_cases p₂ <;> interval_cases p₃ <;>
    first
    | exact absurd hC (by decide)
    | (conv_lhs => pcf_eval); (conv_rhs => pcf_eval)
      first
      | linear_combination (2 / 3 * π 0) * h
      | linear_combination (-2 / 3 * π 0) * h
      | linear_combination (1 / 3 * π 0) * h
      | linear_combination (-1 / 3 * π 0) * h

/-! ### Bad diamond I -/

set_option maxHeartbeats 20000000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **Bad diamond I** (`k = 4`, one taxon at positions `0`, `1`, `3`): the closed form depends on
the inheritance probability and the tree edges only through `γ(1 - x₁)` and `(1-γ)(1 - x₂)`. -/
theorem pcf_badDiamond1 (γ γ' : ℝ) (x x' : ℕ → ℝ) (hγ₀ : γ' ≠ 0) (hγ₁ : 1 - γ' ≠ 0)
    (h1 : x' 1 = 1 - γ * (1 - x 1) / γ') (h2 : x' 2 = 1 - (1 - γ) * (1 - x 2) / (1 - γ')) :
    ∀ pos : Fin 4 → ℕ, (∀ l, pos l < 4) →
      (#(univ.filter fun l => pos l = 0) ≤ 1 ∧ #(univ.filter fun l => pos l = 1) ≤ 1 ∧
        #(univ.filter fun l => pos l = 2) ≤ 2 ∧ #(univ.filter fun l => pos l = 3) ≤ 1) →
      ∀ π : ℕ → ℝ, pairCycleCFx 4 γ x π pos = pairCycleCFx 4 γ' x' (fun i => 1 * π i) pos := by
  refine forall_pos _ _ fun p₀ h₀ p₁ h₁ p₂ h₂ p₃ h₃ hC π => ?_
  interval_cases p₀ <;> interval_cases p₁ <;> interval_cases p₂ <;> interval_cases p₃ <;>
    first
    | exact absurd hC (by decide)
    | (conv_lhs => pcf_eval); (conv_rhs => pcf_eval); (try rw [h1]); (try rw [h2])
      all_goals first | ring1 | (field_simp; ring1) | field_simp

end Snaq
