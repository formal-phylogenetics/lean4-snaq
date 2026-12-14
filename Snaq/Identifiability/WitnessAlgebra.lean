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

/-! ### `k = 3` -/

set_option maxHeartbeats 40000000 in
/-- **A 3-cycle** with components of any size: the closed form depends on the parameters through
`γ + (1-γ)x₁`, `(1-γ) + γx₁` and `x₁` times the separations of the components `1` and `2`, and
through the three quantities of the pairs of the hybrid component; new parameters with the same
values (the separations multiplied by `l₀`, `l₁`, `l₂`) give the same closed form. -/
theorem pcf_three (γ γ' l₀ l₁ l₂ : ℝ) (x x' : ℕ → ℝ)
    (r1 : l₁ * (γ' + (1 - γ') * x' 1) = γ + (1 - γ) * x 1)
    (r2 : l₂ * ((1 - γ') + γ' * x' 1) = (1 - γ) + γ * x 1)
    (r3 : l₁ * l₂ * x' 1 = x 1)
    (r4 : l₀ * (γ' ^ 2 * x' 0 + (1 - γ') ^ 2 * x' 2 + γ' * (1 - γ') * (3 - x' 1)) =
      γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 2 + γ * (1 - γ) * (3 - x 1))
    (r5 : l₀ * l₁ * (γ' ^ 2 * x' 0 + (1 - γ') ^ 2 * x' 1 * x' 2 + 2 * γ' * (1 - γ')) =
      γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 1 * x 2 + 2 * γ * (1 - γ))
    (r6 : l₀ * l₂ * (γ' ^ 2 * x' 0 * x' 1 + (1 - γ') ^ 2 * x' 2 + 2 * γ' * (1 - γ')) =
      γ ^ 2 * x 0 * x 1 + (1 - γ) ^ 2 * x 2 + 2 * γ * (1 - γ)) :
    ∀ pos : Fin 4 → ℕ, (∀ l, pos l < 3) →
      (#(univ.filter fun l => pos l = 0) ≤ 2 ∧ #(univ.filter fun l => pos l = 1) ≤ 2 ∧
        #(univ.filter fun l => pos l = 2) ≤ 2) →
      ∀ π : ℕ → ℝ, pairCycleCFx 3 γ x π pos = pairCycleCFx 3 γ' x'
        (fun i => (if i = 0 then l₀ else if i = 1 then l₁ else if i = 2 then l₂ else 1) * π i)
        pos := by
  refine forall_pos _ _ fun p₀ h₀ p₁ h₁ p₂ h₂ p₃ h₃ hC π => ?_
  interval_cases p₀ <;> interval_cases p₁ <;> interval_cases p₂ <;> interval_cases p₃ <;>
    first
    | exact absurd hC (by decide)
    | (conv_lhs => pcf_eval); (conv_rhs => pcf_eval)
      first
      | linear_combination (2 / 3 * π 1) * r1
      | linear_combination (-2 / 3 * π 1) * r1
      | linear_combination (1 / 3 * π 1) * r1
      | linear_combination (-1 / 3 * π 1) * r1
      | linear_combination (2 / 3 * π 2) * r2
      | linear_combination (-2 / 3 * π 2) * r2
      | linear_combination (1 / 3 * π 2) * r2
      | linear_combination (-1 / 3 * π 2) * r2
      | linear_combination (2 / 3 * π 1 * π 2) * r3
      | linear_combination (-2 / 3 * π 1 * π 2) * r3
      | linear_combination (1 / 3 * π 1 * π 2) * r3
      | linear_combination (-1 / 3 * π 1 * π 2) * r3
      | linear_combination (2 / 3 * π 0) * r4
      | linear_combination (-2 / 3 * π 0) * r4
      | linear_combination (1 / 3 * π 0) * r4
      | linear_combination (-1 / 3 * π 0) * r4
      | linear_combination (2 / 3 * π 0 * π 1) * r5
      | linear_combination (-2 / 3 * π 0 * π 1) * r5
      | linear_combination (1 / 3 * π 0 * π 1) * r5
      | linear_combination (-1 / 3 * π 0 * π 1) * r5
      | linear_combination (2 / 3 * π 0 * π 2) * r6
      | linear_combination (-2 / 3 * π 0 * π 2) * r6
      | linear_combination (1 / 3 * π 0 * π 2) * r6
      | linear_combination (-1 / 3 * π 0 * π 2) * r6

/-- **The pairs of the hybrid component of a 3-cycle**: the solution `(u, v, L)` of the linear
system `u + v + c(3 - y) L = P`, `u + v y + 2c L = Q`, `u y + v + 2c L = R`, whose determinant is
`-c (1 - y)³`. -/
theorem solve_three {c y P Q R : ℝ} (hc : c ≠ 0) (hy : 1 - y ≠ 0) :
    let L := (Q + R - (1 + y) * P) / (c * (1 - y) ^ 2)
    let s := P - c * (3 - y) * L
    let D := (Q - R) / (1 - y)
    (s + D) / 2 + (s - D) / 2 + c * (3 - y) * L = P ∧
      (s + D) / 2 + (s - D) / 2 * y + 2 * c * L = Q ∧
      (s + D) / 2 * y + (s - D) / 2 + 2 * c * L = R := by
  intro L s D
  refine ⟨by ring, ?_, ?_⟩ <;>
  · simp only [L, s, D]
    field_simp
    ring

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
