module

public import Snaq.Components.PairEval

/-! # The closed form of the diamonds with two taxa below the hybrid node

The quartet CFs of a 4-cycle with one taxon at the positions `1` and `3` are functions of
`γ(1 - x₁)`, `(1-γ)(1 - x₂)`, three quantities of the pairs of the hybrid component (a linear
system, `Snaq.solve_diamond`) and, if the component at position `2` has two taxa or more, a fourth
one, which the others determine where `diamondD` vanishes (`Snaq.diamond_H`). -/

@[expose] public noncomputable section

namespace Snaq

open Finset

/-- **The pairs of the hybrid component of a diamond**: the solution `(U, V, W)` of the system
`U + y₂ V + c(3 - y₁) W = P`, `U + V + c(3 - y₁ y₂) W = Q`, `y₁ U + V + c(3 - y₂) W = R`, whose
determinant is `-c (1 - y₁)(1 - y₂)(3 - y₁ - y₂ - y₁ y₂)`. -/
theorem solve_diamond {c y₁ y₂ P Q R : ℝ} (hc : c ≠ 0) (h₁ : 1 - y₁ ≠ 0) (h₂ : 1 - y₂ ≠ 0)
    (h₃ : 3 - y₁ - y₂ - y₁ * y₂ ≠ 0) :
    let W := (Q - (Q - R) / (1 - y₁) - (Q - P) / (1 - y₂)) / (c * (3 - y₁ - y₂ - y₁ * y₂))
    let U := (Q - R) / (1 - y₁) - c * y₂ * W
    let V := (Q - P) / (1 - y₂) - c * y₁ * W
    U + y₂ * V + c * (3 - y₁) * W = P ∧ U + V + c * (3 - y₁ * y₂) * W = Q ∧
      y₁ * U + V + c * (3 - y₂) * W = R := by
  intro W U V
  have hW : c * (3 - y₁ - y₂ - y₁ * y₂) * W =
      Q - (Q - R) / (1 - y₁) - (Q - P) / (1 - y₂) := by
    simp only [W]; field_simp
  have hU : (1 - y₁) * U = Q - R - (1 - y₁) * c * y₂ * W := by
    simp only [U]; field_simp
  have hV : (1 - y₂) * V = Q - P - (1 - y₂) * c * y₁ * W := by
    simp only [V]; field_simp
  have hR : (1 - y₁) * ((Q - R) / (1 - y₁)) = Q - R := by field_simp
  have hP : (1 - y₂) * ((Q - P) / (1 - y₂)) = Q - P := by field_simp
  have hQ : U + V + c * (3 - y₁ * y₂) * W = Q := by
    simp only [U, V]
    linear_combination hW
  clear_value W U V
  exact ⟨by linear_combination hQ - hV, hQ, by linear_combination hQ - hU⟩

/-- **The pairs of the hybrid and opposite components of a diamond where `diamondD` vanishes**: on
the curve of parameters that keeps `γ(1 - x₁)`, `(1-γ)(1 - x₂)` and the three quantities of the
pairs of the hybrid component (the solution `(U, V, W)` of the system of `Snaq.solve_diamond`), the
quantity of the two pairs is kept too. -/
theorem diamond_H {γ G x₀ x₁ x₂ x₃ y₁ y₂ U V W : ℝ} (hγ : γ ≠ 0) (hG : G ≠ 0) (hG₁ : 1 - G ≠ 0)
    (hx₁ : 1 - x₁ ≠ 0) (hx₂ : 1 - x₂ ≠ 0) (hγ₁ : 1 - γ ≠ 0) (h₃ : 3 - y₁ - y₂ - y₁ * y₂ ≠ 0)
    (hy₁ : y₁ = 1 - γ * (1 - x₁) / G) (hy₂ : y₂ = 1 - (1 - γ) * (1 - x₂) / (1 - G))
    (e12 : U + y₂ * V + G * (1 - G) * (3 - y₁) * W = (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₂ * x₃ + γ * (1 - γ) * (3 - x₁)))
    (e13 : U + V + G * (1 - G) * (3 - y₁ * y₂) * W = (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₁ * x₂)))
    (e23 : y₁ * U + V + G * (1 - G) * (3 - y₂) * W = (γ ^ 2 * x₀ * x₁ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₂)))
    (hD : (1 - γ) * ((1 - x₂) + (1 - x₃)) - γ * ((1 - x₀) + (1 - x₁)) = 0) :
    U * y₁ + V * y₂ + 2 * (G * (1 - G)) * W =
      γ ^ 2 * x₀ * x₁ + (1 - γ) ^ 2 * x₂ * x₃ + 2 * γ * (1 - γ) := by
  have h1y₁ : 1 - y₁ ≠ 0 := by
    rw [hy₁, sub_sub_cancel]; exact div_ne_zero (mul_ne_zero hγ hx₁) hG
  have h1y₂ : 1 - y₂ ≠ 0 := by
    rw [hy₂, sub_sub_cancel]; exact div_ne_zero (mul_ne_zero hγ₁ hx₂) hG₁
  have hΔ : (G * (1 - G) * (1 - y₁) * (1 - y₂) * (3 - y₁ - y₂ - y₁ * y₂)) ≠ 0 := by
    have := mul_ne_zero hG hG₁
    positivity
  have hU : (G * (1 - G) * (1 - y₁) * (1 - y₂) * (3 - y₁ - y₂ - y₁ * y₂)) * U = ((G * (1 - G)) * y₁ * y₂ - (G * (1 - G)) * y₂) * (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₂ * x₃ + γ * (1 - γ) * (3 - x₁)) + (-(G * (1 - G)) * y₁ + (G * (1 - G)) * y₂^2 - 3 * (G * (1 - G)) * y₂ + 3 * (G * (1 - G))) * (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₁ * x₂)) + (-(G * (1 - G)) * y₁ * y₂^2 + (G * (1 - G)) * y₁ + 3 * (G * (1 - G)) * y₂ - 3 * (G * (1 - G))) * (γ ^ 2 * x₀ * x₁ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₂)) := by
    linear_combination ((G * (1 - G)) * y₁ * y₂ - (G * (1 - G)) * y₂) * e12 + (-(G * (1 - G)) * y₁ + (G * (1 - G)) * y₂^2 - 3 * (G * (1 - G)) * y₂ + 3 * (G * (1 - G))) * e13 + (-(G * (1 - G)) * y₁ * y₂^2 + (G * (1 - G)) * y₁ + 3 * (G * (1 - G)) * y₂ - 3 * (G * (1 - G))) * e23
  have hV : (G * (1 - G) * (1 - y₁) * (1 - y₂) * (3 - y₁ - y₂ - y₁ * y₂)) * V = (-(G * (1 - G)) * y₁^2 * y₂ + 3 * (G * (1 - G)) * y₁ + (G * (1 - G)) * y₂ - 3 * (G * (1 - G))) * (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₂ * x₃ + γ * (1 - γ) * (3 - x₁)) + ((G * (1 - G)) * y₁^2 - 3 * (G * (1 - G)) * y₁ - (G * (1 - G)) * y₂ + 3 * (G * (1 - G))) * (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₁ * x₂)) + ((G * (1 - G)) * y₁ * y₂ - (G * (1 - G)) * y₁) * (γ ^ 2 * x₀ * x₁ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₂)) := by
    linear_combination (-(G * (1 - G)) * y₁^2 * y₂ + 3 * (G * (1 - G)) * y₁ + (G * (1 - G)) * y₂ - 3 * (G * (1 - G))) * e12 + ((G * (1 - G)) * y₁^2 - 3 * (G * (1 - G)) * y₁ - (G * (1 - G)) * y₂ + 3 * (G * (1 - G))) * e13 + ((G * (1 - G)) * y₁ * y₂ - (G * (1 - G)) * y₁) * e23
  have hW : (G * (1 - G) * (1 - y₁) * (1 - y₂) * (3 - y₁ - y₂ - y₁ * y₂)) * W = (1 - y₁) * (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₂ * x₃ + γ * (1 - γ) * (3 - x₁)) + (y₁ * y₂ - 1) * (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₁ * x₂)) + (1 - y₂) * (γ ^ 2 * x₀ * x₁ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₂)) := by
    linear_combination (1 - y₁) * e12 + (y₁ * y₂ - 1) * e13 + (1 - y₂) * e23
  have hx₀ : x₀ = 2 - x₁ - (1 - γ) * ((1 - x₂) + (1 - x₃)) / γ := by
    field_simp
    linear_combination hD
  refine mul_left_cancel₀ hΔ ?_
  have e : (G * (1 - G) * (1 - y₁) * (1 - y₂) * (3 - y₁ - y₂ - y₁ * y₂)) * (U * y₁ + V * y₂ + 2 * (G * (1 - G)) * W) =
      (((G * (1 - G)) * y₁ * y₂ - (G * (1 - G)) * y₂) * (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₂ * x₃ + γ * (1 - γ) * (3 - x₁)) + (-(G * (1 - G)) * y₁ + (G * (1 - G)) * y₂^2 - 3 * (G * (1 - G)) * y₂ + 3 * (G * (1 - G))) * (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₁ * x₂)) + (-(G * (1 - G)) * y₁ * y₂^2 + (G * (1 - G)) * y₁ + 3 * (G * (1 - G)) * y₂ - 3 * (G * (1 - G))) * (γ ^ 2 * x₀ * x₁ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₂))) * y₁ + ((-(G * (1 - G)) * y₁^2 * y₂ + 3 * (G * (1 - G)) * y₁ + (G * (1 - G)) * y₂ - 3 * (G * (1 - G))) * (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₂ * x₃ + γ * (1 - γ) * (3 - x₁)) + ((G * (1 - G)) * y₁^2 - 3 * (G * (1 - G)) * y₁ - (G * (1 - G)) * y₂ + 3 * (G * (1 - G))) * (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₁ * x₂)) + ((G * (1 - G)) * y₁ * y₂ - (G * (1 - G)) * y₁) * (γ ^ 2 * x₀ * x₁ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₂))) * y₂ +
        2 * (G * (1 - G)) * ((1 - y₁) * (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₂ * x₃ + γ * (1 - γ) * (3 - x₁)) + (y₁ * y₂ - 1) * (γ ^ 2 * x₀ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₁ * x₂)) + (1 - y₂) * (γ ^ 2 * x₀ * x₁ + (1 - γ) ^ 2 * x₃ + γ * (1 - γ) * (3 - x₂))) := by
    linear_combination y₁ * hU + y₂ * hV + 2 * (G * (1 - G)) * hW
  rw [e]
  subst hy₁ hy₂ hx₀
  field_simp
  ring

set_option maxHeartbeats 40000000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **Bad diamond II** (`k = 4`, one taxon at positions `1`, `2`, `3`): the closed form depends on
the parameters through `γ(1 - x₁)`, `(1-γ)(1 - x₂)` and the three quantities of the pairs of the
hybrid component, the separations of the hybrid component multiplied by `L`. -/
theorem pcf_badDiamond2 (γ γ' L : ℝ) (x x' : ℕ → ℝ) (hγ₀ : γ' ≠ 0) (hγ₁ : 1 - γ' ≠ 0)
    (h1 : x' 1 = 1 - γ * (1 - x 1) / γ') (h2 : x' 2 = 1 - (1 - γ) * (1 - x 2) / (1 - γ'))
    (e12 : L * (γ' ^ 2 * x' 0 + (1 - γ') ^ 2 * x' 2 * x' 3 + γ' * (1 - γ') * (3 - x' 1)) =
      γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 2 * x 3 + γ * (1 - γ) * (3 - x 1))
    (e13 : L * (γ' ^ 2 * x' 0 + (1 - γ') ^ 2 * x' 3 + γ' * (1 - γ') * (3 - x' 1 * x' 2)) =
      γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 3 + γ * (1 - γ) * (3 - x 1 * x 2))
    (e23 : L * (γ' ^ 2 * x' 0 * x' 1 + (1 - γ') ^ 2 * x' 3 + γ' * (1 - γ') * (3 - x' 2)) =
      γ ^ 2 * x 0 * x 1 + (1 - γ) ^ 2 * x 3 + γ * (1 - γ) * (3 - x 2)) :
    ∀ pos : Fin 4 → ℕ, (∀ l, pos l < 4) →
      (#(univ.filter fun l => pos l = 0) ≤ 2 ∧ #(univ.filter fun l => pos l = 1) ≤ 1 ∧
        #(univ.filter fun l => pos l = 2) ≤ 1 ∧ #(univ.filter fun l => pos l = 3) ≤ 1) →
      ∀ π : ℕ → ℝ, pairCycleCFx 4 γ x π pos =
        pairCycleCFx 4 γ' x' (fun i => (if i = 0 then L else 1) * π i) pos := by
  refine forall_pos _ _ fun p₀ h₀ p₁ h₁ p₂ h₂ p₃ h₃ hC π => ?_
  interval_cases p₀ <;> interval_cases p₁ <;> interval_cases p₂ <;> interval_cases p₃ <;>
    first
    | exact absurd hC (by decide)
    | (conv_lhs => pcf_eval); (conv_rhs => pcf_eval)
      first
      | ((try rw [h1]); (try rw [h2])
         all_goals first | ring1 | (field_simp; ring1) | (field_simp; done))
      | linear_combination (2 / 3 * π 0) * e12
      | linear_combination (-2 / 3 * π 0) * e12
      | linear_combination (1 / 3 * π 0) * e12
      | linear_combination (-1 / 3 * π 0) * e12
      | linear_combination (2 / 3 * π 0) * e13
      | linear_combination (-2 / 3 * π 0) * e13
      | linear_combination (1 / 3 * π 0) * e13
      | linear_combination (-1 / 3 * π 0) * e13
      | linear_combination (2 / 3 * π 0) * e23
      | linear_combination (-2 / 3 * π 0) * e23
      | linear_combination (1 / 3 * π 0) * e23
      | linear_combination (-1 / 3 * π 0) * e23

set_option maxHeartbeats 80000000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **A diamond with one taxon at positions `1` and `3`**: as `Snaq.pcf_badDiamond2`, with also the
quantity of the pairs of the hybrid component and of the component at position `2`. -/
theorem pcf_diamondD (γ γ' L : ℝ) (x x' : ℕ → ℝ) (hγ₀ : γ' ≠ 0) (hγ₁ : 1 - γ' ≠ 0)
    (h1 : x' 1 = 1 - γ * (1 - x 1) / γ') (h2 : x' 2 = 1 - (1 - γ) * (1 - x 2) / (1 - γ'))
    (e12 : L * (γ' ^ 2 * x' 0 + (1 - γ') ^ 2 * x' 2 * x' 3 + γ' * (1 - γ') * (3 - x' 1)) =
      γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 2 * x 3 + γ * (1 - γ) * (3 - x 1))
    (e13 : L * (γ' ^ 2 * x' 0 + (1 - γ') ^ 2 * x' 3 + γ' * (1 - γ') * (3 - x' 1 * x' 2)) =
      γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 3 + γ * (1 - γ) * (3 - x 1 * x 2))
    (e23 : L * (γ' ^ 2 * x' 0 * x' 1 + (1 - γ') ^ 2 * x' 3 + γ' * (1 - γ') * (3 - x' 2)) =
      γ ^ 2 * x 0 * x 1 + (1 - γ) ^ 2 * x 3 + γ * (1 - γ) * (3 - x 2))
    (eH : L * (γ' ^ 2 * x' 0 * x' 1 + (1 - γ') ^ 2 * x' 2 * x' 3 + 2 * γ' * (1 - γ')) =
      γ ^ 2 * x 0 * x 1 + (1 - γ) ^ 2 * x 2 * x 3 + 2 * γ * (1 - γ)) :
    ∀ pos : Fin 4 → ℕ, (∀ l, pos l < 4) →
      (#(univ.filter fun l => pos l = 0) ≤ 2 ∧ #(univ.filter fun l => pos l = 1) ≤ 1 ∧
        #(univ.filter fun l => pos l = 2) ≤ 2 ∧ #(univ.filter fun l => pos l = 3) ≤ 1) →
      ∀ π : ℕ → ℝ, pairCycleCFx 4 γ x π pos =
        pairCycleCFx 4 γ' x' (fun i => (if i = 0 then L else 1) * π i) pos := by
  refine forall_pos _ _ fun p₀ h₀ p₁ h₁ p₂ h₂ p₃ h₃ hC π => ?_
  interval_cases p₀ <;> interval_cases p₁ <;> interval_cases p₂ <;> interval_cases p₃ <;>
    first
    | exact absurd hC (by decide)
    | (conv_lhs => pcf_eval); (conv_rhs => pcf_eval)
      first
      | ((try rw [h1]); (try rw [h2])
         all_goals first | ring1 | (field_simp; ring1) | (field_simp; done))
      | linear_combination (2 / 3 * π 0) * e12
      | linear_combination (-2 / 3 * π 0) * e12
      | linear_combination (1 / 3 * π 0) * e12
      | linear_combination (-1 / 3 * π 0) * e12
      | linear_combination (2 / 3 * π 0) * e13
      | linear_combination (-2 / 3 * π 0) * e13
      | linear_combination (1 / 3 * π 0) * e13
      | linear_combination (-1 / 3 * π 0) * e13
      | linear_combination (2 / 3 * π 0) * e23
      | linear_combination (-2 / 3 * π 0) * e23
      | linear_combination (1 / 3 * π 0) * e23
      | linear_combination (-1 / 3 * π 0) * e23
      | linear_combination (2 / 3 * π 0 * π 2) * eH
      | linear_combination (-2 / 3 * π 0 * π 2) * eH
      | linear_combination (1 / 3 * π 0 * π 2) * eH
      | linear_combination (-1 / 3 * π 0 * π 2) * eH

end Snaq
