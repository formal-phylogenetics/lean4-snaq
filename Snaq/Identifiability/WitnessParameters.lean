module

public import Snaq.Identifiability.Witness
public import Snaq.Identifiability.WitnessAlgebra

/-! # Witnesses of non-identifiability on `n` taxa

Networks with the shape of `N`, under A1, with the quartet CFs of `N` and another inheritance
probability, for the cycles of `Snaq.twoCycle_not_identifiable` and
`Snaq.badDiamond1_not_identifiable`. The constructions are the formalization's own (the paper
counts algebraically independent equations with Macaulay2): the inheritance probability moves to
`γ'`, and the edges of the cycle follow so that the quantities the CFs depend on stay
(`Snaq.pcf_two`; `Snaq.badDiamond1_witness`, `Snaq.pcf_badDiamond1`). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

universe u

local notation "PNet" => Phylogenetics.Net

variable {X : Type u} [DecidableEq X] {N : PNet X} (Ω : N.Cycle)

/-- **For `k = 2` the parameters are not identifiable** (`Snaq.twoCycle_not_identifiable`): for
`γ'` near `γ`, the hybrid edge of `γ'` takes the length that keeps
`γ'² x₀' + (1-γ')² x₁ + 2γ'(1-γ')`, by continuity in `γ'`. -/
theorem twoCycle_notIdentifiable (hA : A1Pos N) (hk : Ω.size = 2) : NotIdentifiable N Ω := by
  have hA1 := A1_of_A1Pos hA
  set γ := Ω.γ with hγdef
  obtain ⟨hγ0, hγ1⟩ := gamma_mem_A1 Ω hA1
  have hx0 : 0 < Real.exp (-Ω.edgeLen 0) := Real.exp_pos _
  have hx0' := expEdge_lt_one_of_A1Pos Ω hA (m := 0) (by omega)
  set x0 := Real.exp (-Ω.edgeLen 0)
  set x1 := Real.exp (-Ω.edgeLen 1)
  set p2 := γ ^ 2 * x0 + (1 - γ) ^ 2 * x1 + 2 * γ * (1 - γ) with hp2
  set f : ℝ → ℝ := fun g => (p2 - (1 - g) ^ 2 * x1 - 2 * g * (1 - g)) / g ^ 2 with hf
  have hγne : γ ≠ 0 := hγ0.ne'
  have hfγ : f γ = x0 := by
    simp only [hf, hp2]
    field_simp
    ring
  have hcont : ContinuousAt f γ := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 hγ0.ne')
  have hev : ∀ᶠ g in nhds γ, f g ∈ Set.Ioo 0 1 ∧ g ∈ Set.Ioo 0 1 :=
    (hcont.eventually (isOpen_Ioo.mem_nhds (hfγ ▸ ⟨hx0, hx0'⟩))).and
      (isOpen_Ioo.mem_nhds ⟨hγ0, hγ1⟩)
  obtain ⟨g, hne, ⟨hf0, hf1⟩, hg0, hg1⟩ := exists_ne_of_eventually hev
  refine notIdentifiable_of_reparam Ω hA1 g ⟨hg0, hg1⟩ hne (setEdge Ω 0 (-Real.log (f g)))
    (fun _ => 1) (setEdge_cond Ω (Or.inr (neg_pos.2 (Real.log_neg hf0 hf1)))) (fun _ => one_pos)
    (lam_one Ω hA1).1 (lam_one Ω hA1).2 fun pos π hpos htwo _ => ?_
  rw [hk] at hpos ⊢
  refine pcf_two γ g _ _ ?_ pos hpos ⟨htwo 0, htwo 1⟩ π
  rw [exp_setEdge_self Ω hf0, exp_setEdge_of_ne Ω (by norm_num : (1 : ℕ) ≠ 0)]
  simp only [hf, hp2, expEdge]
  field_simp
  ring

/-- **The parameters of a witness for a bad diamond I**: with `X = γ(1 - x₁)` and
`Y = (1-γ)(1 - x₂)`, the inheritance probability `γ' = (γ + X)/2` and the tree edges
`x₁' = 1 - X/γ'` and `x₂' = 1 - Y/(1-γ')` keep `X` and `Y`. -/
theorem badDiamond1_witness (hA : A1 N) (hk : Ω.size = 4) :
    ∃ (g : ℝ) (w' : ℕ → ℝ), (0 < g ∧ g < 1) ∧ g ≠ Ω.γ ∧
      (∀ m < Ω.size, w' m = Ω.edgeLen m ∨ 0 < w' m) ∧
      Real.exp (-w' 1) = 1 - Ω.γ * (1 - Real.exp (-Ω.edgeLen 1)) / g ∧
      Real.exp (-w' 2) = 1 - (1 - Ω.γ) * (1 - Real.exp (-Ω.edgeLen 2)) / (1 - g) := by
  set γ := Ω.γ with hγdef
  obtain ⟨hγ0, hγ1⟩ := gamma_mem_A1 Ω hA
  have hx1 : 0 < Real.exp (-Ω.edgeLen 1) := Real.exp_pos _
  have hx1' := expEdge_lt_one Ω hA (m := 1) le_rfl (by omega)
  have hx2 : 0 < Real.exp (-Ω.edgeLen 2) := Real.exp_pos _
  have hx2' := expEdge_lt_one Ω hA (m := 2) (by omega) (by omega)
  set x1 := Real.exp (-Ω.edgeLen 1)
  set x2 := Real.exp (-Ω.edgeLen 2)
  set XX := γ * (1 - x1) with hXX
  set YY := (1 - γ) * (1 - x2) with hYY
  have hX0 : 0 < XX := mul_pos hγ0 (by linarith)
  have hXγ : XX < γ := by nlinarith
  have hY0 : 0 < YY := mul_pos (by linarith) (by linarith)
  have hYγ : YY < 1 - γ := by nlinarith
  set g := (γ + XX) / 2 with hg
  have hg0 : 0 < g := by linarith
  have hg1 : g < 1 := by linarith
  have hgX : XX < g := by linarith
  have hgY : YY < 1 - g := by linarith
  set y1 := 1 - XX / g with hy1
  set y2 := 1 - YY / (1 - g) with hy2
  have hy10 : 0 < y1 := by rw [hy1, sub_pos, div_lt_one hg0]; exact hgX
  have hy11 : y1 < 1 := by
    rw [hy1, sub_lt_self_iff]; exact div_pos hX0 hg0
  have hy20 : 0 < y2 := by rw [hy2, sub_pos, div_lt_one (by linarith)]; exact hgY
  have hy21 : y2 < 1 := by
    rw [hy2, sub_lt_self_iff]; exact div_pos hY0 (by linarith)
  set w' : ℕ → ℝ := fun m => if m = 1 then -Real.log y1 else if m = 2 then -Real.log y2
    else Ω.edgeLen m with hw'
  have hw1 : w' 1 = -Real.log y1 := by simp [hw']
  have hw2 : w' 2 = -Real.log y2 := by simp [hw']
  refine ⟨g, w', ⟨hg0, hg1⟩, by linarith, fun m _ => ?_, ?_, ?_⟩
  · simp only [hw']
    split_ifs
    · exact Or.inr (neg_pos.2 (Real.log_neg hy10 hy11))
    · exact Or.inr (neg_pos.2 (Real.log_neg hy20 hy21))
    · exact Or.inl rfl
  · rw [hw1, neg_neg, Real.exp_log hy10]
  · rw [hw2, neg_neg, Real.exp_log hy20]

/-- **Bad diamond I: `(γ, t₀, t₁)` is not identifiable** (`Snaq.badDiamond1_not_identifiable`):
with `X = γ(1 - x₁)` and `Y = (1-γ)(1 - x₂)`, any `γ' ∈ (X, 1 - Y)` with the tree edges
`x₁' = 1 - X/γ'` and `x₂' = 1 - Y/(1-γ')` gives the same CFs (`Snaq.pcf_badDiamond1`); the witness
takes `γ' = (γ + X)/2` (`Snaq.badDiamond1_witness`). -/
theorem badDiamond1_notIdentifiable (hA : A1 N) (hk : Ω.size = 4)
    (h0 : #(Ω.component 0) = 1) (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1) :
    NotIdentifiable N Ω := by
  obtain ⟨g, w', ⟨hg0, hg1⟩, hne, hw', e1, e2⟩ := badDiamond1_witness Ω hA hk
  refine notIdentifiable_of_reparam Ω hA g ⟨hg0, hg1⟩ hne w' (fun _ => 1) hw' (fun _ => one_pos)
    (lam_one Ω hA).1 (lam_one Ω hA).2 fun pos π hpos htwo hle => ?_
  rw [hk] at hpos ⊢
  exact pcf_badDiamond1 Ω.γ g _ _ hg0.ne' (by linarith) e1 e2 pos hpos
    ⟨(hle 0).trans_eq h0, (hle 1).trans_eq h1, htwo 2, (hle 3).trans_eq h3⟩ π

end Snaq
