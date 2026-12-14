module

public import Snaq.Identifiability.Witness
public import Snaq.Identifiability.WitnessAlgebra

/-! # A 3-cycle is not identifiable

The witness of `Snaq.threeCycle_not_identifiable`, the formalization's own construction (the paper
counts algebraically independent equations with Macaulay2). The quartet CFs of a 3-cycle are
functions of the quantities of `Snaq.pcf_three`; for `γ'` near `γ` they are kept by:

* `x₁'`, the root below `1` of `γ'(1-γ')(1 - x)² = κ x`, `κ = γ(1-γ)(1 - x₁)²/x₁`, which keeps
  the product of the first two quantities divided by the third;
* the separations of the components `1` and `2` multiplied by `l₁ = (γ + (1-γ)x₁)/(γ' + (1-γ')x₁')`
  and `l₂ = ((1-γ) + γx₁)/((1-γ') + γ'x₁')`;
* the hybrid edges and the factor `l₀` of the separations of the hybrid component, from the linear
  system of the pairs of that component (`Snaq.solve_three`).

All are continuous in `γ'` and take the values of `N` at `γ' = γ`, so that the lengths and the
inheritance probability stay in the range of A1 for `γ'` near `γ`. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

universe u

local notation "PNet" => Phylogenetics.Net

variable {X : Type u} [DecidableEq X] {N : PNet X} (Ω : N.Cycle)

/-- The root below `1` of `c (1 - y)² = κ y`. -/
def rootBelow (c κ : ℝ) : ℝ := ((2 * c + κ) - Real.sqrt ((2 * c + κ) ^ 2 - 4 * c ^ 2)) / (2 * c)

theorem rootBelow_quad {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    c * (1 - rootBelow c κ) ^ 2 = κ * rootBelow c κ := by
  have hΔ : 0 ≤ (2 * c + κ) ^ 2 - 4 * c ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hΔ
  set s := Real.sqrt ((2 * c + κ) ^ 2 - 4 * c ^ 2)
  set y := rootBelow c κ with hydef
  have h2cy : 2 * c * y = 2 * c + κ - s := by
    show 2 * c * ((2 * c + κ - s) / (2 * c)) = _
    field_simp
  have key : (2 * c) ^ 2 * (c * (1 - y) ^ 2 - κ * y) =
      c * (s ^ 2 - ((2 * c + κ) ^ 2 - 4 * c ^ 2)) := by
    linear_combination (-c * (4 * c - 2 * c * y - (2 * c + κ) + s) - 2 * c * κ) * h2cy
  rw [hs, sub_self, mul_zero] at key
  have := (mul_eq_zero.1 key).resolve_left (by positivity)
  linarith

theorem rootBelow_eq {c x : ℝ} (hc : 0 < c) (hx0 : 0 < x) (hx1 : x < 1) :
    rootBelow c (c * (1 - x) ^ 2 / x) = x := by
  have hr : 0 ≤ c * (1 - x) * (1 + x) / x := by
    apply div_nonneg _ hx0.le
    apply mul_nonneg (mul_nonneg hc.le (by linarith)) (by linarith)
  have hΔ : (2 * c + c * (1 - x) ^ 2 / x) ^ 2 - 4 * c ^ 2 = (c * (1 - x) * (1 + x) / x) ^ 2 := by
    field_simp
    ring
  unfold rootBelow
  rw [hΔ, Real.sqrt_sq hr]
  field_simp
  ring

theorem continuousAt_rootBelow {f : ℝ → ℝ} {a κ : ℝ} (hf : ContinuousAt f a) (hfa : f a ≠ 0) :
    ContinuousAt (fun g => rootBelow (f g) κ) a := by
  unfold rootBelow
  refine ContinuousAt.div ?_ (by fun_prop) (by simpa using hfa)
  exact ContinuousAt.sub (by fun_prop) (ContinuousAt.sqrt (by fun_prop))

/-- The witness of `Snaq.threeCycle_notIdentifiable` from the parameters of the curve at `g`. -/
theorem notIdentifiable_three_of (hA : A1 N) (hk : Ω.size = 3) {g y L l₁ l₂ X0 X2 c₀ : ℝ}
    (hne : g ≠ Ω.γ) (hg : 0 < g ∧ g < 1) (hy : 0 < y ∧ y < 1) (hX00 : 0 < X0) (hX01 : X0 < 1)
    (hX20 : 0 < X2) (hX21 : X2 < 1) (hL0 : 0 < L) (hl10 : 0 < l₁) (hl20 : 0 < l₂)
    (hc₀ : ∀ i, Real.log ((fun i => if i = 0 then L else if i = 1 then l₁ else if i = 2 then l₂
      else 1) i) < c₀)
    (hlam : ∀ lam : ℕ → ℝ, (∀ i, Real.log (lam i) < c₀) →
      (∀ i b M, (cyclePendants Ω).getD i none = some (b, M) → 0 < b - Real.log (lam i)) ∧
      (Ω.top ≠ N → ∀ ℓ ∈ Net.holeLens (Net.punch Ω.top N),
        0 < ℓ - Real.log (lam (Ω.side₁.nodes.length + 1))))
    (r1 : l₁ * (g + (1 - g) * y) = Ω.γ + (1 - Ω.γ) * Real.exp (-Ω.edgeLen 1))
    (r2 : l₂ * ((1 - g) + g * y) = (1 - Ω.γ) + Ω.γ * Real.exp (-Ω.edgeLen 1))
    (r3 : l₁ * l₂ * y = Real.exp (-Ω.edgeLen 1))
    (r4 : L * (g ^ 2 * X0 + (1 - g) ^ 2 * X2 + g * (1 - g) * (3 - y)) =
      Ω.γ ^ 2 * Real.exp (-Ω.edgeLen 0) + (1 - Ω.γ) ^ 2 * Real.exp (-Ω.edgeLen 2) +
        Ω.γ * (1 - Ω.γ) * (3 - Real.exp (-Ω.edgeLen 1)))
    (r5 : L * l₁ * (g ^ 2 * X0 + (1 - g) ^ 2 * y * X2 + 2 * g * (1 - g)) =
      Ω.γ ^ 2 * Real.exp (-Ω.edgeLen 0) +
        (1 - Ω.γ) ^ 2 * Real.exp (-Ω.edgeLen 1) * Real.exp (-Ω.edgeLen 2) +
        2 * (Ω.γ * (1 - Ω.γ)))
    (r6 : L * l₂ * (g ^ 2 * X0 * y + (1 - g) ^ 2 * X2 + 2 * g * (1 - g)) =
      Ω.γ ^ 2 * Real.exp (-Ω.edgeLen 0) * Real.exp (-Ω.edgeLen 1) +
        (1 - Ω.γ) ^ 2 * Real.exp (-Ω.edgeLen 2) + 2 * (Ω.γ * (1 - Ω.γ))) :
    NotIdentifiable N Ω := by
  set w' : ℕ → ℝ := fun m => if m = 0 then -Real.log X0 else if m = 1 then -Real.log y
    else if m = 2 then -Real.log X2 else Ω.edgeLen m with hw'
  have hw0 : w' 0 = -Real.log X0 := by simp [hw']
  have hw1 : w' 1 = -Real.log y := by simp [hw']
  have hw2 : w' 2 = -Real.log X2 := by simp [hw']
  obtain ⟨hpend, hhole⟩ := hlam _ hc₀
  refine notIdentifiable_of_reparam Ω hA g hg hne w' _ (fun m _ => ?_) (fun i => ?_) hpend
    hhole fun pos π hpos htwo _ => ?_
  · simp only [hw']
    split_ifs
    · exact Or.inr (neg_pos.2 (Real.log_neg hX00 hX01))
    · exact Or.inr (neg_pos.2 (Real.log_neg hy.1 hy.2))
    · exact Or.inr (neg_pos.2 (Real.log_neg hX20 hX21))
    · exact Or.inl rfl
  · rcases i with _ | _ | _ | i
    · exact hL0
    · exact hl10
    · exact hl20
    · exact one_pos
  · rw [hk] at hpos ⊢
    have e0 : Real.exp (-w' 0) = X0 := by rw [hw0, neg_neg, Real.exp_log hX00]
    have e1 : Real.exp (-w' 1) = y := by rw [hw1, neg_neg, Real.exp_log hy.1]
    have e2 : Real.exp (-w' 2) = X2 := by rw [hw2, neg_neg, Real.exp_log hX20]
    refine pcf_three Ω.γ g L l₁ l₂ (expEdge Ω) (fun m => Real.exp (-w' m)) ?_ ?_ ?_ ?_ ?_ ?_
      pos hpos ⟨htwo 0, htwo 1, htwo 2⟩ π
    · simp only [e1]; exact r1
    · simp only [e1]; linear_combination r2
    · simp only [e1]; exact r3
    · simp only [e0, e1, e2, expEdge]; linear_combination r4
    · simp only [e0, e1, e2, expEdge]; linear_combination r5
    · simp only [e0, e1, e2, expEdge]; linear_combination r6

set_option maxHeartbeats 1000000 in
/-- **For `k = 3` the parameters are not identifiable** (`Snaq.threeCycle_not_identifiable`), for
every size of the components: the curve of parameters of this module's header, at some `γ' ≠ γ`
near `γ`. -/
theorem threeCycle_notIdentifiable (hA : A1Pos N) (hk : Ω.size = 3) : NotIdentifiable N Ω := by
  have hA1 := A1_of_A1Pos hA
  set γ := Ω.γ with hγdef
  obtain ⟨hγ0, hγ1⟩ := gamma_mem_A1 Ω hA1
  have hγ0' : 0 < γ := hγ0
  have hγ1' : γ < 1 := hγ1
  have hx0 : 0 < Real.exp (-Ω.edgeLen 0) := Real.exp_pos _
  have hx1 : 0 < Real.exp (-Ω.edgeLen 1) := Real.exp_pos _
  have hx2 : 0 < Real.exp (-Ω.edgeLen 2) := Real.exp_pos _
  have hx0' := expEdge_lt_one_of_A1Pos Ω hA (m := 0) (by omega)
  have hx1' := expEdge_lt_one_of_A1Pos Ω hA (m := 1) (by omega)
  have hx2' := expEdge_lt_one_of_A1Pos Ω hA (m := 2) (by omega)
  set x0 := Real.exp (-Ω.edgeLen 0) with hx0def
  set x1 := Real.exp (-Ω.edgeLen 1) with hx1def
  set x2 := Real.exp (-Ω.edgeLen 2) with hx2def
  set c := γ * (1 - γ) with hcdef
  have hc : 0 < c := mul_pos hγ0' (by linarith)
  set κ := c * (1 - x1) ^ 2 / x1 with hκdef
  have hκ : 0 < κ := div_pos (mul_pos hc (by nlinarith)) hx1
  set A₁ := γ + (1 - γ) * x1 with hA₁
  set A₂ := (1 - γ) + γ * x1 with hA₂
  have hA₁0 : 0 < A₁ := by positivity
  have hA₂0 : 0 < A₂ := by nlinarith
  set Y4 := γ ^ 2 * x0 + (1 - γ) ^ 2 * x2 + c * (3 - x1) with hY4
  set Y5 := γ ^ 2 * x0 + (1 - γ) ^ 2 * x1 * x2 + 2 * c with hY5
  set Y6 := γ ^ 2 * x0 * x1 + (1 - γ) ^ 2 * x2 + 2 * c with hY6
  -- the curve
  set cf : ℝ → ℝ := fun g => g * (1 - g) with hcf
  set yf : ℝ → ℝ := fun g => rootBelow (cf g) κ with hyf
  set l1f : ℝ → ℝ := fun g => A₁ / (g + (1 - g) * yf g) with hl1f
  set l2f : ℝ → ℝ := fun g => A₂ / ((1 - g) + g * yf g) with hl2f
  set Lf : ℝ → ℝ := fun g =>
    (Y5 / l1f g + Y6 / l2f g - (1 + yf g) * Y4) / (cf g * (1 - yf g) ^ 2) with hLf
  set sf : ℝ → ℝ := fun g => Y4 - cf g * (3 - yf g) * Lf g with hsf
  set Df : ℝ → ℝ := fun g => (Y5 / l1f g - Y6 / l2f g) / (1 - yf g) with hDf
  set uf : ℝ → ℝ := fun g => (sf g + Df g) / 2 with huf
  set vf : ℝ → ℝ := fun g => (sf g - Df g) / 2 with hvf
  set x0f : ℝ → ℝ := fun g => uf g / (Lf g * g ^ 2) with hx0f
  set x2f : ℝ → ℝ := fun g => vf g / (Lf g * (1 - g) ^ 2) with hx2f
  -- the values at `γ`
  have hyγ : yf γ = x1 := rootBelow_eq hc hx1 hx1'
  have hl1γ : l1f γ = 1 := by
    simp only [hl1f, hyγ]
    exact (div_eq_one_iff_eq hA₁0.ne').2 rfl
  have hl2γ : l2f γ = 1 := by
    simp only [hl2f, hyγ]
    exact (div_eq_one_iff_eq hA₂0.ne').2 rfl
  have h1x : 1 - x1 ≠ 0 := by linarith
  have hLγ : Lf γ = 1 := by
    simp only [hLf, hl1γ, hl2γ, hyγ, div_one, hcf]
    rw [div_eq_one_iff_eq (mul_ne_zero hc.ne' (pow_ne_zero 2 h1x))]
    simp only [hY4, hY5, hY6, hcdef]
    ring
  have hsγ : sf γ = γ ^ 2 * x0 + (1 - γ) ^ 2 * x2 := by
    simp only [hsf, hLγ, hyγ, hcf, hY4, hcdef]
    ring
  have hDγ : Df γ = γ ^ 2 * x0 - (1 - γ) ^ 2 * x2 := by
    simp only [hDf, hl1γ, hl2γ, hyγ, div_one, hY5, hY6]
    field_simp
    ring
  have hx0γ : x0f γ = x0 := by
    simp only [hx0f, huf, hsγ, hDγ, hLγ]
    field_simp
    ring
  have hx2γ : x2f γ = x2 := by
    simp only [hx2f, hvf, hsγ, hDγ, hLγ]
    have : (1 - γ) ≠ 0 := by linarith
    field_simp
    ring
  -- continuity at `γ`
  have ccf : ContinuousAt cf γ := by fun_prop
  have cy : ContinuousAt yf γ := continuousAt_rootBelow ccf (by simp only [hcf]; positivity)
  have hd1 : γ + (1 - γ) * yf γ ≠ 0 := by rw [hyγ]; exact hA₁0.ne'
  have hd2 : (1 - γ) + γ * yf γ ≠ 0 := by rw [hyγ]; linarith
  have cl1 : ContinuousAt l1f γ := ContinuousAt.div (by fun_prop) (by fun_prop) hd1
  have cl2 : ContinuousAt l2f γ := ContinuousAt.div (by fun_prop) (by fun_prop) hd2
  have hl1ne : l1f γ ≠ 0 := by rw [hl1γ]; exact one_ne_zero
  have hl2ne : l2f γ ≠ 0 := by rw [hl2γ]; exact one_ne_zero
  have c51 : ContinuousAt (fun g => Y5 / l1f g) γ := ContinuousAt.div (by fun_prop) cl1 hl1ne
  have c62 : ContinuousAt (fun g => Y6 / l2f g) γ := ContinuousAt.div (by fun_prop) cl2 hl2ne
  have hcγ : cf γ * (1 - yf γ) ^ 2 ≠ 0 := by
    rw [hyγ]; exact mul_ne_zero (by simp only [hcf]; positivity) (pow_ne_zero 2 h1x)
  have cL : ContinuousAt Lf γ := ContinuousAt.div (by fun_prop) (by fun_prop) hcγ
  have cs : ContinuousAt sf γ := by simp only [hsf]; fun_prop
  have cD : ContinuousAt Df γ := ContinuousAt.div (by fun_prop) (by fun_prop)
    (by rw [hyγ]; exact h1x)
  have cu : ContinuousAt uf γ := by simp only [huf]; fun_prop
  have cv : ContinuousAt vf γ := by simp only [hvf]; fun_prop
  have cx0 : ContinuousAt x0f γ := ContinuousAt.div cu (by fun_prop)
    (by rw [hLγ]; exact mul_ne_zero one_ne_zero (pow_ne_zero 2 hγ0'.ne'))
  have cx2 : ContinuousAt x2f γ := ContinuousAt.div cv (by fun_prop)
    (by rw [hLγ]; exact mul_ne_zero one_ne_zero (pow_ne_zero 2 (by linarith)))
  -- near `γ`
  obtain ⟨c₀, hc₀, hlam⟩ := exists_lam_bound Ω hA1
  have he : (1 : ℝ) ∈ Set.Ioo 0 (Real.exp c₀) := ⟨one_pos, Real.one_lt_exp_iff.2 hc₀⟩
  have hev : ∀ᶠ g in nhds γ, g ∈ Set.Ioo 0 1 ∧ yf g ∈ Set.Ioo 0 1 ∧
      Lf g ∈ Set.Ioo 0 (Real.exp c₀) ∧ l1f g ∈ Set.Ioo 0 (Real.exp c₀) ∧
      l2f g ∈ Set.Ioo 0 (Real.exp c₀) ∧ x0f g ∈ Set.Ioo 0 1 ∧ x2f g ∈ Set.Ioo 0 1 :=
    (show ∀ᶠ g in nhds γ, g ∈ Set.Ioo 0 1 from isOpen_Ioo.mem_nhds ⟨hγ0', hγ1'⟩).and <|
      (cy.eventually (isOpen_Ioo.mem_nhds (hyγ ▸ ⟨hx1, hx1'⟩))).and <|
      (cL.eventually (isOpen_Ioo.mem_nhds (hLγ ▸ he))).and <|
      (cl1.eventually (isOpen_Ioo.mem_nhds (hl1γ ▸ he))).and <|
      (cl2.eventually (isOpen_Ioo.mem_nhds (hl2γ ▸ he))).and <|
      (cx0.eventually (isOpen_Ioo.mem_nhds (hx0γ ▸ ⟨hx0, hx0'⟩))).and
      (cx2.eventually (isOpen_Ioo.mem_nhds (hx2γ ▸ ⟨hx2, hx2'⟩)))
  obtain ⟨g, hne, ⟨hg0, hg1⟩, ⟨hy0, hy1⟩, ⟨hL0, hL1⟩, ⟨hl10, hl11⟩, ⟨hl20, hl21⟩,
    ⟨hX00, hX01⟩, ⟨hX20, hX21⟩⟩ := exists_ne_of_eventually hev
  -- the parameters at `g`
  set y := yf g with hy
  set L := Lf g with hL
  set l₁ := l1f g with hl₁
  set l₂ := l2f g with hl₂
  set X0 := x0f g with hX0
  set X2 := x2f g with hX2
  have hcg : 0 < cf g := mul_pos hg0 (by linarith)
  have hquad : cf g * (1 - y) ^ 2 = κ * y := rootBelow_quad hcg hκ
  have hd1g : g + (1 - g) * y ≠ 0 := by positivity
  have hd2g : (1 - g) + g * y ≠ 0 := by nlinarith
  have hy1' : 1 - y ≠ 0 := by linarith
  have r1 : l₁ * (g + (1 - g) * y) = A₁ := by
    simp only [hl₁, hl1f]; rw [div_mul_cancel₀ _ hd1g]
  have r2 : l₂ * ((1 - g) + g * y) = A₂ := by
    simp only [hl₂, hl2f]; rw [div_mul_cancel₀ _ hd2g]
  have r3 : l₁ * l₂ * y = x1 := by
    have e : (l₁ * (g + (1 - g) * y)) * (l₂ * ((1 - g) + g * y)) = A₁ * A₂ := by rw [r1, r2]
    have hcfg : cf g = g * (1 - g) := rfl
    have hAA : A₁ * A₂ = x1 + c * (1 - x1) ^ 2 := by simp only [hA₁, hA₂, hcdef]; ring
    have hl₁0 : l₁ ≠ 0 := hl10.ne'
    have hl₂0 : l₂ ≠ 0 := hl20.ne'
    have hκx : κ * x1 = c * (1 - x1) ^ 2 := by simp only [hκdef]; field_simp
    -- `(g + (1-g) y)((1-g) + g y) = y + g(1-g)(1-y)²`
    have e2 : (g + (1 - g) * y) * ((1 - g) + g * y) = y + cf g * (1 - y) ^ 2 := by
      rw [hcfg]; ring
    have : l₁ * l₂ * (y + cf g * (1 - y) ^ 2) = x1 + c * (1 - x1) ^ 2 := by
      rw [← hAA, ← e, ← e2]; ring
    rw [hquad] at this
    have hpos : 0 < y + κ * y := by positivity
    have : l₁ * l₂ * y * (1 + κ) = x1 * (1 + κ) := by linear_combination this - hκx
    exact mul_right_cancel₀ (by positivity) this
  obtain ⟨s1, s2, s3⟩ := solve_three (P := Y4) (Q := Y5 / l₁) (R := Y6 / l₂) hcg.ne' hy1'
  have hLdef : L = (Y5 / l₁ + Y6 / l₂ - (1 + y) * Y4) / (cf g * (1 - y) ^ 2) := rfl
  have hLne : L ≠ 0 := hL0.ne'
  have hgne : g ≠ 0 := hg0.ne'
  have hu : L * g ^ 2 * X0 = uf g := by
    simp only [hX0, hx0f]
    rw [← hL]
    field_simp
  have hv : L * (1 - g) ^ 2 * X2 = vf g := by
    have : (1 - g) ≠ 0 := by linarith
    simp only [hX2, hx2f]
    rw [← hL]
    field_simp
  have hug : uf g = (sf g + Df g) / 2 := rfl
  have hvg : vf g = (sf g - Df g) / 2 := rfl
  have hsg : sf g = Y4 - cf g * (3 - y) * L := rfl
  have hDg : Df g = (Y5 / l₁ - Y6 / l₂) / (1 - y) := rfl
  rw [← hLdef, ← hsg, ← hDg, ← hug, ← hvg] at s1 s2 s3
  have hcfg : cf g = g * (1 - g) := rfl
  rw [hcfg] at s1 s2 s3
  have s2' : l₁ * (uf g + vf g * y + 2 * (g * (1 - g)) * L) = Y5 := by
    rw [s2]; exact mul_div_cancel₀ _ hl10.ne'
  have s3' : l₂ * (uf g * y + vf g + 2 * (g * (1 - g)) * L) = Y6 := by
    rw [s3]; exact mul_div_cancel₀ _ hl20.ne'
  generalize uf g = U at hu s1 s2' s3'
  generalize vf g = V at hv s1 s2' s3'
  clear_value y L l₁ l₂ X0 X2
  have r4 : L * (g ^ 2 * X0 + (1 - g) ^ 2 * X2 + g * (1 - g) * (3 - y)) = Y4 := by
    linear_combination hu + hv + s1
  have r5 : L * l₁ * (g ^ 2 * X0 + (1 - g) ^ 2 * y * X2 + 2 * g * (1 - g)) = Y5 := by
    linear_combination l₁ * hu + l₁ * y * hv + s2'
  have r6 : L * l₂ * (g ^ 2 * X0 * y + (1 - g) ^ 2 * X2 + 2 * g * (1 - g)) = Y6 := by
    linear_combination l₂ * y * hu + l₂ * hv + s3'
  refine notIdentifiable_three_of Ω hA1 hk hne ⟨hg0, hg1⟩ ⟨hy0, hy1⟩ hX00 hX01 hX20 hX21 hL0
    hl10 hl20 (fun i => ?_) hlam r1 r2 r3 r4 r5 r6
  rcases i with _ | _ | _ | i
  · exact (Real.log_lt_iff_lt_exp hL0).2 hL1
  · exact (Real.log_lt_iff_lt_exp hl10).2 hl11
  · exact (Real.log_lt_iff_lt_exp hl20).2 hl21
  · simpa using hc₀

end Snaq
