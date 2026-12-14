module

public import Snaq.Identifiability.Witness
public import Snaq.Identifiability.WitnessAlgebra

/-! # Witnesses of non-detectability on `n` taxa

Networks with the shape of `N`, the parameters of `N'` (an inheritance probability `0` or `1`) and
the quartet CFs of `N`, for the cycles of `Snaq.twoCycle_not_detectable`,
`Snaq.threeCycle_hybridSingle_not_detectable` and `Snaq.threeCycle_hybridLarge_not_detectable`.
The constructions are the formalization's own (the paper's arguments are Macaulay2 computations it
does not give): the edge of the cycle that the lineages of `N'` follow takes the length that gives
the coalescence probabilities of `N` (`Snaq.pcf_two`, `Snaq.pcf_three_single₁`,
`Snaq.pcf_three_single₂`, `Snaq.pcf_three_large`). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

universe u

local notation "PNet" => Phylogenetics.Net

variable {X : Type u} [DecidableEq X] {N : PNet X} (Ω : N.Cycle)

/-- The edge lengths of `Ω`, the edge `k` set to `v`. -/
def setEdge (k : ℕ) (v : ℝ) (m : ℕ) : ℝ := if m = k then v else Ω.edgeLen m

theorem setEdge_cond {k : ℕ} {v : ℝ} (hv : v = Ω.edgeLen k ∨ 0 < v) :
    ∀ m < Ω.size, setEdge Ω k v m = Ω.edgeLen m ∨ 0 < setEdge Ω k v m := by
  intro m _
  unfold setEdge
  split_ifs with h
  · subst h; exact hv
  · exact Or.inl rfl

omit [DecidableEq X] in
theorem exp_setEdge_self {k : ℕ} {v : ℝ} (hv : 0 < v) :
    Real.exp (-setEdge Ω k (-Real.log v) k) = v := by
  rw [setEdge, ite_eq_left rfl, neg_neg, Real.exp_log hv]

omit [DecidableEq X] in
theorem exp_setEdge_of_ne {k : ℕ} {v : ℝ} {m : ℕ} (hm : m ≠ k) :
    Real.exp (-setEdge Ω k v m) = Real.exp (-Ω.edgeLen m) := by
  rw [setEdge, ite_eq_right hm]

/-- **A 2-cycle is never detectable** (`Snaq.twoCycle_not_detectable`): the lineages of `N'` take
the hybrid edge of `1 - γ`, whose length becomes `-log (γ² x₀ + (1-γ)² x₁ + 2γ(1-γ))`. -/
theorem twoCycle_undetectable (hA : A1 N) (hk : Ω.size = 2) : Undetectable N Ω := by
  set γ := Ω.γ with hγdef
  obtain ⟨hγ0, hγ1⟩ := gamma_mem_of_A1 Ω hA
  obtain ⟨hx0, hx0'⟩ := expEdge_mem Ω hA (m := 0) (by omega)
  obtain ⟨hx1, hx1'⟩ := expEdge_mem Ω hA (m := 1) (by omega)
  set x0 := Real.exp (-Ω.edgeLen 0)
  set x1 := Real.exp (-Ω.edgeLen 1)
  set p2 := γ ^ 2 * x0 + (1 - γ) ^ 2 * x1 + 2 * γ * (1 - γ) with hp2
  have hp2pos : 0 < p2 := by
    have : 0 < 2 * γ * (1 - γ) := by nlinarith
    positivity
  have hp2le : p2 ≤ 1 := by nlinarith [sq_nonneg γ, sq_nonneg (1 - γ)]
  have hv : -Real.log p2 = Ω.edgeLen 1 ∨ 0 < -Real.log p2 := by
    rcases hp2le.lt_or_eq with hlt | heq
    · exact Or.inr (neg_pos.2 (Real.log_neg hp2pos hlt))
    · left
      have hx1one : x1 = 1 := by nlinarith [sq_nonneg γ, mul_pos (sub_pos.2 hγ1) (sub_pos.2 hγ1)]
      rw [heq, Real.log_one, neg_zero]
      have := Real.exp_eq_one_iff (-Ω.edgeLen 1) |>.1 hx1one
      linarith
  refine undetectable_of_reparam Ω hA 0 (Or.inl rfl) (setEdge Ω 1 (-Real.log p2)) (fun _ => 1)
    (setEdge_cond Ω hv) (fun _ => one_pos) (lam_one Ω hA).1 (lam_one Ω hA).2
    fun pos π hpos htwo _ => ?_
  rw [hk] at hpos ⊢
  refine pcf_two γ 0 _ _ ?_ pos hpos ⟨htwo 0, htwo 1⟩ π
  rw [exp_setEdge_self Ω hp2pos, hp2]
  simp only [expEdge]
  ring

/-- **A 3-cycle whose hybrid node is above one taxon, next to a component of one taxon, is not
detectable** (`Snaq.threeCycle_hybridSingle_not_detectable`): the lineage of the hybrid component
of `N'` takes the hybrid edge next to the other component of one taxon, and the tree edge of the
cycle takes the length `-log (γ x₁ + 1 - γ)` (or `-log ((1-γ) x₁ + γ)`). -/
theorem threeCycle_hybridSingle_undetectable (hA : A1 N) (hk : Ω.size = 3)
    (h0 : #(Ω.component 0) = 1) (h12 : #(Ω.component 1) = 1 ∨ #(Ω.component 2) = 1) :
    Undetectable N Ω := by
  set γ := Ω.γ with hγdef
  obtain ⟨hγ0, hγ1⟩ := gamma_mem_of_A1 Ω hA
  have hx1 := expEdge_mem Ω hA (m := 1) (by omega)
  have hx1' := expEdge_lt_one Ω hA (m := 1) le_rfl (by omega)
  set x1 := Real.exp (-Ω.edgeLen 1)
  rcases h12 with h1 | h2
  · set y := γ * x1 + 1 - γ with hy
    have hy0 : 0 < y := by nlinarith
    have hy1 : y < 1 := by nlinarith
    refine undetectable_of_reparam Ω hA 1 (Or.inr rfl) (setEdge Ω 1 (-Real.log y)) (fun _ => 1)
      (setEdge_cond Ω (Or.inr (neg_pos.2 (Real.log_neg hy0 hy1)))) (fun _ => one_pos)
      (lam_one Ω hA).1 (lam_one Ω hA).2 fun pos π hpos htwo hle => ?_
    rw [hk] at hpos ⊢
    refine pcf_three_single₁ γ _ _ ?_ pos hpos ⟨(hle 0).trans_eq h0, (hle 1).trans_eq h1, htwo 2⟩ π
    rw [exp_setEdge_self Ω hy0]
  · set y := (1 - γ) * x1 + γ with hy
    have hy0 : 0 < y := by nlinarith
    have hy1 : y < 1 := by nlinarith
    refine undetectable_of_reparam Ω hA 0 (Or.inl rfl) (setEdge Ω 1 (-Real.log y)) (fun _ => 1)
      (setEdge_cond Ω (Or.inr (neg_pos.2 (Real.log_neg hy0 hy1)))) (fun _ => one_pos)
      (lam_one Ω hA).1 (lam_one Ω hA).2 fun pos π hpos htwo hle => ?_
    rw [hk] at hpos ⊢
    refine pcf_three_single₂ γ _ _ ?_ pos hpos ⟨(hle 0).trans_eq h0, htwo 1, (hle 2).trans_eq h2⟩ π
    rw [exp_setEdge_self Ω hy0]

/-- **A 3-cycle whose hybrid node is above the large subtree is not detectable when
`Y < e^{ℓ}`** (`Snaq.threeCycle_hybridLarge_not_detectable`), `Y` the factor
`γ² x₀ + (1-γ)² x₂ + γ(1-γ)(3 - x₁)` and `ℓ` the length of the child edge of the hybrid node: the
lineages of `N'` take the hybrid edge of `1 - γ`; that edge and the child edge of the hybrid node
both take the length `(ℓ - log Y)/2`, so that two lineages of the hybrid component reach the top
node apart with the probability `π Y` of `N`. -/
theorem threeCycle_hybridLarge_undetectable (hA : A1 N) (hk : Ω.size = 3)
    (h1 : #(Ω.component 1) = 1) (h2 : #(Ω.component 2) = 1)
    (hY : Ω.γ ^ 2 * Real.exp (-Ω.edgeLen 0) + (1 - Ω.γ) ^ 2 * Real.exp (-Ω.edgeLen 2) +
      Ω.γ * (1 - Ω.γ) * (3 - Real.exp (-Ω.edgeLen 1)) < Real.exp Ω.ℓ) :
    Undetectable N Ω := by
  set γ := Ω.γ with hγdef
  obtain ⟨hγ0, hγ1⟩ := gamma_mem_of_A1 Ω hA
  obtain ⟨hx0, -⟩ := expEdge_mem Ω hA (m := 0) (by omega)
  obtain ⟨hx1, hx1'⟩ := expEdge_mem Ω hA (m := 1) (by omega)
  obtain ⟨hx2, -⟩ := expEdge_mem Ω hA (m := 2) (by omega)
  set x0 := Real.exp (-Ω.edgeLen 0)
  set x1 := Real.exp (-Ω.edgeLen 1)
  set x2 := Real.exp (-Ω.edgeLen 2)
  set Y := γ ^ 2 * x0 + (1 - γ) ^ 2 * x2 + γ * (1 - γ) * (3 - x1) with hYdef
  have hY0 : 0 < Y := by
    have : 0 < γ * (1 - γ) * (3 - x1) := by
      have : 0 < γ * (1 - γ) := by nlinarith
      nlinarith
    positivity
  have hlog : Real.log Y < Ω.ℓ := (Real.log_lt_iff_lt_exp hY0).2 hY
  set v := (Ω.ℓ - Real.log Y) / 2 with hv
  have hv0 : 0 < v := by rw [hv]; linarith
  set Λ := Real.exp ((Ω.ℓ + Real.log Y) / 2) with hΛ
  have hΛlog : Real.log Λ = (Ω.ℓ + Real.log Y) / 2 := Real.log_exp _
  refine undetectable_of_reparam Ω hA 0 (Or.inl rfl) (setEdge Ω 2 v)
    (fun i => if i = 0 then Λ else 1) (setEdge_cond Ω (Or.inr hv0))
    (fun i => by split_ifs <;> [exact Real.exp_pos _; exact one_pos])
    (fun i b M h => ?_) (fun hne ℓ hℓ => ?_) fun pos π hpos htwo hle => ?_
  · by_cases hi : i = 0
    · subst hi
      rw [cyclePendants_zero] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ite_eq_left rfl, hΛlog]
      linarith
    · rw [ite_eq_right hi, Real.log_one, sub_zero]
      simpa using (lam_one Ω hA).1 i b M h
  · rw [ite_eq_right (by omega), Real.log_one, sub_zero]
    simpa using (lam_one Ω hA).2 hne ℓ hℓ
  · rw [hk] at hpos ⊢
    refine pcf_three_large γ Λ _ _ ?_ pos hpos ⟨htwo 0, (hle 1).trans_eq h1, (hle 2).trans_eq h2⟩ π
    rw [setEdge, ite_eq_left rfl, hΛ, ← Real.exp_add, hv]
    rw [show (Ω.ℓ + Real.log Y) / 2 + -((Ω.ℓ - Real.log Y) / 2) = Real.log Y by ring,
      Real.exp_log hY0]

end Snaq
