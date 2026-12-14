module

public import Snaq.Components.Pendants

/-! # Evaluating the closed form at given positions

`Snaq.pairCycleCF` in terms of `x m = e^{-w m}` (`Snaq.pairCycleCFx`, `Snaq.pairCycleCF_eq_x`),
which depends on the edges of the cycle only (`Snaq.pairCycleCFx_congr`), and the tools to
evaluate it at concrete positions: `Snaq.forall_pos` reduces a statement about all placements of
four lineages on a `d`-cycle to the placements `![p₀, p₁, p₂, p₃]`, which `simp` evaluates with
`Snaq.univ_fin4`, `Snaq.sum_powerset_singleton'`, `Snaq.sum_powerset_pair'` and the lemmas on finite
sets. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

/-- `Phylogenetics.pathCF` in terms of `x m = e^{-w m}`. -/
def pathCFx (x : ℕ → ℝ) (a b c e : ℕ) : ℝ :=
  if max a b < min c e ∨ max c e < min a b then
    1 - 2 / 3 * ∏ m ∈ Ico (min (max (min a b) (min c e)) (min (max a b) (max c e)))
      (max (max (min a b) (min c e)) (min (max a b) (max c e))), x m
  else 1 / 3 * ∏ m ∈ Ico (min (max (min a b) (min c e)) (min (max a b) (max c e)))
      (max (max (min a b) (min c e)) (min (max a b) (max c e))), x m

/-- `Snaq.pairCycleCF` in terms of `x m = e^{-w m}`. -/
def pairCycleCFx (d : ℕ) (γ : ℝ) (x π : ℕ → ℝ) (pos : Fin 4 → ℕ) : ℝ :=
  ∑ M ∈ ((univ.image pos).filter fun i => #(univ.filter fun l => pos l = i) = 2).powerset,
    (∏ i ∈ M, (1 - π i)) *
      (∏ i ∈ ((univ.image pos).filter fun i => #(univ.filter fun l => pos l = i) = 2) \ M, π i) *
      if M.Nonempty then
        (if ∃ i ∈ M, (univ.filter fun l => pos l = i) = {0, 1} ∨
          (univ.filter fun l => pos l = i) = {2, 3} then 1 else 0)
      else
        ∑ A ∈ (univ.filter fun l => pos l = 0).powerset,
          γ ^ #A * (1 - γ) ^ #((univ.filter fun l => pos l = 0) \ A) *
            pathCFx x (if 0 ∈ (univ.filter fun l => pos l = 0) \ A then d else pos 0)
              (if 1 ∈ (univ.filter fun l => pos l = 0) \ A then d else pos 1)
              (if 2 ∈ (univ.filter fun l => pos l = 0) \ A then d else pos 2)
              (if 3 ∈ (univ.filter fun l => pos l = 0) \ A then d else pos 3)

theorem pathCF_eq_x (w : ℕ → ℝ) (a b c e : ℕ) :
    pathCF w a b c e = pathCFx (fun m => Real.exp (-w m)) a b c e := by
  have h : ∀ lo hi, Real.exp (-pathLen w lo hi) = ∏ m ∈ Ico lo hi, Real.exp (-w m) := by
    intro lo hi
    rw [pathLen, ← Real.exp_sum, Finset.sum_neg_distrib]
  unfold pathCF pathCFx
  simp only [h]

theorem pairCycleCF_eq_x (d : ℕ) (γ : ℝ) (w π : ℕ → ℝ) (pos : Fin 4 → ℕ) :
    pairCycleCF d γ w π pos = pairCycleCFx d γ (fun m => Real.exp (-w m)) π pos := by
  rw [pairCycleCF_def, pairCycleCFx]
  simp only [posSplit, pathCF_eq_x]

theorem pathCFx_congr {x x' : ℕ → ℝ} {n : ℕ} (h : ∀ m < n, x m = x' m) {a b c e : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (_he : e ≤ n) :
    pathCFx x a b c e = pathCFx x' a b c e := by
  have hp : ∀ lo hi, hi ≤ n → ∏ m ∈ Ico lo hi, x m = ∏ m ∈ Ico lo hi, x' m :=
    fun lo hi hhi => Finset.prod_congr rfl fun m hm => h m (lt_of_lt_of_le (mem_Ico.1 hm).2 hhi)
  have hhi : max (max (min a b) (min c e)) (min (max a b) (max c e)) ≤ n :=
    max_le (max_le (min_le_of_left_le ha) (min_le_of_left_le hc)) (min_le_of_left_le (max_le ha hb))
  unfold pathCFx
  rw [hp _ _ hhi]

/-- The closed form reads the edges of the cycle only. -/
theorem pairCycleCFx_congr {d : ℕ} (γ : ℝ) {x x' : ℕ → ℝ} (π : ℕ → ℝ) (h : ∀ m < d, x m = x' m)
    {pos : Fin 4 → ℕ} (hpos : ∀ l, pos l < d) :
    pairCycleCFx d γ x π pos = pairCycleCFx d γ x' π pos := by
  have hle : ∀ (P : Prop) [Decidable P] (l : Fin 4), (if P then d else pos l) ≤ d := by
    intro P _ l
    split_ifs
    · exact le_rfl
    · exact (hpos l).le
  have key : ∀ H A : Finset (Fin 4),
      pathCFx x (if 0 ∈ H \ A then d else pos 0) (if 1 ∈ H \ A then d else pos 1)
        (if 2 ∈ H \ A then d else pos 2) (if 3 ∈ H \ A then d else pos 3) =
      pathCFx x' (if 0 ∈ H \ A then d else pos 0) (if 1 ∈ H \ A then d else pos 1)
        (if 2 ∈ H \ A then d else pos 2) (if 3 ∈ H \ A then d else pos 3) :=
    fun H A => pathCFx_congr h (hle _ 0) (hle _ 1) (hle _ 2) (hle _ 3)
  unfold pairCycleCFx
  simp only [key]

/-! ### Evaluation at concrete positions -/

theorem univ_fin4 : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide

theorem sum_powerset_singleton' {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (a : α) :
    ∑ t ∈ ({a} : Finset α).powerset, f t = f ∅ + f {a} := by
  rw [show ({a} : Finset α) = insert a ∅ by simp, Finset.sum_powerset_insert (by simp)]
  simp

theorem sum_powerset_pair' {α : Type*} [DecidableEq α] (f : Finset α → ℝ) {a b : α}
    (h : a ≠ b) :
    ∑ t ∈ ({a, b} : Finset α).powerset, f t = f ∅ + f {b} + (f {a} + f {a, b}) := by
  rw [Finset.sum_powerset_insert (by simpa using h), sum_powerset_singleton',
    sum_powerset_singleton']
  simp

/-- **All placements of four lineages on a `d`-cycle** satisfying a condition `C`: the placements
`![p₀, p₁, p₂, p₃]`. -/
theorem forall_pos {d : ℕ} (C Q : (Fin 4 → ℕ) → Prop)
    (h : ∀ p₀ < d, ∀ p₁ < d, ∀ p₂ < d, ∀ p₃ < d, C ![p₀, p₁, p₂, p₃] → Q ![p₀, p₁, p₂, p₃]) :
    ∀ pos : Fin 4 → ℕ, (∀ l, pos l < d) → C pos → Q pos := by
  intro pos hpos hC
  have e : pos = ![pos 0, pos 1, pos 2, pos 3] := by
    funext l
    fin_cases l <;> rfl
  rw [e] at hC ⊢
  exact h _ (hpos 0) _ (hpos 1) _ (hpos 2) _ (hpos 3) hC

/-- The number of lineages at the position `i`, in the form that `decide` evaluates. -/
theorem card_filter_le_of {pos : Fin 4 → ℕ} {i k n : ℕ}
    (h : #(univ.filter fun l => pos l = i) ≤ n) (hn : n = k) :
    #(univ.filter fun l => pos l = i) ≤ k := hn ▸ h

/-- Evaluates `Snaq.pairCycleCFx` at concrete positions, in conversion mode. -/
macro "pcf_eval" : conv => `(conv|
  simp (config := {decide := true}) [pairCycleCFx, univ_fin4, Finset.filter_insert,
    Finset.filter_singleton, pathCFx, sum_powerset_singleton', sum_powerset_pair',
    Finset.prod_Ico_succ_top, Finset.prod_range_succ, Finset.sdiff_singleton_eq_erase,
    Finset.erase_insert_eq_erase, Finset.erase_insert_of_ne, Finset.erase_singleton])

end Snaq
