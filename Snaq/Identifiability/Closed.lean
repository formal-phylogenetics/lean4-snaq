module

public import Snaq.Components.Root

/-! # The quartet CFs of a cycle in closed form

`Snaq.pairCycleCF d γ w π pos` (the CF `CF(x₀ x₁ | x₂ x₃)` of four lineages at the positions `pos`
of a `d`-cycle, at most two per position) evaluated at the positions that the identifiability and
detection arguments use. Write `x_m = e^{-w m}` and `P(a, b) = e^{-(w_a + ⋯ + w_{b-1})}` for the
path between the positions `a ≤ b` of the unfolded cycle (the positions `0, 1, …, d`, the hybrid
component at both ends); the positions `1, …, d - 1` are the components other than the hybrid one,
and `ρ` stands for the separations.

* `Snaq.pairCycleCF_apart`, `Snaq.pairCycleCF_one_pair`, `Snaq.pairCycleCF_two_pairs`: with every
  pair apart, the CF is `Snaq.hybSum`, the average over the sides taken by the lineages of the
  hybrid component (`Snaq.hybSum_none`, `Snaq.hybSum_one`, `Snaq.hybSum_two`); a pair at `r`
  contributes `1 - ρ_r` (coalesced) plus `ρ_r` times the rest.
* `Snaq.pcf_tree`: four components without the hybrid one, `1 - (2/3) P(b, c)`.
* `Snaq.pcf_hyb_a`, `Snaq.pcf_hyb_b`, `Snaq.pcf_hyb_c`: the hybrid component and three others.
* `Snaq.pcf_pair_mid`, `Snaq.pcf_pair_low`, `Snaq.pcf_pair_high`, `Snaq.pcf_pair_hyb_low`,
  `Snaq.pcf_pair_hyb_high`: a pair at a position `r ≥ 1` and two single lineages,
  `1 - (2/3) ρ_r K` with `K` an explicit combination of `γ` and the `P`'s.
* `Snaq.pcf_hybPair`: the pair of the hybrid component with single lineages at `i < j`,
  `1 - (2/3) ρ₀ (γ² P(0, i) + (1-γ)² P(j, d) + γ(1-γ)(3 - P(i, j)))`.
* `Snaq.pcf_twoPairs`, `Snaq.pcf_hybPair_pair`: two pairs. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real

/-! ### The path -/

/-- The path between a position and itself has length `0`. -/
theorem pathLen_self (w : ℕ → ℝ) (a : ℕ) : pathLen w a a = 0 := by
  simp [pathLen]

/-- The path between consecutive positions is one edge. -/
theorem pathLen_succ (w : ℕ → ℝ) (a : ℕ) : pathLen w a (a + 1) = w a := by
  simp [pathLen]

/-- Paths add up. -/
theorem pathLen_trans (w : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    pathLen w a c = pathLen w a b + pathLen w b c := by
  unfold pathLen
  rw [Finset.sum_Ico_consecutive _ hab hbc]

/-- `P(a, c) = P(a, b) P(b, c)`. -/
theorem exp_pathLen_trans (w : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    exp (-pathLen w a c) = exp (-pathLen w a b) * exp (-pathLen w b c) := by
  rw [pathLen_trans w hab hbc, neg_add, exp_add]

/-- `P(a, a + 1) = x_a`. -/
theorem exp_pathLen_succ (w : ℕ → ℝ) (a : ℕ) : exp (-pathLen w a (a + 1)) = exp (-w a) := by
  rw [pathLen_succ]

/-- `P(a, a) = 1`. -/
theorem exp_pathLen_self (w : ℕ → ℝ) (a : ℕ) : exp (-pathLen w a a) = 1 := by
  rw [pathLen_self, neg_zero, exp_zero]

/-! ### Every pair apart -/

/-- The CF of four lineages that reach the cycle apart: the average, over the sides taken by the
lineages of the hybrid component (position `0`), of the CF on the path. -/
def hybSum (d : ℕ) (γ : ℝ) (w : ℕ → ℝ) (pos : Fin 4 → ℕ) : ℝ :=
  ∑ A ∈ (univ.filter fun l => pos l = 0).powerset,
    γ ^ #A * (1 - γ) ^ #((univ.filter fun l => pos l = 0) \ A) *
      pathCF w (posSplit d pos A 0) (posSplit d pos A 1) (posSplit d pos A 2) (posSplit d pos A 3)

/-- **Every pair apart**: if `π = 1` at every position that holds two lineages, `pairCycleCF` is
`Snaq.hybSum`. -/
theorem pairCycleCF_apart (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) (pos : Fin 4 → ℕ)
    (hρ : ∀ i, #(univ.filter fun l => pos l = i) = 2 → ρ i = 1) :
    pairCycleCF d γ w ρ pos = hybSum d γ w pos := by
  rw [pairCycleCF_def, hybSum, Finset.sum_eq_single ∅]
  · simp only [prod_empty, sdiff_empty, one_mul, Finset.not_nonempty_empty, ite_false]
    rw [Finset.prod_eq_one fun i hi => hρ i (mem_filter.1 hi).2, one_mul]
  · intro M hM hne
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hne
    rw [Finset.prod_eq_zero hi (by rw [hρ i (mem_filter.1 (mem_powerset.1 hM hi)).2, sub_self]),
      zero_mul, zero_mul]
  · intro h
    exact absurd (empty_mem_powerset _) h

/-- **One pair**: if the lineages `0, 1` are the only two at a position `r` and no other position
holds two, `pairCycleCF` is `1 - ρ r` (the pair coalesced first) plus `ρ r` times
`Snaq.hybSum`. -/
theorem pairCycleCF_one_pair (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) (pos : Fin 4 → ℕ) (r : ℕ)
    (hr : (univ.filter fun l => pos l = r) = {0, 1})
    (hone : ∀ i, i ≠ r → #(univ.filter fun l => pos l = i) ≠ 2) :
    pairCycleCF d γ w ρ pos = (1 - ρ r) + ρ r * hybSum d γ w pos := by
  rw [pairCycleCF_update d γ w ρ pos r (by rw [hr]; rfl), hr,
    pairCycleCF_apart d γ w _ pos fun i hi => by
      by_cases hir : i = r
      · rw [hir, Function.update_self]
      · exact absurd hi (hone i hir)]
  simp

/-- **Two pairs**: the lineages `0, 1` at the position `r`, `2, 3` at `s ≠ r`. -/
theorem pairCycleCF_two_pairs (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) (pos : Fin 4 → ℕ) {r s : ℕ}
    (hrs : r ≠ s) (hr : (univ.filter fun l => pos l = r) = {0, 1})
    (hs : (univ.filter fun l => pos l = s) = {2, 3})
    (hone : ∀ i, i ≠ r → i ≠ s → #(univ.filter fun l => pos l = i) ≠ 2) :
    pairCycleCF d γ w ρ pos = 1 - ρ r * ρ s + ρ r * ρ s * hybSum d γ w pos := by
  rw [pairCycleCF_update d γ w ρ pos r (by rw [hr]; rfl),
    pairCycleCF_update d γ w _ pos s (by rw [hs]; rfl), hr, hs,
    pairCycleCF_apart d γ w _ pos fun i hi => by
      by_cases his : i = s
      · rw [his, Function.update_self]
      · by_cases hir : i = r
        · rw [hir, Function.update_of_ne hrs, Function.update_self]
        · exact absurd hi (hone i hir his),
    Function.update_of_ne hrs.symm]
  simp
  ring

/-! ### The sides of the hybrid lineages -/

/-- No lineage of the hybrid component: the CF of the quartet tree on the path. -/
theorem hybSum_none (d : ℕ) (γ : ℝ) (w : ℕ → ℝ) (pos : Fin 4 → ℕ)
    (hH : (univ.filter fun l => pos l = 0) = ∅) :
    hybSum d γ w pos = pathCF w (pos 0) (pos 1) (pos 2) (pos 3) := by
  have hp : ∀ l, posSplit d pos ∅ l = pos l := fun l => by
    unfold posSplit
    rw [hH]
    simp
  rw [hybSum, hH]
  simp [hp]

/-- One lineage `l₀` of the hybrid component: it takes the hybrid edge of `γ` (position `0`) or
the other one (position `d`). -/
theorem hybSum_one (d : ℕ) (γ : ℝ) (w : ℕ → ℝ) (pos : Fin 4 → ℕ) (l₀ : Fin 4)
    (hH : (univ.filter fun l => pos l = 0) = {l₀}) :
    hybSum d γ w pos = γ * pathCF w (pos 0) (pos 1) (pos 2) (pos 3) +
      (1 - γ) * pathCF w (if l₀ = 0 then d else pos 0) (if l₀ = 1 then d else pos 1)
        (if l₀ = 2 then d else pos 2) (if l₀ = 3 then d else pos 3) := by
  have h1 : ∀ l, posSplit d pos {l₀} l = pos l := fun l => by
    unfold posSplit
    rw [hH]
    simp
  have h0 : ∀ l, posSplit d pos ∅ l = if l₀ = l then d else pos l := fun l => by
    unfold posSplit
    rw [hH]
    simp [eq_comm]
  have hps : ({l₀} : Finset (Fin 4)).powerset = {∅, {l₀}} := by
    ext A
    simp [Finset.subset_singleton_iff]
  rw [hybSum, hH, hps, sum_pair (by simp)]
  simp only [h1, h0, card_empty, pow_zero, sdiff_empty, card_singleton, pow_one, one_mul,
    Finset.sdiff_self]
  ring

/-- Two lineages `0, 1` of the hybrid component, apart at the hybrid node: each takes the hybrid
edge of `γ` or the other one, independently. -/
theorem hybSum_two (d : ℕ) (γ : ℝ) (w : ℕ → ℝ) (pos : Fin 4 → ℕ)
    (hH : (univ.filter fun l => pos l = 0) = {0, 1}) :
    hybSum d γ w pos = γ ^ 2 * pathCF w (pos 0) (pos 1) (pos 2) (pos 3) +
      γ * (1 - γ) * (pathCF w (pos 0) d (pos 2) (pos 3) + pathCF w d (pos 1) (pos 2) (pos 3)) +
      (1 - γ) ^ 2 * pathCF w d d (pos 2) (pos 3) := by
  have hps : ({0, 1} : Finset (Fin 4)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  have hsp : ∀ A : Finset (Fin 4), ∀ l, posSplit d pos A l =
      if l ∈ ({0, 1} : Finset (Fin 4)) \ A then d else pos l := fun A l => by
    unfold posSplit
    rw [hH]
  rw [hybSum, hH, hps]
  rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  have c1 : #(({0, 1} : Finset (Fin 4)) \ {0}) = 1 := by decide
  have c2 : #(({0, 1} : Finset (Fin 4)) \ {1}) = 1 := by decide
  have c3 : #(({0, 1} : Finset (Fin 4)) \ {0, 1}) = 0 := by decide
  have c4 : #({0, 1} : Finset (Fin 4)) = 2 := by decide
  simp only [hsp, c1, c2, c3, c4, card_empty, card_singleton, sdiff_empty]
  simp
  ring

/-! ### Closed forms -/

-- The positions are evaluated by one `simp` set; each closed form uses part of it.
set_option linter.unusedSimpArgs false

/-- A position that holds at most one of the lineages. -/
theorem card_filter_ne_two {pos : Fin 4 → ℕ} {k : ℕ}
    (h : ∀ l l', pos l = k → pos l' = k → l = l') : #(univ.filter fun l => pos l = k) ≠ 2 := by
  have : #(univ.filter fun l => pos l = k) ≤ 1 :=
    card_le_one.2 fun l hl l' hl' => h l l' (mem_filter.1 hl).2 (mem_filter.1 hl').2
  omega

/-- **Four components without the hybrid one**: the CF of the quartet tree on the path,
`1 - (2/3) P(b, c)` for positions `1 ≤ a < b < c < e`. -/
theorem pcf_tree (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) {a b c e : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hce : c < e) :
    pairCycleCF d γ w ρ ![a, b, c, e] = 1 - 2 / 3 * exp (-pathLen w b c) := by
  have hH : (univ.filter fun l => (![a, b, c, e] : Fin 4 → ℕ) l = 0) = ∅ := by
    ext l; fin_cases l <;> simp <;> omega
  rw [pairCycleCF_apart d γ w ρ _ fun i hi => absurd hi (card_filter_ne_two fun l l' h h' => by
      fin_cases l <;> fin_cases l' <;> simp at h h' ⊢ <;> omega),
    hybSum_none d γ w _ hH]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [pathCF]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
    ite_eq_left, ite_eq_right, pathLen_self, neg_zero, exp_zero]

/-- **The hybrid component and three others, `CF(h a | b c)`**, `1 ≤ a < b < c < d`:
`γ (1 - (2/3) P(a, b)) + (1-γ) (1/3) P(b, c)`. -/
theorem pcf_hyb_a (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) {a b c : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c < d) :
    pairCycleCF d γ w ρ ![0, a, b, c] = γ * (1 - 2 / 3 * exp (-pathLen w a b)) +
      (1 - γ) * (1 / 3 * exp (-pathLen w b c)) := by
  have hH : (univ.filter fun l => (![0, a, b, c] : Fin 4 → ℕ) l = 0) = {0} := by
    ext l; fin_cases l <;> simp <;> omega
  rw [pairCycleCF_apart d γ w ρ _ fun i hi => absurd hi (card_filter_ne_two fun l l' h h' => by
      fin_cases l <;> fin_cases l' <;> simp at h h' ⊢ <;> omega),
    hybSum_one d γ w _ 0 hH]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ite_true, show ¬ ((0 : Fin 4) = 1) by decide,
    show ¬ ((0 : Fin 4) = 2) by decide, show ¬ ((0 : Fin 4) = 3) by decide, ite_false]
  simp only [pathCF]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
    ite_eq_left, ite_eq_right, pathLen_self, neg_zero, exp_zero]

/-- **`CF(h b | a c)`**, `1 ≤ a < b < c < d`: `γ (1/3) P(a, b) + (1-γ) (1/3) P(b, c)`. -/
theorem pcf_hyb_b (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) {a b c : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c < d) :
    pairCycleCF d γ w ρ ![0, b, a, c] = γ * (1 / 3 * exp (-pathLen w a b)) +
      (1 - γ) * (1 / 3 * exp (-pathLen w b c)) := by
  have hH : (univ.filter fun l => (![0, b, a, c] : Fin 4 → ℕ) l = 0) = {0} := by
    ext l; fin_cases l <;> simp <;> omega
  rw [pairCycleCF_apart d γ w ρ _ fun i hi => absurd hi (card_filter_ne_two fun l l' h h' => by
      fin_cases l <;> fin_cases l' <;> simp at h h' ⊢ <;> omega),
    hybSum_one d γ w _ 0 hH]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ite_true, show ¬ ((0 : Fin 4) = 1) by decide,
    show ¬ ((0 : Fin 4) = 2) by decide, show ¬ ((0 : Fin 4) = 3) by decide, ite_false]
  simp only [pathCF]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
    ite_eq_left, ite_eq_right, pathLen_self, neg_zero, exp_zero]

/-- **`CF(h c | a b)`**, `1 ≤ a < b < c < d`: `γ (1/3) P(a, b) + (1-γ) (1 - (2/3) P(b, c))`. -/
theorem pcf_hyb_c (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) {a b c : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c < d) :
    pairCycleCF d γ w ρ ![0, c, a, b] = γ * (1 / 3 * exp (-pathLen w a b)) +
      (1 - γ) * (1 - 2 / 3 * exp (-pathLen w b c)) := by
  have hH : (univ.filter fun l => (![0, c, a, b] : Fin 4 → ℕ) l = 0) = {0} := by
    ext l; fin_cases l <;> simp <;> omega
  rw [pairCycleCF_apart d γ w ρ _ fun i hi => absurd hi (card_filter_ne_two fun l l' h h' => by
      fin_cases l <;> fin_cases l' <;> simp at h h' ⊢ <;> omega),
    hybSum_one d γ w _ 0 hH]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ite_true, show ¬ ((0 : Fin 4) = 1) by decide,
    show ¬ ((0 : Fin 4) = 2) by decide, show ¬ ((0 : Fin 4) = 3) by decide, ite_false]
  simp only [pathCF]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
    ite_eq_left, ite_eq_right, pathLen_self, neg_zero, exp_zero]

/-- **A pair between two single lineages**, `1 ≤ j < r < k`: `1 - (2/3) ρ_r`. -/
theorem pcf_pair_mid (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) {r j k : ℕ} (hj : 1 ≤ j) (hjr : j < r)
    (hrk : r < k) :
    pairCycleCF d γ w ρ ![r, r, j, k] = 1 - 2 / 3 * ρ r := by
  have hH : (univ.filter fun l => (![r, r, j, k] : Fin 4 → ℕ) l = 0) = ∅ := by
    ext l; fin_cases l <;> simp <;> omega
  have hr : (univ.filter fun l => (![r, r, j, k] : Fin 4 → ℕ) l = r) = {0, 1} := by
    ext l; fin_cases l <;> simp <;> omega
  rw [pairCycleCF_one_pair d γ w ρ _ r hr fun i hi => card_filter_ne_two fun l l' h h' => by
      fin_cases l <;> fin_cases l' <;> simp at h h' ⊢ <;> omega,
    hybSum_none d γ w _ hH]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [pathCF]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
    ite_eq_left, ite_eq_right, pathLen_self, neg_zero, exp_zero]
  ring

/-- **A pair below two single lineages**, `1 ≤ r < j < k`: `1 - (2/3) ρ_r P(r, j)`. -/
theorem pcf_pair_low (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) {r j k : ℕ} (hr1 : 1 ≤ r) (hrj : r < j)
    (hjk : j < k) :
    pairCycleCF d γ w ρ ![r, r, j, k] = 1 - 2 / 3 * ρ r * exp (-pathLen w r j) := by
  have hH : (univ.filter fun l => (![r, r, j, k] : Fin 4 → ℕ) l = 0) = ∅ := by
    ext l; fin_cases l <;> simp <;> omega
  have hr : (univ.filter fun l => (![r, r, j, k] : Fin 4 → ℕ) l = r) = {0, 1} := by
    ext l; fin_cases l <;> simp <;> omega
  rw [pairCycleCF_one_pair d γ w ρ _ r hr fun i hi => card_filter_ne_two fun l l' h h' => by
      fin_cases l <;> fin_cases l' <;> simp at h h' ⊢ <;> omega,
    hybSum_none d γ w _ hH]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [pathCF]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
    ite_eq_left, ite_eq_right, pathLen_self, neg_zero, exp_zero]
  ring

/-- **A pair above two single lineages**, `1 ≤ j < k < r`: `1 - (2/3) ρ_r P(k, r)`. -/
theorem pcf_pair_high (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) {r j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    (hkr : k < r) :
    pairCycleCF d γ w ρ ![r, r, j, k] = 1 - 2 / 3 * ρ r * exp (-pathLen w k r) := by
  have hH : (univ.filter fun l => (![r, r, j, k] : Fin 4 → ℕ) l = 0) = ∅ := by
    ext l; fin_cases l <;> simp <;> omega
  have hr : (univ.filter fun l => (![r, r, j, k] : Fin 4 → ℕ) l = r) = {0, 1} := by
    ext l; fin_cases l <;> simp <;> omega
  rw [pairCycleCF_one_pair d γ w ρ _ r hr fun i hi => card_filter_ne_two fun l l' h h' => by
      fin_cases l <;> fin_cases l' <;> simp at h h' ⊢ <;> omega,
    hybSum_none d γ w _ hH]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [pathCF]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
    ite_eq_left, ite_eq_right, pathLen_self, neg_zero, exp_zero]
  ring

/-- **A pair, the hybrid component and a component beyond the pair**, `1 ≤ r < k < d`:
`1 - (2/3) ρ_r (γ + (1-γ) P(r, k))`. -/
theorem pcf_pair_hyb_low (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) {r k : ℕ} (hr1 : 1 ≤ r) (hrk : r < k)
    (hk : k < d) :
    pairCycleCF d γ w ρ ![r, r, 0, k] =
      1 - 2 / 3 * ρ r * (γ + (1 - γ) * exp (-pathLen w r k)) := by
  have hH : (univ.filter fun l => (![r, r, 0, k] : Fin 4 → ℕ) l = 0) = {2} := by
    ext l; fin_cases l <;> simp <;> omega
  have hr : (univ.filter fun l => (![r, r, 0, k] : Fin 4 → ℕ) l = r) = {0, 1} := by
    ext l; fin_cases l <;> simp <;> omega
  rw [pairCycleCF_one_pair d γ w ρ _ r hr fun i hi => card_filter_ne_two fun l l' h h' => by
      fin_cases l <;> fin_cases l' <;> simp at h h' ⊢ <;> omega,
    hybSum_one d γ w _ 2 hH]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ite_true, show ¬ ((2 : Fin 4) = 0) by decide,
    show ¬ ((2 : Fin 4) = 1) by decide, show ¬ ((2 : Fin 4) = 3) by decide, ite_false]
  simp only [pathCF]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
    ite_eq_left, ite_eq_right, pathLen_self, neg_zero, exp_zero]
  ring

/-- **A pair, the hybrid component and a component before the pair**, `1 ≤ k < r < d`:
`1 - (2/3) ρ_r ((1-γ) + γ P(k, r))`. -/
theorem pcf_pair_hyb_high (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k < r)
    (hr : r < d) :
    pairCycleCF d γ w ρ ![r, r, 0, k] =
      1 - 2 / 3 * ρ r * ((1 - γ) + γ * exp (-pathLen w k r)) := by
  have hH : (univ.filter fun l => (![r, r, 0, k] : Fin 4 → ℕ) l = 0) = {2} := by
    ext l; fin_cases l <;> simp <;> omega
  have hr' : (univ.filter fun l => (![r, r, 0, k] : Fin 4 → ℕ) l = r) = {0, 1} := by
    ext l; fin_cases l <;> simp <;> omega
  rw [pairCycleCF_one_pair d γ w ρ _ r hr' fun i hi => card_filter_ne_two fun l l' h h' => by
      fin_cases l <;> fin_cases l' <;> simp at h h' ⊢ <;> omega,
    hybSum_one d γ w _ 2 hH]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ite_true, show ¬ ((2 : Fin 4) = 0) by decide,
    show ¬ ((2 : Fin 4) = 1) by decide, show ¬ ((2 : Fin 4) = 3) by decide, ite_false]
  simp only [pathCF]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
    ite_eq_left, ite_eq_right, pathLen_self, neg_zero, exp_zero]
  ring

/-- **The pair of the hybrid component and two single lineages**, `1 ≤ i < j < d`:
`1 - (2/3) ρ₀ (γ² P(0, i) + (1-γ)² P(j, d) + γ(1-γ)(3 - P(i, j)))`. -/
theorem pcf_hybPair (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j < d) :
    pairCycleCF d γ w ρ ![0, 0, i, j] = 1 - 2 / 3 * ρ 0 * (γ ^ 2 * exp (-pathLen w 0 i) +
      (1 - γ) ^ 2 * exp (-pathLen w j d) + γ * (1 - γ) * (3 - exp (-pathLen w i j))) := by
  have hH : (univ.filter fun l => (![0, 0, i, j] : Fin 4 → ℕ) l = 0) = {0, 1} := by
    ext l; fin_cases l <;> simp <;> omega
  rw [pairCycleCF_one_pair d γ w ρ _ 0 hH fun k hk => card_filter_ne_two fun l l' h h' => by
      fin_cases l <;> fin_cases l' <;> simp at h h' ⊢ <;> omega,
    hybSum_two d γ w _ hH]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [pathCF]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
    ite_eq_left, ite_eq_right, pathLen_self, neg_zero, exp_zero]
  ring

/-- **Two pairs, outside the hybrid component**, `1 ≤ r < s`: `1 - (2/3) ρ_r ρ_s P(r, s)`. -/
theorem pcf_twoPairs (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s) :
    pairCycleCF d γ w ρ ![r, r, s, s] = 1 - 2 / 3 * ρ r * ρ s * exp (-pathLen w r s) := by
  have hH : (univ.filter fun l => (![r, r, s, s] : Fin 4 → ℕ) l = 0) = ∅ := by
    ext l; fin_cases l <;> simp <;> omega
  have hr' : (univ.filter fun l => (![r, r, s, s] : Fin 4 → ℕ) l = r) = {0, 1} := by
    ext l; fin_cases l <;> simp <;> omega
  have hs' : (univ.filter fun l => (![r, r, s, s] : Fin 4 → ℕ) l = s) = {2, 3} := by
    ext l; fin_cases l <;> simp <;> omega
  rw [pairCycleCF_two_pairs d γ w ρ _ hrs.ne hr' hs' fun i hi hi' =>
      card_filter_ne_two fun l l' h h' => by
        fin_cases l <;> fin_cases l' <;> simp at h h' ⊢ <;> omega,
    hybSum_none d γ w _ hH]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [pathCF]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
    ite_eq_left, ite_eq_right, pathLen_self, neg_zero, exp_zero]
  ring

/-- **The pair of the hybrid component and another pair**, `1 ≤ s < d`:
`1 - (2/3) ρ₀ ρ_s (γ² P(0, s) + (1-γ)² P(s, d) + 2γ(1-γ))`. -/
theorem pcf_hybPair_pair (d : ℕ) (γ : ℝ) (w ρ : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) (hsd : s < d) :
    pairCycleCF d γ w ρ ![0, 0, s, s] = 1 - 2 / 3 * ρ 0 * ρ s * (γ ^ 2 * exp (-pathLen w 0 s) +
      (1 - γ) ^ 2 * exp (-pathLen w s d) + 2 * γ * (1 - γ)) := by
  have hH : (univ.filter fun l => (![0, 0, s, s] : Fin 4 → ℕ) l = 0) = {0, 1} := by
    ext l; fin_cases l <;> simp <;> omega
  have hs' : (univ.filter fun l => (![0, 0, s, s] : Fin 4 → ℕ) l = s) = {2, 3} := by
    ext l; fin_cases l <;> simp <;> omega
  rw [pairCycleCF_two_pairs d γ w ρ _ (by omega) hH hs' fun i hi hi' =>
      card_filter_ne_two fun l l' h h' => by
        fin_cases l <;> fin_cases l' <;> simp at h h' ⊢ <;> omega,
    hybSum_two d γ w _ hH]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [pathCF]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
    ite_eq_left, ite_eq_right, pathLen_self, neg_zero, exp_zero]
  ring

end Snaq
