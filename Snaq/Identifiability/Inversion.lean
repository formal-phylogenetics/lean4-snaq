module

public import Snaq.Identifiability.Separation

/-! # Reading the parameters of a cycle from its quartet CFs

The steps of the detection and identifiability arguments of `Snaq.Identifiability.Detection` and
`Snaq.Identifiability.Parameters`, from the closed forms of `Snaq.Identifiability.Closed`. Write
`x_m = e^{-w_m}` for the edges of the cycle, `x = γ(1 - x₁)` and `y = (1-γ)(1 - x₂)`.

* `Snaq.detectable_of_singles`: for `d ≥ 4`, the hybrid component and the components at positions
  `1, 2, 3`, one taxon each, give `CF(h a | b c) - CF(h b | a c) = x` and
  `CF(h c | a b) - CF(h b | a c) = y` (`Snaq.pcf_hyb_diffs`); with the parameters of `N'` one of
  them vanishes.
* Which parameters a CF reads: `Snaq.pathCF_congr_of` and `Snaq.pairCycleCF_congr_w` (the edges
  between the two middle positions of the quartet tree), `Snaq.exists_sep` (one function of
  separations for a quartet), `Snaq.badDiamond1_hybSum` (a bad diamond I reads `x` and `y`).
* `Snaq.identify_rest`: once `γ` and the tree edges are known, the separations of all pairs, and
  the hybrid edges from a pair of the hybrid component (`Snaq.hybPair_unique`, a 3×3 linear
  system).
* Diamonds: `Snaq.bd2_identity`, `Snaq.bd2_unique` (bad diamond II with separation `1`) and
  `Snaq.gd_identity`, `Snaq.gd_gamma` (good diamond with pairs at `0` and `2`): equations linear
  in `γ` whose coefficient is `x y` times the quantity of `Snaq.diamondD`. -/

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

/-! ### Which parameters a CF reads -/

/-- `pathCF` is `1/3` plus a multiple of `1 - P`, `P` the exponential of minus the internal path:
`2/3` for the split of the quartet tree, `-1/3` for the other two. -/
theorem pathCF_eq_third (w : ℕ → ℝ) (a b c e : ℕ) :
    pathCF w a b c e = 1 / 3 + (if max a b < min c e ∨ max c e < min a b then 2 / 3 else -1 / 3) *
      (1 - exp (-pathLen w (min (max (min a b) (min c e)) (min (max a b) (max c e)))
        (max (max (min a b) (min c e)) (min (max a b) (max c e))))) := by
  unfold pathCF
  split_ifs <;> ring

/-- The first middle position of four is `0` only if two of the positions are `0`. -/
theorem middle_lo_eq_zero {a b c e : ℕ}
    (h : min (max (min a b) (min c e)) (min (max a b) (max c e)) = 0) :
    (a = 0 ∨ b = 0) ∧ (c = 0 ∨ e = 0) ∨ (a = 0 ∧ b = 0) ∨ (c = 0 ∧ e = 0) := by
  omega

/-- The second middle position of four positions at most `d` is `d` only if two of them are
`d`. -/
theorem middle_hi_eq {a b c e d : ℕ} (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) (he : e ≤ d)
    (h : d ≤ max (max (min a b) (min c e)) (min (max a b) (max c e))) :
    (a = d ∨ b = d) ∧ (c = d ∨ e = d) ∨ (a = d ∧ b = d) ∨ (c = d ∧ e = d) := by
  omega

/-- The second middle position is at most the largest. -/
theorem middle_hi_le {a b c e d : ℕ} (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) (he : e ≤ d) :
    max (max (min a b) (min c e)) (min (max a b) (max c e)) ≤ d := by
  omega

/-- Two of the four positions satisfying `p`, from one of the patterns of `Snaq.middle_lo_eq_zero`
and `Snaq.middle_hi_eq`. -/
theorem exists_two_of_pattern (q : Fin 4 → ℕ) (p : ℕ → Prop)
    (h : (p (q 0) ∨ p (q 1)) ∧ (p (q 2) ∨ p (q 3)) ∨ (p (q 0) ∧ p (q 1)) ∨
      (p (q 2) ∧ p (q 3))) :
    ∃ l l', l ≠ l' ∧ p (q l) ∧ p (q l') := by
  rcases h with ⟨h01 | h01, h23 | h23⟩ | ⟨h0, h1⟩ | ⟨h2, h3⟩
  · exact ⟨0, 2, by decide, h01, h23⟩
  · exact ⟨0, 3, by decide, h01, h23⟩
  · exact ⟨1, 2, by decide, h01, h23⟩
  · exact ⟨1, 3, by decide, h01, h23⟩
  · exact ⟨0, 1, by decide, h0, h1⟩
  · exact ⟨2, 3, by decide, h2, h3⟩

/-- **`pathCF` reads the edges between its two middle positions** only: on positions in `[0, d]`,
the edges `w_m` with `1 ≤ m ≤ d - 2`, `w₀` only if two positions are `0` and `w_{d-1}` only if two
are `d`. -/
theorem pathCF_congr_of {w w' : ℕ → ℝ} {d : ℕ} (q : Fin 4 → ℕ) (hq : ∀ l, q l ≤ d)
    (hw : ∀ m, 1 ≤ m → m ≤ d - 2 → w' m = w m)
    (h0 : (∃ l l', l ≠ l' ∧ q l = 0 ∧ q l' = 0) → w' 0 = w 0)
    (hd : (∃ l l', l ≠ l' ∧ q l = d ∧ q l' = d) → w' (d - 1) = w (d - 1)) :
    pathCF w' (q 0) (q 1) (q 2) (q 3) = pathCF w (q 0) (q 1) (q 2) (q 3) := by
  rw [pathCF_eq_third, pathCF_eq_third]
  set lo := min (max (min (q 0) (q 1)) (min (q 2) (q 3))) (min (max (q 0) (q 1)) (max (q 2) (q 3)))
    with hlo
  set hi := max (max (min (q 0) (q 1)) (min (q 2) (q 3))) (min (max (q 0) (q 1)) (max (q 2) (q 3)))
    with hhi
  suffices hP : pathLen w' lo hi = pathLen w lo hi by rw [hP]
  have hhid : hi ≤ d := middle_hi_le (hq 0) (hq 1) (hq 2) (hq 3)
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  by_cases hm0 : m = 0
  · subst hm0
    exact h0 (exists_two_of_pattern q (· = 0) (middle_lo_eq_zero (by omega)))
  by_cases hmd : m = d - 1
  · subst hmd
    exact hd (exists_two_of_pattern q (· = d)
      (middle_hi_eq (hq 0) (hq 1) (hq 2) (hq 3) (by omega)))
  exact hw m (by omega) (by omega)

/-- `pairCycleCF` depends on `γ` and `w` through `Snaq.hybSum` only. -/
theorem pairCycleCF_eq_of_hybSum {d : ℕ} {γ γ' : ℝ} {w w' ρ : ℕ → ℝ} {pos : Fin 4 → ℕ}
    (h : hybSum d γ w pos = hybSum d γ' w' pos) :
    pairCycleCF d γ w ρ pos = pairCycleCF d γ' w' ρ pos := by
  have e : ∀ γ w, pairCycleCF d γ w ρ pos =
      ∑ M ∈ ((univ.image pos).filter fun i => #(univ.filter fun l => pos l = i) = 2).powerset,
        (∏ i ∈ M, (1 - ρ i)) *
          (∏ i ∈ ((univ.image pos).filter fun i => #(univ.filter fun l => pos l = i) = 2) \ M,
            ρ i) *
          if M.Nonempty then
            (if ∃ i ∈ M, (univ.filter fun l => pos l = i) = {0, 1} ∨
              (univ.filter fun l => pos l = i) = {2, 3} then 1 else 0)
          else hybSum d γ w pos := fun _ _ => rfl
  rw [e, e, h]

/-- **`pairCycleCF` reads the edges of the cycle between the components** (`1 ≤ m ≤ d - 2`), and
the hybrid edges only if two lineages are in the hybrid component. -/
theorem pairCycleCF_congr_w {d : ℕ} (γ : ℝ) {w w' : ℕ → ℝ} (ρ : ℕ → ℝ) (pos : Fin 4 → ℕ)
    (hpos : ∀ l, pos l < d) (hw : ∀ m, 1 ≤ m → m ≤ d - 2 → w' m = w m)
    (hhyb : (∃ l l', l ≠ l' ∧ pos l = 0 ∧ pos l' = 0) → w' 0 = w 0 ∧ w' (d - 1) = w (d - 1)) :
    pairCycleCF d γ w' ρ pos = pairCycleCF d γ w ρ pos := by
  refine pairCycleCF_eq_of_hybSum (Finset.sum_congr rfl fun A hA => ?_)
  have hAH := mem_powerset.1 hA
  -- the positions after the hybrid lineages choose their sides
  have hq : ∀ l, posSplit d pos A l ≤ d := fun l => by
    have := hpos l
    unfold posSplit
    split_ifs <;> omega
  have hq0 : ∀ l, posSplit d pos A l = 0 → pos l = 0 := fun l h => by
    have := hpos l
    unfold posSplit at h
    split_ifs at h <;> omega
  have hqd : ∀ l, posSplit d pos A l = d → pos l = 0 := fun l h => by
    have := hpos l
    unfold posSplit at h
    split_ifs at h with h'
    · exact (mem_filter.1 (mem_sdiff.1 h').1).2
    · omega
  congr 1
  exact pathCF_congr_of (posSplit d pos A) hq hw
    (fun ⟨l, l', hll, h1, h2⟩ => (hhyb ⟨l, l', hll, hq0 l h1, hq0 l' h2⟩).1)
    (fun ⟨l, l', hll, h1, h2⟩ => (hhyb ⟨l, l', hll, hqd l h1, hqd l' h2⟩).2)

/-- **Separations for a quartet**: a function `ρ` with the separation of each pair of the quartet
at its position, as `Snaq.quartetCF_eq_pairCycleCF` takes it. -/
theorem exists_sep {N : PNet X} (Ω : N.Cycle) (x : Fin 4 → X) (pos : Fin 4 → ℕ)
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) :
    ∃ ρ : ℕ → ℝ, ∀ l l', l < l' → pos l = pos l' →
      ρ (pos l) = cyclePairSep Ω (pos l) (x l) (x l') := by
  classical
  refine ⟨fun i => if h : ∃ l l', l < l' ∧ pos l = i ∧ pos l' = i then
    cyclePairSep Ω i (x h.choose) (x h.choose_spec.choose) else 0, fun l l' hll hp => ?_⟩
  -- the two lineages at the position of `l, l'` are `l, l'`
  have h3 : ∀ a b e : Fin 4, a ≠ b → a ≠ e → b ≠ e → pos a = pos l → pos b = pos l →
      pos e ≠ pos l := fun a b e hab hae hbe ha hb he => by
    have hsub : ({a, b, e} : Finset (Fin 4)) ⊆ univ.filter fun l₀ => pos l₀ = pos l := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [*]
    have := (card_le_card hsub).trans (htwo (pos l))
    rw [card_insert_of_notMem (by simp [hab, hae]), card_pair hbe] at this
    omega
  have huniq : ∀ c c' : Fin 4, c < c' → pos c = pos l → pos c' = pos l → c = l ∧ c' = l' := by
    intro c c' hc hc₁ hc₂
    have hll' := hll.ne
    have hcc' := hc.ne
    by_cases h : c = l
    · subst h
      by_contra hne
      exact h3 c l' c' hll' hcc' (fun h' => hne ⟨rfl, h'.symm⟩) rfl hp.symm hc₂
    · by_cases h' : c = l'
      · subst h'
        exact absurd hc₂ (h3 l c c' hll' (hll.trans hc).ne hcc' rfl hp.symm)
      · exact absurd hc₁ (h3 l l' c hll' (Ne.symm h) (Ne.symm h') rfl hp.symm)
  have hex : ∃ l₁ l₂, l₁ < l₂ ∧ pos l₁ = pos l ∧ pos l₂ = pos l := ⟨l, l', hll, rfl, hp.symm⟩
  simp only [hex, dite_true]
  obtain ⟨hc, hc₁, hc₂⟩ := hex.choose_spec.choose_spec
  have key := huniq _ _ hc hc₁ hc₂
  rw [key.2, key.1]

/-! ### Bad diamond I -/

/-- The side of `γ` in a bad diamond I: its internal path is the edge `w₁` or empty, so the CF
reads `γ (1 - x₁)` only. -/
theorem branch_x {γ γ₂ : ℝ} {w w₂ : ℕ → ℝ} {a b c e : ℕ}
    (hx : γ₂ * (1 - exp (-w₂ 1)) = γ * (1 - exp (-w 1)))
    (h : (min (max (min a b) (min c e)) (min (max a b) (max c e)) = 1 ∧
      max (max (min a b) (min c e)) (min (max a b) (max c e)) = 2) ∨
      min (max (min a b) (min c e)) (min (max a b) (max c e)) =
        max (max (min a b) (min c e)) (min (max a b) (max c e))) :
    γ * pathCF w a b c e - γ₂ * pathCF w₂ a b c e = (γ - γ₂) / 3 := by
  rw [pathCF_eq_third, pathCF_eq_third]
  rcases h with ⟨h1, h2⟩ | h
  · rw [h1, h2, show pathLen w 1 2 = w 1 from pathLen_succ w 1,
      show pathLen w₂ 1 2 = w₂ 1 from pathLen_succ w₂ 1]
    linear_combination (-(if max a b < min c e ∨ max c e < min a b then (2 / 3 : ℝ) else -1 / 3)) *
      hx
  · rw [h, pathLen_self, pathLen_self, neg_zero, exp_zero]
    ring

/-- The side of `1 - γ` in a bad diamond I: its internal path is the edge `w₂` or empty. -/
theorem branch_y {γ γ₂ : ℝ} {w w₂ : ℕ → ℝ} {a b c e : ℕ}
    (hy : (1 - γ₂) * (1 - exp (-w₂ 2)) = (1 - γ) * (1 - exp (-w 2)))
    (h : (min (max (min a b) (min c e)) (min (max a b) (max c e)) = 2 ∧
      max (max (min a b) (min c e)) (min (max a b) (max c e)) = 3) ∨
      min (max (min a b) (min c e)) (min (max a b) (max c e)) =
        max (max (min a b) (min c e)) (min (max a b) (max c e))) :
    (1 - γ) * pathCF w a b c e - (1 - γ₂) * pathCF w₂ a b c e = (γ₂ - γ) / 3 := by
  rw [pathCF_eq_third, pathCF_eq_third]
  rcases h with ⟨h1, h2⟩ | h
  · rw [h1, h2, show pathLen w 2 3 = w 2 from pathLen_succ w 2,
      show pathLen w₂ 2 3 = w₂ 2 from pathLen_succ w₂ 2]
    linear_combination (-(if max a b < min c e ∨ max c e < min a b then (2 / 3 : ℝ) else -1 / 3)) *
      hy
  · rw [h, pathLen_self, pathLen_self, neg_zero, exp_zero]
    ring

/-- Both sides of the lineage of the hybrid component in a bad diamond I. -/
theorem branch_sum {γ γ₂ : ℝ} {w w₂ : ℕ → ℝ} {a b c e a' b' c' e' : ℕ}
    (hx : γ₂ * (1 - exp (-w₂ 1)) = γ * (1 - exp (-w 1)))
    (hy : (1 - γ₂) * (1 - exp (-w₂ 2)) = (1 - γ) * (1 - exp (-w 2)))
    (h : (min (max (min a b) (min c e)) (min (max a b) (max c e)) = 1 ∧
      max (max (min a b) (min c e)) (min (max a b) (max c e)) = 2) ∨
      min (max (min a b) (min c e)) (min (max a b) (max c e)) =
        max (max (min a b) (min c e)) (min (max a b) (max c e)))
    (h' : (min (max (min a' b') (min c' e')) (min (max a' b') (max c' e')) = 2 ∧
      max (max (min a' b') (min c' e')) (min (max a' b') (max c' e')) = 3) ∨
      min (max (min a' b') (min c' e')) (min (max a' b') (max c' e')) =
        max (max (min a' b') (min c' e')) (min (max a' b') (max c' e'))) :
    γ * pathCF w a b c e + (1 - γ) * pathCF w a' b' c' e' =
      γ₂ * pathCF w₂ a b c e + (1 - γ₂) * pathCF w₂ a' b' c' e' := by
  have e1 := branch_x (γ := γ) (γ₂ := γ₂) hx h
  have e2 := branch_y (γ := γ) (γ₂ := γ₂) hy h'
  linarith

/-- A quartet tree with an empty internal path has CF `1/3`, whatever the edges. -/
theorem pathCF_of_middle_eq {w w₂ : ℕ → ℝ} {a b c e : ℕ}
    (h : min (max (min a b) (min c e)) (min (max a b) (max c e)) =
      max (max (min a b) (min c e)) (min (max a b) (max c e))) :
    pathCF w a b c e = pathCF w₂ a b c e := by
  rw [pathCF_eq_third, pathCF_eq_third, h, pathLen_self, pathLen_self]

/-- **The CFs of a bad diamond I read `x = γ(1 - x₁)` and `y = (1-γ)(1 - x₂)` only** (and the
separations): four lineages at positions of a 4-cycle, at most one at the positions `0, 1, 3`;
the lineage of the hybrid component sees the edge `w₁` (side of `γ`) or `w₂` (side of `1 - γ`)
as the internal path of its quartet tree, or none, and the others see none. -/
theorem badDiamond1_hybSum {γ γ₂ : ℝ} {w w₂ : ℕ → ℝ} (pos : Fin 4 → ℕ) (hpos : ∀ l, pos l < 4)
    (hsingle : ∀ l l', l ≠ l' → pos l = pos l' → pos l = 2)
    (hx : γ₂ * (1 - exp (-w₂ 1)) = γ * (1 - exp (-w 1)))
    (hy : (1 - γ₂) * (1 - exp (-w₂ 2)) = (1 - γ) * (1 - exp (-w 2))) :
    hybSum 4 γ w pos = hybSum 4 γ₂ w₂ pos := by
  have b0 := hpos 0
  have b1 := hpos 1
  have b2 := hpos 2
  have b3 := hpos 3
  have c01 := hsingle 0 1 (by decide)
  have c02 := hsingle 0 2 (by decide)
  have c03 := hsingle 0 3 (by decide)
  have c12 := hsingle 1 2 (by decide)
  have c13 := hsingle 1 3 (by decide)
  have c23 := hsingle 2 3 (by decide)
  by_cases hH : ∃ l₀, pos l₀ = 0
  · obtain ⟨l₀, hl₀⟩ := hH
    have hHeq : (univ.filter fun l => pos l = 0) = {l₀} := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun h => ?_, fun h => h ▸ hl₀⟩
      by_contra hne
      have := hsingle l l₀ hne (h.trans hl₀.symm)
      omega
    rw [hybSum_one 4 _ _ pos l₀ hHeq, hybSum_one 4 _ _ pos l₀ hHeq]
    fin_cases l₀ <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ite_true,
      ite_false, show ¬ ((0 : Fin 4) = 1) by decide, show ¬ ((0 : Fin 4) = 2) by decide,
      show ¬ ((0 : Fin 4) = 3) by decide, show ¬ ((1 : Fin 4) = 0) by decide,
      show ¬ ((1 : Fin 4) = 2) by decide, show ¬ ((1 : Fin 4) = 3) by decide,
      show ¬ ((2 : Fin 4) = 0) by decide, show ¬ ((2 : Fin 4) = 1) by decide,
      show ¬ ((2 : Fin 4) = 3) by decide, show ¬ ((3 : Fin 4) = 0) by decide,
      show ¬ ((3 : Fin 4) = 1) by decide, show ¬ ((3 : Fin 4) = 2) by decide] at hl₀ ⊢ <;>
    refine branch_sum hx hy ?_ ?_ <;> omega
  · push Not at hH
    have hHeq : (univ.filter fun l => pos l = 0) = ∅ := by
      ext l
      simp [hH l]
    rw [hybSum_none 4 _ _ pos hHeq, hybSum_none 4 _ _ pos hHeq]
    have := hH 0
    have := hH 1
    have := hH 2
    have := hH 3
    exact pathCF_of_middle_eq (by omega)

/-! ### The pair of the hybrid component -/

/-- **The 3×3 system of the hybrid pair** (determinant `abc p (x₁-1)(x₂-1)(x₁x₂+x₁+x₂-3)` up to
sign): the quartets `h h' | i j` for `(i, j) = (1, 2), (1, 3), (2, 3)` determine
`(U, V, W) = (π₀ x₀, π₀ x_{d-1}, π₀)` once `a = γ²`, `b = (1-γ)²`, `c = γ(1-γ)`, `x₁`, `x₂` and
`p = P(3, d-1)` are known. -/
theorem hybPair_unique {a b c p x1 x2 U V W U' V' W' : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : p ≠ 0) (hx1 : x1 ≠ 1) (hx2 : x2 ≠ 1) (h3 : x1 + x2 + x1 * x2 ≠ 3)
    (e12 : a * U + b * (x2 * p) * V + c * (3 - x1) * W =
      a * U' + b * (x2 * p) * V' + c * (3 - x1) * W')
    (e13 : a * U + b * p * V + c * (3 - x1 * x2) * W = a * U' + b * p * V' + c * (3 - x1 * x2) * W')
    (e23 : a * x1 * U + b * p * V + c * (3 - x2) * W =
      a * x1 * U' + b * p * V' + c * (3 - x2) * W') :
    U = U' ∧ V = V' ∧ W = W' := by
  have hW : c * (1 - x1) * (1 - x2) * (3 - x1 - x2 - x1 * x2) * (W - W') = 0 := by
    linear_combination (1 - x1) * e12 + (-(1 - x2) * x1 - (1 - x1)) * e13 + (1 - x2) * e23
  have h1 : (1 - x1) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have h2 : (1 - x2) ≠ 0 := sub_ne_zero.2 (Ne.symm hx2)
  have h3' : (3 - x1 - x2 - x1 * x2) ≠ 0 := fun h => h3 (by linarith)
  have hWW : W = W' := by
    have := mul_eq_zero.1 hW
    rcases this with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero (mul_ne_zero hc h1) h2) h3')
    · linarith
  subst hWW
  have hV : (1 - x2) * (b * p) * (V - V') = 0 := by linear_combination e13 - e12
  have hVV : V = V' := by
    rcases mul_eq_zero.1 hV with h | h
    · exact absurd h (mul_ne_zero h2 (mul_ne_zero hb hp))
    · linarith
  subst hVV
  have hU : a * (U - U') = 0 := by linear_combination e13
  rcases mul_eq_zero.1 hU with h | h
  · exact absurd h ha
  · exact ⟨by linarith, rfl, rfl⟩

/-- Paths between positions inside `[1, d-1]` agree when the edges between them do. -/
theorem exp_pathLen_congr {w w' : ℕ → ℝ} {a b : ℕ} (h : ∀ m, a ≤ m → m < b → w' m = w m) :
    exp (-pathLen w' a b) = exp (-pathLen w a b) := by
  unfold pathLen
  rw [Finset.sum_congr rfl fun m hm => h m (Finset.mem_Ico.1 hm).1 (Finset.mem_Ico.1 hm).2]

/-- `P(0, i) = x₀ P(1, i)` and `P(j, d) = P(j, d-1) x_{d-1}`. -/
theorem exp_pathLen_ends (w : ℕ → ℝ) {i j d : ℕ} (hi : 1 ≤ i) (hj : j ≤ d - 1) (hd : 1 ≤ d) :
    exp (-pathLen w 0 i) = exp (-w 0) * exp (-pathLen w 1 i) ∧
      exp (-pathLen w j d) = exp (-pathLen w j (d - 1)) * exp (-w (d - 1)) := by
  refine ⟨?_, ?_⟩
  · rw [exp_neg_pathLen_add w (b := 1) (by norm_num) hi,
      show pathLen w 0 1 = w 0 from pathLen_succ w 0]
  · have hlast : pathLen w (d - 1) d = w (d - 1) := by
      have h := pathLen_succ w (d - 1)
      rwa [Nat.sub_add_cancel hd] at h
    rw [exp_neg_pathLen_add w (b := d - 1) hj (by omega), hlast]

/-- **Once `γ` and the tree edges of the cycle are identified, so are the separations of all pairs
and, if the hybrid component has two taxa, the hybrid edges** (`d ≥ 4`). A pair at a position
`i ≥ 1` gives a CF `1 - (2/3) π K` with `K > 0` known: `K = γ + (1-γ) x₁` with the taxa at `0, 2`
for `i = 1`, `K = 1` with the taxa at `i - 1, i + 1` for `2 ≤ i ≤ d - 2`, and
`K = (1-γ) + γ x_{d-2}` with the taxa at `0, d - 2` for `i = d - 1`. A pair `h, h'` of the hybrid
component with taxa at `(1, 2)`, `(1, 3)` and `(2, 3)` gives the system of `Snaq.hybPair_unique`
in `(π₀ x₀, π₀ x_{d-1}, π₀)`; `π₀ > 0` (`Snaq.cyclePairSep_pos`) gives `x₀` and `x_{d-1}`. -/
theorem identify_rest {N N₂ : PNet X} (Ω : N.Cycle) (Ω₂ : N₂.Cycle) (hA : A1 N) (hA₂ : A1 N₂)
    (hc : Ω₂.components = Ω.components) (hs : SameCFs N N₂) (hk : 4 ≤ Ω.size)
    (hγ : Ω₂.γ = Ω.γ) (hw : ∀ m, 1 ≤ m → m ≤ Ω.size - 2 → Ω₂.edgeLen m = Ω.edgeLen m) :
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
  have hxpos : ∀ m, 1 ≤ m → m ≤ d - 2 → exp (-Ω.edgeLen m) < 1 := fun m h1 h2 =>
    exp_neg_lt_one (edgeLen_pos_of_A1 Ω hA.2.2.1 h1 h2)
  have hP : ∀ a b, 1 ≤ a → b ≤ d - 1 →
      exp (-pathLen Ω₂.edgeLen a b) = exp (-pathLen Ω.edgeLen a b) := fun a b ha hb =>
    exp_pathLen_congr fun m h1 h2 => hw m (by omega) (by omega)
  have hP1 : pathLen Ω.edgeLen 1 2 = Ω.edgeLen 1 := pathLen_succ _ 1
  -- the separation of a pair at a position `i ≥ 1`
  have hsep : ∀ i, 1 ≤ i → i < d → ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
      cyclePairSep Ω₂ i a b = cyclePairSep Ω i a b := by
    intro i hi1 hid a ha b hb hab
    by_cases h1 : i = 1
    · subst h1
      obtain ⟨t0, ht0⟩ := ht 0 (by omega)
      obtain ⟨t2, ht2⟩ := ht 2 (by omega)
      have E := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 1) (j := 0) (k := 2) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) ha hb hab ht0 ht2
      rw [pcf_pair_hyb_low _ _ _ _ le_rfl (by norm_num) (by omega),
        pcf_pair_hyb_low _ _ _ _ le_rfl (by norm_num) (by omega), hP 1 2 le_rfl (by omega), hγ]
        at E
      have hK : 0 < Ω.γ + (1 - Ω.γ) * exp (-pathLen Ω.edgeLen 1 2) :=
        add_pos_of_pos_of_nonneg hγ₀ (mul_nonneg (by linarith) (exp_pos _).le)
      have := mul_right_cancel₀ hK.ne' (by linarith : cyclePairSep Ω₂ 1 a b *
        (Ω.γ + (1 - Ω.γ) * exp (-pathLen Ω.edgeLen 1 2)) = cyclePairSep Ω 1 a b *
        (Ω.γ + (1 - Ω.γ) * exp (-pathLen Ω.edgeLen 1 2)))
      exact this
    by_cases hlast : i = d - 1
    · subst hlast
      obtain ⟨t0, ht0⟩ := ht 0 (by omega)
      obtain ⟨t2, ht2⟩ := ht (d - 2) (by omega)
      have E := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := d - 1) (j := 0) (k := d - 2) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) ha hb hab ht0 ht2
      rw [pcf_pair_hyb_high _ _ _ _ (by omega) (by omega) (by omega),
        pcf_pair_hyb_high _ _ _ _ (by omega) (by omega) (by omega),
        hP (d - 2) (d - 1) (by omega) le_rfl, hγ] at E
      have hK : 0 < (1 - Ω.γ) + Ω.γ * exp (-pathLen Ω.edgeLen (d - 2) (d - 1)) :=
        add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hγ₀.le (exp_pos _).le)
      exact mul_right_cancel₀ hK.ne' (by linarith)
    · obtain ⟨t0, ht0⟩ := ht (i - 1) (by omega)
      obtain ⟨t2, ht2⟩ := ht (i + 1) (by omega)
      have E := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := i) (j := i - 1) (k := i + 1) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) ha hb hab ht0 ht2
      rw [pcf_pair_mid _ _ _ _ (by omega) (by omega) (by omega),
        pcf_pair_mid _ _ _ _ (by omega) (by omega) (by omega)] at E
      linarith
  -- the pair of the hybrid component
  have hhyb : ∀ a ∈ Ω.component 0, ∀ b ∈ Ω.component 0, a ≠ b →
      cyclePairSep Ω₂ 0 a b = cyclePairSep Ω 0 a b ∧
        cyclePairSep Ω₂ 0 a b * exp (-Ω₂.edgeLen 0) = cyclePairSep Ω 0 a b * exp (-Ω.edgeLen 0) ∧
        cyclePairSep Ω₂ 0 a b * exp (-Ω₂.edgeLen (d - 1)) =
          cyclePairSep Ω 0 a b * exp (-Ω.edgeLen (d - 1)) := by
    intro a ha b hb hab
    obtain ⟨t1, ht1⟩ := ht 1 (by omega)
    obtain ⟨t2, ht2⟩ := ht 2 (by omega)
    obtain ⟨t3, ht3⟩ := ht 3 (by omega)
    have E12 := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 0) (j := 1) (k := 2) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (by omega) (by omega) ha hb hab ht1 ht2
    have E13 := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 0) (j := 1) (k := 3) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (by omega) (by omega) ha hb hab ht1 ht3
    have E23 := sameCF_pair hs hN hN₂ Ω Ω₂ hc (r := 0) (j := 2) (k := 3) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (by omega) (by omega) ha hb hab ht2 ht3
    rw [pcf_hybPair _ _ _ _ le_rfl (by norm_num) (by omega),
      pcf_hybPair _ _ _ _ le_rfl (by norm_num) (by omega)] at E12
    rw [pcf_hybPair _ _ _ _ le_rfl (by norm_num) (by omega),
      pcf_hybPair _ _ _ _ le_rfl (by norm_num) (by omega)] at E13
    rw [pcf_hybPair _ _ _ _ (by norm_num) (by norm_num) (by omega),
      pcf_hybPair _ _ _ _ (by norm_num) (by norm_num) (by omega)] at E23
    -- the paths, through the edges `w₁, w₂` and `P(3, d-1)`
    have hends : ∀ w : ℕ → ℝ, ∀ i j, 1 ≤ i → j ≤ d - 1 →
        exp (-pathLen w 0 i) = exp (-w 0) * exp (-pathLen w 1 i) ∧
        exp (-pathLen w j d) = exp (-pathLen w j (d - 1)) * exp (-w (d - 1)) :=
      fun w i j hi hj => exp_pathLen_ends w hi hj (by omega)
    have hp23 : ∀ w : ℕ → ℝ, exp (-pathLen w 2 (d - 1)) =
        exp (-w 2) * exp (-pathLen w 3 (d - 1)) := fun w => by
      rw [exp_neg_pathLen_add w (b := 3) (by norm_num) (by omega),
        show pathLen w 2 3 = w 2 from pathLen_succ w 2]
    have hp13 : ∀ w : ℕ → ℝ, exp (-pathLen w 1 3) = exp (-w 1) * exp (-w 2) := fun w => by
      rw [exp_neg_pathLen_add w (b := 2) (by norm_num) (by norm_num),
        show pathLen w 1 2 = w 1 from pathLen_succ w 1, show pathLen w 2 3 = w 2 from pathLen_succ w 2]
    rw [(hends _ 1 2 le_rfl (by omega)).1, (hends _ 1 2 le_rfl (by omega)).2,
      (hends _ 1 2 le_rfl (by omega)).1, (hends _ 1 2 le_rfl (by omega)).2, hp23, hp23,
      pathLen_self, pathLen_self, show pathLen Ω.edgeLen 1 2 = Ω.edgeLen 1 from pathLen_succ _ 1,
      show pathLen Ω₂.edgeLen 1 2 = Ω₂.edgeLen 1 from pathLen_succ _ 1] at E12
    rw [(hends _ 1 3 le_rfl (by omega)).1, (hends _ 1 3 le_rfl (by omega)).2,
      (hends _ 1 3 le_rfl (by omega)).1, (hends _ 1 3 le_rfl (by omega)).2,
      pathLen_self, pathLen_self, hp13, hp13] at E13
    rw [(hends _ 2 3 (by norm_num) (by omega)).1, (hends _ 2 3 (by norm_num) (by omega)).2,
      (hends _ 2 3 (by norm_num) (by omega)).1, (hends _ 2 3 (by norm_num) (by omega)).2,
      show pathLen Ω.edgeLen 1 2 = Ω.edgeLen 1 from pathLen_succ _ 1,
      show pathLen Ω₂.edgeLen 1 2 = Ω₂.edgeLen 1 from pathLen_succ _ 1,
      show pathLen Ω.edgeLen 2 3 = Ω.edgeLen 2 from pathLen_succ _ 2,
      show pathLen Ω₂.edgeLen 2 3 = Ω₂.edgeLen 2 from pathLen_succ _ 2] at E23
    rw [hP 3 (d - 1) (by norm_num) le_rfl, hw 1 le_rfl (by omega), hw 2 (by norm_num) (by omega),
      hγ] at E12 E13 E23
    simp only [neg_zero, exp_zero, mul_one] at E12 E13 E23
    have hx1 := hxpos 1 le_rfl (by omega)
    have hx2 := hxpos 2 (by norm_num) (by omega)
    have hx1' := exp_pos (-Ω.edgeLen 1)
    have hx2' := exp_pos (-Ω.edgeLen 2)
    obtain ⟨hU, hV, hW⟩ := hybPair_unique (a := Ω.γ ^ 2) (b := (1 - Ω.γ) ^ 2)
      (c := Ω.γ * (1 - Ω.γ)) (p := exp (-pathLen Ω.edgeLen 3 (d - 1)))
      (x1 := exp (-Ω.edgeLen 1)) (x2 := exp (-Ω.edgeLen 2))
      (U := cyclePairSep Ω₂ 0 a b * exp (-Ω₂.edgeLen 0))
      (V := cyclePairSep Ω₂ 0 a b * exp (-Ω₂.edgeLen (d - 1))) (W := cyclePairSep Ω₂ 0 a b)
      (U' := cyclePairSep Ω 0 a b * exp (-Ω.edgeLen 0))
      (V' := cyclePairSep Ω 0 a b * exp (-Ω.edgeLen (d - 1))) (W' := cyclePairSep Ω 0 a b)
      (pow_ne_zero _ hγ₀.ne') (pow_ne_zero _ (by linarith)) (mul_pos hγ₀ (by linarith)).ne'
      (exp_pos _).ne' hx1.ne hx2.ne (by nlinarith)
      (by linear_combination (3 / 2 : ℝ) * E12) (by linear_combination (3 / 2 : ℝ) * E13)
      (by linear_combination (3 / 2 : ℝ) * E23)
    exact ⟨hW, hU, hV⟩
  refine ⟨fun h2 => ?_, fun i hi a ha b hb hab => ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h2
    obtain ⟨hW, hU, hV⟩ := hhyb a ha b hb hab
    have hπ := cyclePairSep_pos Ω hN hA.weak (by omega) ha hb hab
    rw [hW] at hU hV
    exact ⟨neg_injective (exp_injective (mul_left_cancel₀ hπ.ne' hU)),
      neg_injective (exp_injective (mul_left_cancel₀ hπ.ne' hV))⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi1
    · exact (hhyb a ha b hb hab).1
    · exact hsep i hi1 hi a ha b hb hab

/-! ### Diamonds -/

/-- The paths of a 4-cycle. -/
theorem exp_pathLen_four (w : ℕ → ℝ) :
    exp (-pathLen w 0 1) = exp (-w 0) ∧ exp (-pathLen w 0 2) = exp (-w 0) * exp (-w 1) ∧
      exp (-pathLen w 1 2) = exp (-w 1) ∧ exp (-pathLen w 1 3) = exp (-w 1) * exp (-w 2) ∧
      exp (-pathLen w 2 3) = exp (-w 2) ∧ exp (-pathLen w 2 4) = exp (-w 2) * exp (-w 3) ∧
      exp (-pathLen w 3 4) = exp (-w 3) := by
  have s : ∀ a, pathLen w a (a + 1) = w a := pathLen_succ w
  refine ⟨by rw [s 0], ?_, by rw [s 1], ?_, by rw [s 2], ?_, by rw [s 3]⟩
  · rw [exp_neg_pathLen_add w (b := 1) (by norm_num) (by norm_num), s 0, s 1]
  · rw [exp_neg_pathLen_add w (b := 2) (by norm_num) (by norm_num), s 1, s 2]
  · rw [exp_neg_pathLen_add w (b := 3) (by norm_num) (by norm_num), s 2, s 3]

/-- The coefficient of `γ` in the linear equation of a bad diamond II (separation `1`): from the
observables `F₁₂, F₁₃, F₂₃` (the `(3/2)(1 - CF)` of `h h' | i j`) and `x = γ(1 - x₁)`,
`y = (1-γ)(1 - x₂)`. -/
def bd2K (F12 F13 F23 x y : ℝ) : ℝ :=
  (F13 - F23) * y - (F13 - F12) * x - 2 * x ^ 2 * y + 2 * x * y ^ 2

/-- The constant term of the linear equation of a bad diamond II. -/
def bd2R (F12 F13 x y : ℝ) : ℝ :=
  F13 * x * y - (F13 - F12) * x - 2 * x ^ 2 * y + x ^ 2 * y ^ 2

/-- **The linear equation of a bad diamond II in `γ`**: `γ K = R`, with `K` and `R` functions of
the observables, holds for all parameters, and `K = x y D` with `D` the quantity of
`Snaq.diamondD`. -/
theorem bd2_identity (g z0 z1 z2 z3 : ℝ) :
    g * bd2K (g ^ 2 * z0 + (1 - g) ^ 2 * (z2 * z3) + g * (1 - g) * (3 - z1))
        (g ^ 2 * z0 + (1 - g) ^ 2 * z3 + g * (1 - g) * (3 - z1 * z2))
        (g ^ 2 * (z0 * z1) + (1 - g) ^ 2 * z3 + g * (1 - g) * (3 - z2))
        (g * (1 - z1)) ((1 - g) * (1 - z2)) =
      bd2R (g ^ 2 * z0 + (1 - g) ^ 2 * (z2 * z3) + g * (1 - g) * (3 - z1))
        (g ^ 2 * z0 + (1 - g) ^ 2 * z3 + g * (1 - g) * (3 - z1 * z2))
        (g * (1 - z1)) ((1 - g) * (1 - z2)) ∧
    bd2K (g ^ 2 * z0 + (1 - g) ^ 2 * (z2 * z3) + g * (1 - g) * (3 - z1))
        (g ^ 2 * z0 + (1 - g) ^ 2 * z3 + g * (1 - g) * (3 - z1 * z2))
        (g ^ 2 * (z0 * z1) + (1 - g) ^ 2 * z3 + g * (1 - g) * (3 - z2))
        (g * (1 - z1)) ((1 - g) * (1 - z2)) =
      g * (1 - z1) * ((1 - g) * (1 - z2)) *
        ((1 - g) * ((1 - z2) + (1 - z3)) - g * ((1 - z0) + (1 - z1))) := by
  unfold bd2K bd2R
  constructor <;> ring

/-- **Bad diamond II with separation `1`: the parameters from the observables.** If two parameter
vectors give the same `x`, `y`, `F₁₂`, `F₁₃`, `F₂₃` and `x y D ≠ 0` for the first, they are
equal: `γ K = R` (`Snaq.bd2_identity`) gives `γ`, then `x` and `y` give `x₁, x₂`, and
`F₁₃ - F₁₂`, `F₁₂` give `x₃`, `x₀`. -/
theorem bd2_unique {g g' x0 x1 x2 x3 y0 y1 y2 y3 : ℝ}
    (hX : g' * (1 - y1) = g * (1 - x1)) (hY : (1 - g') * (1 - y2) = (1 - g) * (1 - x2))
    (h12 : g' ^ 2 * y0 + (1 - g') ^ 2 * (y2 * y3) + g' * (1 - g') * (3 - y1) =
      g ^ 2 * x0 + (1 - g) ^ 2 * (x2 * x3) + g * (1 - g) * (3 - x1))
    (h13 : g' ^ 2 * y0 + (1 - g') ^ 2 * y3 + g' * (1 - g') * (3 - y1 * y2) =
      g ^ 2 * x0 + (1 - g) ^ 2 * x3 + g * (1 - g) * (3 - x1 * x2))
    (h23 : g' ^ 2 * (y0 * y1) + (1 - g') ^ 2 * y3 + g' * (1 - g') * (3 - y2) =
      g ^ 2 * (x0 * x1) + (1 - g) ^ 2 * x3 + g * (1 - g) * (3 - x2))
    (hg : g ≠ 0) (hg1 : 1 - g ≠ 0) (hx1 : 1 - x1 ≠ 0) (hx2 : 1 - x2 ≠ 0)
    (hD : (1 - g) * ((1 - x2) + (1 - x3)) - g * ((1 - x0) + (1 - x1)) ≠ 0) :
    g' = g ∧ y0 = x0 ∧ y1 = x1 ∧ y2 = x2 ∧ y3 = x3 := by
  obtain ⟨i1, k1⟩ := bd2_identity g x0 x1 x2 x3
  obtain ⟨i2, -⟩ := bd2_identity g' y0 y1 y2 y3
  rw [h12, h13, h23, hX, hY] at i2
  have hK : g * (1 - x1) * ((1 - g) * (1 - x2)) *
      ((1 - g) * ((1 - x2) + (1 - x3)) - g * ((1 - x0) + (1 - x1))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hg hx1) (mul_ne_zero hg1 hx2)) hD
  have hgg : (g' - g) * bd2K (g ^ 2 * x0 + (1 - g) ^ 2 * (x2 * x3) + g * (1 - g) * (3 - x1))
      (g ^ 2 * x0 + (1 - g) ^ 2 * x3 + g * (1 - g) * (3 - x1 * x2))
      (g ^ 2 * (x0 * x1) + (1 - g) ^ 2 * x3 + g * (1 - g) * (3 - x2))
      (g * (1 - x1)) ((1 - g) * (1 - x2)) = 0 := by linear_combination i2 - i1
  rw [k1] at hgg
  have hg' : g' = g := by
    rcases mul_eq_zero.1 hgg with h | h
    · linarith
    · exact absurd h hK
  subst hg'
  have hy1 : y1 = x1 := by
    have := mul_left_cancel₀ hg hX
    linarith
  have hy2 : y2 = x2 := by
    have := mul_left_cancel₀ hg1 hY
    linarith
  subst hy1 hy2
  have hy3 : y3 = x3 := by
    have e : (1 - g') ^ 2 * (1 - y2) * (y3 - x3) = 0 := by linear_combination h13 - h12
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero _ hg1) hx2)
    · linarith
  subst hy3
  have hy0 : y0 = x0 := by
    have e : g' ^ 2 * (y0 - x0) = 0 := by linear_combination h12
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (pow_ne_zero _ hg)
    · linarith
  exact ⟨rfl, hy0, rfl, rfl, rfl⟩

/-- The first equation of a good diamond with pairs at the positions `0` and `2`, in a candidate
`G` and the separation `V` of the hybrid pair: the observables `F₁₂, F₁₃, F₂₃`, `x`, `y` after
eliminating `π₀ γ² x₀` and `π₀ (1-γ)² x₃`. -/
def gdI (F12 F13 F23 x y G V : ℝ) : ℝ :=
  x * y * F13 - ((F13 - F23) * G * y + (F13 - F12) * (1 - G) * x +
    V * (2 * x * (1 - G) + 2 * y * G - x * y) * x * y)

/-- The second equation of the good diamond, with the observable `H` of the two pairs. -/
def gdII (F12 F13 F23 H x y G V : ℝ) : ℝ :=
  x * y * H - ((F13 - F23) * (G - x) * y + (F13 - F12) * (1 - G - y) * x +
    2 * V * (x * (1 - G) + y * G - x * y) * x * y)

/-- The two equations hold at the parameters, for all values. -/
theorem gd_identity (g z0 z1 z2 z3 V : ℝ) :
    gdI (V * (g ^ 2 * z0 + (1 - g) ^ 2 * (z2 * z3) + g * (1 - g) * (3 - z1)))
      (V * (g ^ 2 * z0 + (1 - g) ^ 2 * z3 + g * (1 - g) * (3 - z1 * z2)))
      (V * (g ^ 2 * (z0 * z1) + (1 - g) ^ 2 * z3 + g * (1 - g) * (3 - z2)))
      (g * (1 - z1)) ((1 - g) * (1 - z2)) g V = 0 ∧
    gdII (V * (g ^ 2 * z0 + (1 - g) ^ 2 * (z2 * z3) + g * (1 - g) * (3 - z1)))
      (V * (g ^ 2 * z0 + (1 - g) ^ 2 * z3 + g * (1 - g) * (3 - z1 * z2)))
      (V * (g ^ 2 * (z0 * z1) + (1 - g) ^ 2 * z3 + g * (1 - g) * (3 - z2)))
      (V * (g ^ 2 * (z0 * z1) + (1 - g) ^ 2 * (z2 * z3) + 2 * g * (1 - g)))
      (g * (1 - z1)) ((1 - g) * (1 - z2)) g V = 0 := by
  unfold gdI gdII
  constructor <;> ring

-- The polynomial identity of `gd_gamma` has degree about 15 in eight variables.
set_option maxRecDepth 100000 in
/-- **The good diamond with pairs at `0` and `2`: `γ` from the observables.** If a candidate
`(G, V)` satisfies the two equations at the observables of the parameters `(g, x, W)`, then
`(g - G) W x³ y³ D = 0`, with `x = g(1 - x₁)`, `y = (1-g)(1 - x₂)` and `D` the quantity of
`Snaq.diamondD`: eliminating `V` leaves an equation linear in `G`. -/
theorem gd_gamma (g x0 x1 x2 x3 W G V : ℝ)
    (h1 : gdI (W * (g ^ 2 * x0 + (1 - g) ^ 2 * (x2 * x3) + g * (1 - g) * (3 - x1)))
      (W * (g ^ 2 * x0 + (1 - g) ^ 2 * x3 + g * (1 - g) * (3 - x1 * x2)))
      (W * (g ^ 2 * (x0 * x1) + (1 - g) ^ 2 * x3 + g * (1 - g) * (3 - x2)))
      (g * (1 - x1)) ((1 - g) * (1 - x2)) G V = 0)
    (h2 : gdII (W * (g ^ 2 * x0 + (1 - g) ^ 2 * (x2 * x3) + g * (1 - g) * (3 - x1)))
      (W * (g ^ 2 * x0 + (1 - g) ^ 2 * x3 + g * (1 - g) * (3 - x1 * x2)))
      (W * (g ^ 2 * (x0 * x1) + (1 - g) ^ 2 * x3 + g * (1 - g) * (3 - x2)))
      (W * (g ^ 2 * (x0 * x1) + (1 - g) ^ 2 * (x2 * x3) + 2 * g * (1 - g)))
      (g * (1 - x1)) ((1 - g) * (1 - x2)) G V = 0) :
    (g - G) * W * (g * (1 - x1)) ^ 3 * ((1 - g) * (1 - x2)) ^ 3 *
      ((1 - g) * ((1 - x2) + (1 - x3)) - g * ((1 - x0) + (1 - x1))) = 0 := by
  unfold gdI at h1
  unfold gdII at h2
  linear_combination ((2 * (g * (1 - x1)) * (1 - G) + 2 * ((1 - g) * (1 - x2)) * G -
      g * (1 - x1) * ((1 - g) * (1 - x2))) * (g * (1 - x1)) * ((1 - g) * (1 - x2))) * h2 -
    (2 * (g * (1 - x1) * (1 - G) + (1 - g) * (1 - x2) * G -
      g * (1 - x1) * ((1 - g) * (1 - x2))) * (g * (1 - x1)) * ((1 - g) * (1 - x2))) * h1

end Snaq
