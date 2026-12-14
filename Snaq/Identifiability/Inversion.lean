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

end Snaq
