module

public import Snaq.Components.ReparamCF
public import Snaq.Components.PairEval
import all Phylogenetics.NMSC.Level1.Cycle

/-! # Witnesses of non-detectability and non-identifiability

A network with the shape of `N` whose cycle `Ω` has other parameters (`Snaq.reparamNet`) has the
quartet CFs of `N` as soon as the closed form `Snaq.pairCycleCFx` agrees at every placement of four
lineages on the components (`Snaq.reparam_sameCFs`). This module sets the edges of the new cycle
from target lengths `w'` of the edges of the cycle (`Snaq.targetEdge`: when the root of `N` is the
top node of `Ω`, the two edges at the root share the target length of the edge they form, in the
proportions of `Ω`), gathers what A1 says about the parameters of `Ω`, and concludes
`Snaq.Undetectable` (`Snaq.undetectable_of_reparam`) or `Snaq.NotIdentifiable`
(`Snaq.notIdentifiable_of_reparam`) from the agreement of the closed forms, or from the CFs of the
quartets with at most two taxa per component (`Snaq.notIdentifiable_of_reparam_quartets`). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

universe u

local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side

variable {X : Type u} [DecidableEq X] {N : PNet X} (Ω : N.Cycle)

/-! ### The parameters of a cycle under A1 -/

omit [DecidableEq X] in
/-- The subnetwork below the top node of a cycle satisfies A1. -/
theorem edgesA1_top (hA : A1 N) : Net.EdgesA1 Ω.top :=
  Net.edgesA1_subnet Ω.mem hA.2.2.1

omit [DecidableEq X] in
/-- The inheritance probability of a cycle under A1. -/
theorem gamma_mem_A1 (hA : A1 N) : 0 < Ω.γ ∧ Ω.γ < 1 :=
  hA.2.2.2 _ _ _ _ _ Ω.mem

omit [DecidableEq X] in
/-- Positive edge lengths satisfy A1. -/
theorem A1_of_A1Pos (hA : A1Pos N) : A1 N :=
  ⟨hA.1, hA.2.1, Net.edgesA1_of_edgesPos hA.2.2.1, hA.2.2.2⟩

omit [DecidableEq X] in
private theorem side_eq_hyb {S : PSide X} (h : S.nodes = []) : S = .hyb S.hybLen := by
  cases S with
  | hyb ℓ => rfl
  | node => simp [Phylogenetics.Side.nodes] at h

omit [DecidableEq X] in
/-- **The edge at the root**: under A1, if the root is the top node of the cycle, the edge of the
cycle that the two edges at the root form is positive. -/
theorem edgeLen_root_pos (hA : A1 N) (h : Ω.top = N) : 0 < Ω.edgeLen Ω.side₁.nodes.length := by
  set p := Ω.side₁.nodes.length with hp
  set q := Ω.side₂.nodes.length with hq
  have hE := sideEdges_of_edgesA1 Ω (edgesA1_top Ω hA)
  rw [edgeLen_of_eq Ω h, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  have h0 := (hE p (by omega)).1
  have h1 := (hE (p + 1) (by omega)).1
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · exfalso
      have e₁ : Ω.side₁ = .hyb Ω.side₁.hybLen := side_eq_hyb (List.length_eq_zero_iff.1 (by omega))
      have e₂ : Ω.side₂ = .hyb Ω.side₂.hybLen := side_eq_hyb (List.length_eq_zero_iff.1 (by omega))
      apply hA.2.1 Ω.γ Ω.side₁.hybLen Ω.side₂.hybLen Ω.ℓ Ω.below
      rw [← e₁, ← e₂]
      exact h.symm
    · exact add_pos_of_nonneg_of_pos h0 ((hE (p + 1) (by omega)).2 (by omega) (by omega))
  · exact add_pos_of_pos_of_nonneg ((hE p (by omega)).2 (by omega) (by omega)) h1

/-- Under A1 the edges of a cycle are nonnegative. -/
theorem edgeLen_nonneg_of_A1 (hA : A1 N) {m : ℕ} (hm : m < Ω.size) : 0 ≤ Ω.edgeLen m := by
  have hE := sideEdges_of_edgesA1 Ω (edgesA1_top Ω hA)
  by_cases h : Ω.top = N
  · have hs := Net.Cycle.size_of_top_eq Ω h
    rw [edgeLen_of_eq Ω h]
    split_ifs with h1 h2
    · exact (hE m (by omega)).1
    · exact add_nonneg (hE _ (by omega)).1 (hE _ (by omega)).1
    · exact (hE (m + 1) (by omega)).1
  · have hs := Net.Cycle.size_of_top_ne Ω h
    rw [edgeLen_of_ne Ω h]
    exact (hE m (by omega)).1

/-- **Under A1 the tree edges of a cycle are positive**: the edges between the positions `m` and
`m + 1` for `1 ≤ m ≤ d - 2`. -/
theorem edgeLen_pos (hA : A1 N) {m : ℕ} (hm1 : 1 ≤ m) (hm : m + 2 ≤ Ω.size) :
    0 < Ω.edgeLen m := by
  have hE := sideEdges_of_edgesA1 Ω (edgesA1_top Ω hA)
  by_cases h : Ω.top = N
  · have hs := Net.Cycle.size_of_top_eq Ω h
    by_cases h2 : m = Ω.side₁.nodes.length
    · rw [h2]; exact edgeLen_root_pos Ω hA h
    rw [edgeLen_of_eq Ω h]
    split_ifs with h1
    · exact (hE m (by omega)).2 hm1 (by omega)
    · exact (hE (m + 1) (by omega)).2 (by omega) (by omega)
  · have hs := Net.Cycle.size_of_top_ne Ω h
    rw [edgeLen_of_ne Ω h]
    exact (hE m (by omega)).2 hm1 (by omega)

/-- With positive edge lengths, all the edges of a cycle are positive. -/
theorem edgeLen_pos_of_A1Pos (hA : A1Pos N) {m : ℕ} (hm : m < Ω.size) : 0 < Ω.edgeLen m := by
  have hE := sideEdges_of_edgesPos Ω (Net.edgesPos_of_mem_subnets Ω.mem hA.2.2.1)
  by_cases h : Ω.top = N
  · have hs := Net.Cycle.size_of_top_eq Ω h
    rw [edgeLen_of_eq Ω h]
    split_ifs with h1 h2
    · exact hE m (by omega)
    · exact add_pos (hE _ (by omega)) (hE _ (by omega))
    · exact hE (m + 1) (by omega)
  · have hs := Net.Cycle.size_of_top_ne Ω h
    rw [edgeLen_of_ne Ω h]
    exact hE m (by omega)

/-- A list of positive numbers has a positive lower bound. -/
theorem exists_lower_of_pos : ∀ l : List ℝ, (∀ b ∈ l, 0 < b) → ∃ c > 0, ∀ b ∈ l, c ≤ b
  | [], _ => ⟨1, one_pos, by simp⟩
  | a :: t, h => by
    obtain ⟨c, hc, hct⟩ := exists_lower_of_pos t fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨min a c, lt_min (h a List.mem_cons_self) hc, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hct b hb)

omit [DecidableEq X] in
/-- Under A1 the edges to the attached subnetworks, and above the top node of the cycle, have
lengths at least some `c > 0`. -/
theorem exists_pendant_lower (hA : A1 N) :
    ∃ c > 0, (∀ i b M, (cyclePendants Ω).getD i none = some (b, M) → c ≤ b) ∧
      ∀ ℓ ∈ Net.holeLens (Net.punch Ω.top N), c ≤ ℓ := by
  have hpos : ∀ b ∈ ((cyclePendants Ω).filterMap id).map Prod.fst ++
      Net.holeLens (Net.punch Ω.top N), 0 < b := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨⟨b', M⟩, hbM, rfl⟩ := List.mem_map.1 hb
      have hmem : some (b', M) ∈ cyclePendants Ω := by simpa using hbM
      unfold cyclePendants at hmem
      obtain ⟨-, hS₁, hS₂, -⟩ := edgesA1_top Ω hA
      have h₀ : 0 < Ω.ℓ := (edgesA1_top Ω hA).1
      simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse,
        Option.some.injEq, Prod.mk.injEq] at hmem
      rcases hmem with ((⟨rfl, -⟩ | ⟨n, hn, rfl, -⟩) | hr) | ⟨n, hn, rfl, -⟩
      · exact h₀
      · exact ((Side.nodes_edgesA1 hS₁).1 n hn).2
      · split_ifs at hr <;> simp at hr
      · exact ((Side.nodes_edgesA1 hS₂).1 n hn).2
    · have hNK := (Net.edgesA1_bind (fun o => o.elim Ω.top .leaf) (Net.punch Ω.top N)).1
        (by rw [Net.bind_punch]; exact hA.2.2.1)
      exact Net.holeLens_pos hNK.1 b hb
  obtain ⟨c, hc, hcl⟩ := exists_lower_of_pos _ hpos
  refine ⟨c, hc, fun i b M h => hcl b (List.mem_append_left _ ?_), fun ℓ hℓ =>
    hcl ℓ (List.mem_append_right _ hℓ)⟩
  have hmem : some (b, M) ∈ cyclePendants Ω := by
    rcases lt_or_ge i (cyclePendants Ω).length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi] at h
      exact h ▸ List.getElem_mem hi
    · rw [List.getD_eq_default _ _ hi] at h
      exact absurd h (by simp)
  exact List.mem_map.2 ⟨(b, M), List.mem_filterMap.2 ⟨_, hmem, rfl⟩, rfl⟩

omit [DecidableEq X] in
/-- **Separations multiplied by factors of logarithm below some `c > 0`** keep the edges to the
attached subnetworks, and above the top node, positive. -/
theorem exists_lam_bound (hA : A1 N) :
    ∃ c > 0, ∀ lam : ℕ → ℝ, (∀ i, Real.log (lam i) < c) →
      (∀ i b M, (cyclePendants Ω).getD i none = some (b, M) → 0 < b - Real.log (lam i)) ∧
      (Ω.top ≠ N → ∀ ℓ ∈ Net.holeLens (Net.punch Ω.top N),
        0 < ℓ - Real.log (lam (Ω.side₁.nodes.length + 1))) := by
  obtain ⟨c, hc, h1, h2⟩ := exists_pendant_lower Ω hA
  exact ⟨c, hc, fun lam hlam => ⟨fun i b M h => by linarith [h1 i b M h, hlam i],
    fun _ ℓ hℓ => by linarith [h2 ℓ hℓ, hlam (Ω.side₁.nodes.length + 1)]⟩⟩

omit [DecidableEq X] in
/-- The separations unchanged. -/
theorem lam_one (hA : A1 N) :
    (∀ i b M, (cyclePendants Ω).getD i none = some (b, M) →
      0 < b - Real.log ((fun _ => (1 : ℝ)) i)) ∧
    (Ω.top ≠ N → ∀ ℓ ∈ Net.holeLens (Net.punch Ω.top N),
      0 < ℓ - Real.log ((fun _ => (1 : ℝ)) (Ω.side₁.nodes.length + 1))) := by
  obtain ⟨c, hc, h⟩ := exists_lam_bound Ω hA
  exact h _ fun i => by simpa using hc

/-- Under A1, `0 < e^{-w} ≤ 1` for the edges of the cycle. -/
theorem expEdge_mem (hA : A1 N) {m : ℕ} (hm : m < Ω.size) :
    0 < Real.exp (-Ω.edgeLen m) ∧ Real.exp (-Ω.edgeLen m) ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (edgeLen_nonneg_of_A1 Ω hA hm))⟩

/-- Under A1, `e^{-w} < 1` for the tree edges of the cycle. -/
theorem expEdge_lt_one (hA : A1 N) {m : ℕ} (hm1 : 1 ≤ m) (hm : m + 2 ≤ Ω.size) :
    Real.exp (-Ω.edgeLen m) < 1 :=
  Real.exp_lt_one_iff.2 (neg_neg_of_pos (edgeLen_pos Ω hA hm1 hm))

/-- With positive edge lengths, `e^{-w} < 1` for all the edges of the cycle. -/
theorem expEdge_lt_one_of_A1Pos (hA : A1Pos N) {m : ℕ} (hm : m < Ω.size) :
    Real.exp (-Ω.edgeLen m) < 1 :=
  Real.exp_lt_one_iff.2 (neg_neg_of_pos (edgeLen_pos_of_A1Pos Ω hA hm))

/-! ### Target lengths for the edges of the cycle -/

open Classical in
/-- The lengths of the edges of the sides that give the cycle the edge lengths `w`: when the root of
`N` is the top node of `Ω`, the two edges at the root share `w p` in the proportions of `Ω`. -/
def targetEdge (w : ℕ → ℝ) (e : ℕ) : ℝ :=
  if Ω.top = N then
    if e < Ω.side₁.nodes.length then w e
    else if e = Ω.side₁.nodes.length then
      w e * ((sideEdges Ω).getD e 0 / Ω.edgeLen Ω.side₁.nodes.length)
    else if e = Ω.side₁.nodes.length + 1 then
      w (e - 1) * ((sideEdges Ω).getD e 0 / Ω.edgeLen Ω.side₁.nodes.length)
    else w (e - 1)
  else w e

/-- **The new cycle has the target edge lengths.** -/
theorem reparam_edgeLen_target (hN : N.leaves.Nodup) (γ' : ℝ) (w lam : ℕ → ℝ)
    (hroot : Ω.top = N → Ω.edgeLen Ω.side₁.nodes.length ≠ 0) {m : ℕ} (hm : m < Ω.size) :
    (reparamCycle Ω ⟨γ', targetEdge Ω w, lam⟩).edgeLen m = w m := by
  by_cases h : Ω.top = N
  · have hs := Net.Cycle.size_of_top_eq Ω h
    have hL := hroot h
    rw [reparam_edgeLen_of_eq Ω _ hN h hm]
    simp only [targetEdge, ite_eq_left h]
    split_ifs with h1 h2 h3 h4 h5 <;> try omega
    · rfl
    · subst h2
      have e := edgeLen_of_eq Ω h Ω.side₁.nodes.length
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl] at e
      rw [show Ω.side₁.nodes.length + 1 - 1 = Ω.side₁.nodes.length by omega, ← mul_add,
        ← add_div, ← e, div_self hL, mul_one]
    · rw [show m + 1 - 1 = m by omega]
  · rw [reparam_edgeLen_of_ne Ω _ hN h hm]
    simp only [targetEdge, ite_eq_right h]

/-- **The target edges satisfy A1** if each target length is that of `Ω` or positive. -/
theorem targetEdge_A1 (hA : A1 N) (w : ℕ → ℝ) (hw : ∀ m < Ω.size, w m = Ω.edgeLen m ∨ 0 < w m) :
    0 ≤ targetEdge Ω w 0 ∧
      0 ≤ targetEdge Ω w (Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1) ∧
      ∀ e, 1 ≤ e → e ≤ Ω.side₁.nodes.length + Ω.side₂.nodes.length → 0 < targetEdge Ω w e := by
  set p := Ω.side₁.nodes.length with hp
  set q := Ω.side₂.nodes.length with hq
  have hE := sideEdges_of_edgesA1 Ω (edgesA1_top Ω hA)
  -- each new side edge keeps the sign of the old one
  have key : ∀ e, e < p + q + 2 → (0 ≤ (sideEdges Ω).getD e 0 → 0 ≤ targetEdge Ω w e) ∧
      (0 < (sideEdges Ω).getD e 0 → 0 < targetEdge Ω w e) := by
    intro e he
    by_cases h : Ω.top = N
    · have hs := Net.Cycle.size_of_top_eq Ω h
      have hL := edgeLen_root_pos Ω hA h
      have eL := edgeLen_of_eq Ω h p
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl] at eL
      simp only [targetEdge, ite_eq_left h]
      split_ifs with h1 h2 h3
      · have e' := edgeLen_of_eq Ω h e
        rw [ite_eq_left h1] at e'
        rcases hw e (by omega) with hw' | hw'
        · rw [hw', e']; exact ⟨id, id⟩
        · exact ⟨fun _ => hw'.le, fun _ => hw'⟩
      · subst h2
        rcases hw p (by omega) with hw' | hw'
        · rw [hw', eL, mul_div_cancel₀ _ (eL ▸ hL.ne')]; exact ⟨id, id⟩
        · exact ⟨fun h0 => mul_nonneg hw'.le (div_nonneg h0 hL.le),
            fun h0 => mul_pos hw' (div_pos h0 hL)⟩
      · subst h3
        rw [show p + 1 - 1 = p by omega]
        rcases hw p (by omega) with hw' | hw'
        · rw [hw', eL, mul_div_cancel₀ _ (eL ▸ hL.ne')]; exact ⟨id, id⟩
        · exact ⟨fun h0 => mul_nonneg hw'.le (div_nonneg h0 hL.le),
            fun h0 => mul_pos hw' (div_pos h0 hL)⟩
      · have e' := edgeLen_of_eq Ω h (e - 1)
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show e - 1 + 1 = e by omega] at e'
        rcases hw (e - 1) (by omega) with hw' | hw'
        · rw [hw', e']; exact ⟨id, id⟩
        · exact ⟨fun _ => hw'.le, fun _ => hw'⟩
    · have hs := Net.Cycle.size_of_top_ne Ω h
      simp only [targetEdge, ite_eq_right h]
      rcases hw e (by omega) with hw' | hw'
      · rw [hw', edgeLen_of_ne Ω h]; exact ⟨id, id⟩
      · exact ⟨fun _ => hw'.le, fun _ => hw'⟩
  exact ⟨(key 0 (by omega)).1 (hE 0 (by omega)).1,
    (key _ (by omega)).1 (hE (p + q + 1) (by omega)).1,
    fun e he1 he2 => (key e (by omega)).2 ((hE e (by omega)).2 he1 he2)⟩

/-! ### The witnesses -/

/-- The quantities `x m = e^{-w m}` of the edges of `Ω`. -/
abbrev expEdge (m : ℕ) : ℝ := Real.exp (-Ω.edgeLen m)

/-- **A witness of non-detectability**: a network with the shape of `N` whose cycle has the
components of `Ω`, the inheritance probability `γ' ∈ {0, 1}`, the edge lengths `w'` and the
separations of `Ω` multiplied by `lam`, with the closed form of `Ω` at every placement of four
lineages. -/
theorem undetectable_of_reparam (hA : A1 N) (γ' : ℝ) (hγ' : γ' = 0 ∨ γ' = 1) (w' lam : ℕ → ℝ)
    (hw' : ∀ m < Ω.size, w' m = Ω.edgeLen m ∨ 0 < w' m) (hlam : ∀ i, 0 < lam i)
    (hpend : ∀ i b M, (cyclePendants Ω).getD i none = some (b, M) → 0 < b - Real.log (lam i))
    (hhole : Ω.top ≠ N → ∀ ℓ ∈ Net.holeLens (Net.punch Ω.top N),
      0 < ℓ - Real.log (lam (Ω.side₁.nodes.length + 1)))
    (hcf : ∀ (pos : Fin 4 → ℕ) (π : ℕ → ℝ), (∀ l, pos l < Ω.size) →
      (∀ i, #(univ.filter fun l => pos l = i) ≤ 2) →
      (∀ i, #(univ.filter fun l => pos l = i) ≤ #(Ω.component i)) →
      pairCycleCFx Ω.size Ω.γ (expEdge Ω) π pos =
        pairCycleCFx Ω.size γ' (fun m => Real.exp (-w' m)) (fun i => lam i * π i) pos) :
    Undetectable N Ω := by
  set P : CycleParams := ⟨γ', targetEdge Ω w', lam⟩
  have hN := hA.1
  have hw : ∀ m < Ω.size, (reparamCycle Ω P).edgeLen m = w' m := fun m hm =>
    reparam_edgeLen_target Ω hN γ' w' lam (fun h => (edgeLen_root_pos Ω hA h).ne') hm
  refine ⟨reparamNet Ω P, reparamCycle Ω P, sameShape_reparamNet Ω P,
    reparamCycle_components Ω P hN,
    reparam_A1Without Ω P hA hγ' (targetEdge_A1 Ω hA w' hw') hpend hhole,
    reparam_sameCFs Ω P hN hlam fun pos π hpos htwo hle => ?_⟩
  rw [pairCycleCF_eq_x, pairCycleCF_eq_x, hcf pos π hpos htwo hle]
  exact pairCycleCFx_congr _ _ (fun m hm => by rw [hw m hm]) hpos

/-- **A witness of non-identifiability**: a network with the shape of `N` under A1 whose cycle has
the components of `Ω`, another inheritance probability `γ' ∈ (0, 1)`, the edge lengths `w'` and the
separations of `Ω` multiplied by `lam`, with the closed form of `Ω` at every placement of four
lineages. -/
theorem notIdentifiable_of_reparam (hA : A1 N) (γ' : ℝ) (hγ' : 0 < γ' ∧ γ' < 1) (hne : γ' ≠ Ω.γ)
    (w' lam : ℕ → ℝ)
    (hw' : ∀ m < Ω.size, w' m = Ω.edgeLen m ∨ 0 < w' m) (hlam : ∀ i, 0 < lam i)
    (hpend : ∀ i b M, (cyclePendants Ω).getD i none = some (b, M) → 0 < b - Real.log (lam i))
    (hhole : Ω.top ≠ N → ∀ ℓ ∈ Net.holeLens (Net.punch Ω.top N),
      0 < ℓ - Real.log (lam (Ω.side₁.nodes.length + 1)))
    (hcf : ∀ (pos : Fin 4 → ℕ) (π : ℕ → ℝ), (∀ l, pos l < Ω.size) →
      (∀ i, #(univ.filter fun l => pos l = i) ≤ 2) →
      (∀ i, #(univ.filter fun l => pos l = i) ≤ #(Ω.component i)) →
      pairCycleCFx Ω.size Ω.γ (expEdge Ω) π pos =
        pairCycleCFx Ω.size γ' (fun m => Real.exp (-w' m)) (fun i => lam i * π i) pos) :
    NotIdentifiable N Ω := by
  set P : CycleParams := ⟨γ', targetEdge Ω w', lam⟩
  have hN := hA.1
  have hw : ∀ m < Ω.size, (reparamCycle Ω P).edgeLen m = w' m := fun m hm =>
    reparam_edgeLen_target Ω hN γ' w' lam (fun h => (edgeLen_root_pos Ω hA h).ne') hm
  refine ⟨reparamNet Ω P, reparamCycle Ω P, sameShape_reparamNet Ω P,
    reparam_A1 Ω P hA hγ' (targetEdge_A1 Ω hA w' hw') hpend hhole,
    reparamCycle_components Ω P hN,
    reparam_sameCFs Ω P hN hlam fun pos π hpos htwo hle => ?_, hne⟩
  rw [pairCycleCF_eq_x, pairCycleCF_eq_x, hcf pos π hpos htwo hle]
  exact pairCycleCFx_congr _ _ (fun m hm => by rw [hw m hm]) hpos

/-- **A witness of non-identifiability, from the quartets that see the cycle**: the network of
`Snaq.notIdentifiable_of_reparam`, if every network whose cycle has the components of `Ω`, the
inheritance probability `γ'`, the edge lengths `w'` and the separations of `Ω` multiplied by `lam`
has the CF of `N` on four distinct taxa with at most two in each component. -/
theorem notIdentifiable_of_reparam_quartets (hA : A1 N) (γ' : ℝ) (hγ' : 0 < γ' ∧ γ' < 1)
    (hne : γ' ≠ Ω.γ) (w' lam : ℕ → ℝ)
    (hw' : ∀ m < Ω.size, w' m = Ω.edgeLen m ∨ 0 < w' m) (hlam : ∀ i, 0 < lam i)
    (hpend : ∀ i b M, (cyclePendants Ω).getD i none = some (b, M) → 0 < b - Real.log (lam i))
    (hhole : Ω.top ≠ N → ∀ ℓ ∈ Net.holeLens (Net.punch Ω.top N),
      0 < ℓ - Real.log (lam (Ω.side₁.nodes.length + 1)))
    (hq : ∀ (N₂ : PNet X) (Ω₂ : N₂.Cycle), N₂.leaves.Nodup → Ω₂.components = Ω.components →
      Ω₂.γ = γ' → (∀ m < Ω.size, Ω₂.edgeLen m = w' m) →
      (∀ i < Ω.size, ∀ a ∈ Ω.component i, ∀ b ∈ Ω.component i, a ≠ b →
        cyclePairSep Ω₂ i a b = lam i * cyclePairSep Ω i a b) →
      ∀ x : Fin 4 → X, Function.Injective x → ∀ pos : Fin 4 → ℕ, (∀ l, pos l < Ω.size) →
        (∀ l, x l ∈ Ω.component (pos l)) → (∀ i, #(univ.filter fun l => pos l = i) ≤ 2) →
        N.quartetCF (x 0) (x 1) (x 2) (x 3) = N₂.quartetCF (x 0) (x 1) (x 2) (x 3)) :
    NotIdentifiable N Ω := by
  set P : CycleParams := ⟨γ', targetEdge Ω w', lam⟩
  have hN := hA.1
  have hw : ∀ m < Ω.size, (reparamCycle Ω P).edgeLen m = w' m := fun m hm =>
    reparam_edgeLen_target Ω hN γ' w' lam (fun h => (edgeLen_root_pos Ω hA h).ne') hm
  refine ⟨reparamNet Ω P, reparamCycle Ω P, sameShape_reparamNet Ω P,
    reparam_A1 Ω P hA hγ' (targetEdge_A1 Ω hA w' hw') hpend hhole,
    reparamCycle_components Ω P hN,
    reparam_sameCFs_of_pairs Ω P hN (hq _ _ (by rw [reparamNet_leaves]; exact hN)
      (reparamCycle_components Ω P hN) rfl hw fun i hi a ha b hb hab =>
        reparam_cyclePairSep Ω P hN hi (hlam i) hab ha hb), hne⟩

/-! ### Changing one edge -/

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

/-- A value near `a` other than `a` with a property that holds near `a`. -/
theorem exists_ne_of_eventually {a : ℝ} {p : ℝ → Prop} (h : ∀ᶠ g in nhds a, p g) :
    ∃ g, g ≠ a ∧ p g := by
  obtain ⟨g, hg, hne⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {a}ᶜ) (a := a))).exists
  exact ⟨g, hne, hg⟩

end Snaq
