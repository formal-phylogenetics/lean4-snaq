module

public import Snaq.Components.Defs
public import Snaq.Components.Top
public import Phylogenetics.NMSC.Level1.Cycle
import all Phylogenetics.NMSC.Level1.Process
import all Phylogenetics.NMSC.Level1.Arms
import all Phylogenetics.NMSC.Level1.Cycle
import all Phylogenetics.NMSC.Level1.Consistency

/-! # The subnetworks attached to a cycle, by position

The forest at the top node of a cycle `Ω` is `Snaq.cycleTop` of the forests that the subnetworks
attached to `Ω` (`Snaq.cyclePendants`) send to the cycle (`Snaq.forestDist_top_eq_cycleTop`): the
input at the position `h` is the forest at the top of the pendant edge of the subnetwork at that
position (`Snaq.pendDist`). The positions of `Snaq.cyclePendants` are those of
`Phylogenetics.Net.Cycle.components`. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

universe u

local notation "PNet" => Phylogenetics.Net
local notation "Forest" => Finset (Finset (Fin 4))

variable {X : Type u} [DecidableEq X] {N : PNet X} (Ω : N.Cycle)

/-! ### The subnetworks by position -/

theorem cyclePendants_length : (cyclePendants Ω).length = Ω.size := by
  unfold cyclePendants Net.Cycle.size Net.Cycle.components
  split_ifs <;> simp

omit [DecidableEq X] in
theorem cyclePendants_zero : (cyclePendants Ω).getD 0 none = some (Ω.ℓ, Ω.below) := by
  simp [cyclePendants]

omit [DecidableEq X] in
theorem cyclePendants_side₁ {i : ℕ} (hi : i < Ω.side₁.nodes.length) :
    (cyclePendants Ω).getD (i + 1) none =
      some ((Ω.side₁.nodes.reverse[i]'(by simpa using hi)).2.1,
        (Ω.side₁.nodes.reverse[i]'(by simpa using hi)).2.2) := by
  have hA : i < (Ω.side₁.nodes.reverse.map (fun n => some (n.2.1, n.2.2))).length := by
    simpa using hi
  unfold cyclePendants
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [List.getD_cons_succ, List.getD_append _ _ _ _ hA, List.getD_eq_getElem _ _ hA,
    List.getElem_map]

omit [DecidableEq X] in
theorem cyclePendants_root (h : Ω.top ≠ N) :
    (cyclePendants Ω).getD (Ω.side₁.nodes.length + 1) none = none := by
  rw [cyclePendants, ite_eq_right h, List.append_assoc, List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem cyclePendants_side₂ {i : ℕ} (hi : i < Ω.side₂.nodes.length) :
    (cyclePendants Ω).getD (Ω.size - (i + 1)) none =
      some ((Ω.side₂.nodes.reverse[i]'(by simpa using hi)).2.1,
        (Ω.side₂.nodes.reverse[i]'(by simpa using hi)).2.2) := by
  obtain ⟨pre, hpre⟩ : ∃ pre, cyclePendants Ω =
      pre ++ Ω.side₂.nodes.map (fun n => some (n.2.1, n.2.2)) := ⟨_, rfl⟩
  have hs : Ω.size = pre.length + Ω.side₂.nodes.length := by
    rw [← cyclePendants_length, hpre]; simp
  rw [hpre, List.getD_append_right _ _ _ _ (by omega),
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_reverse]
  have hidx : Ω.size - (i + 1) - pre.length = Ω.side₂.nodes.length - 1 - i := by omega
  simp only [hidx]

/-- The components of the cycle are read from its attached subnetworks. -/
theorem component_eq_cyclePendants {i : ℕ} (hi : i < Ω.size) :
    Ω.component i = ((cyclePendants Ω).getD i none).elim (N.taxa \ Ω.top.taxa)
      fun bm => bm.2.taxa := by
  have hc : Ω.components = (cyclePendants Ω).map
      fun o => o.elim (N.taxa \ Ω.top.taxa) fun bm => bm.2.taxa := by
    unfold Net.Cycle.components cyclePendants
    split_ifs <;> simp [Function.comp_def]
  have hi' : i < (cyclePendants Ω).length := by rw [cyclePendants_length]; exact hi
  unfold Net.Cycle.component
  rw [hc, List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map,
    List.getD_eq_getElem _ _ hi']

omit [DecidableEq X] in
/-- The subnetworks attached to the cycle are subnetworks of `N`: their leaves are leaves of
`N`. -/
theorem cyclePendants_sublist {i : ℕ} {b : ℝ} {M : PNet X}
    (h : (cyclePendants Ω).getD i none = some (b, M)) : M.leaves.Sublist N.leaves := by
  have hmem : some (b, M) ∈ cyclePendants Ω := by
    rcases lt_or_ge i (cyclePendants Ω).length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi] at h
      exact h ▸ List.getElem_mem hi
    · rw [List.getD_eq_default _ _ hi] at h
      exact absurd h (by simp)
  unfold cyclePendants at hmem
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse,
    Option.some.injEq, Prod.mk.injEq] at hmem
  rcases hmem with ((⟨-, rfl⟩ | ⟨n, hn, -, rfl⟩) | hr) | ⟨n, hn, -, rfl⟩
  · exact nc_below_sublist Ω
  · exact (nc_pendant₁_sublist Ω hn).trans (nc_top_sublist Ω)
  · split_ifs at hr <;> simp at hr
  · exact (nc_pendant₂_sublist Ω hn).trans (nc_top_sublist Ω)

/-! ### The forest at the top node -/

/-- The forest that the subnetwork at position `h` sends to the cycle (to the hybrid node for
`h = 0`): its forest at the top of its pendant edge. -/
def pendDist (x : Fin 4 → X) (h : ℕ) : Forest → ℝ :=
  ((cyclePendants Ω).getD h none).elim (Pi.single ∅ 1)
    fun bm => bm.2.forestDist x ᵥ* kingmanTransition bm.1

/-- The side `side₁` is the arm `armL` of the inputs `pendDist`. -/
private theorem side₁_eq_armL (x : Fin 4 → X) (F : Forest) :
    Ω.side₁.forestDist x F =
      armL Ω.side₁.nodes.length Ω.edgeLen (ncTopLen Ω.side₁) (Pi.single F 1) (pendDist Ω x) := by
  rw [Side.forestDist_eq_armDist]
  unfold armL armG
  congr 1
  · congr 2
    split_ifs with hp
    · exact (ncTopLen_of_nil (List.length_eq_zero_iff.1 hp)).symm
    · rw [nc_edgeLen_of_lt Ω (Nat.pos_of_ne_zero hp), ncE_zero]
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < Ω.side₁.nodes.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [pendDist, cyclePendants_side₁ Ω hi]
      rfl
    · dsimp only
      split_ifs with hip
      · rw [ncTopLen_of_pos (by omega), List.getElem_reverse]
        exact congrArg (fun n : ℝ × ℝ × PNet X => n.1) (getElem_congr_idx (by omega))
      · rw [nc_edgeLen_of_lt Ω (by omega), ncE_side₁ Ω hi]

/-- The side `side₂` is the arm `armR` of the inputs `pendDist`. -/
private theorem side₂_eq_armR (x : Fin 4 → X) (F : Forest) :
    Ω.side₂.forestDist x F =
      armR Ω.size Ω.side₂.nodes.length Ω.edgeLen (ncTopLen Ω.side₂) (Pi.single F 1)
        (pendDist Ω x) := by
  have hqd : Ω.side₂.nodes.length + Ω.side₁.nodes.length + 1 ≤ Ω.size := by
    by_cases h : Ω.top = N
    · rw [Net.Cycle.size_of_top_eq Ω h]; omega
    · rw [Net.Cycle.size_of_top_ne Ω h]; omega
  rw [Side.forestDist_eq_armDist]
  unfold armR armG
  congr 1
  · congr 2
    split_ifs with hq
    · exact (ncTopLen_of_nil (List.length_eq_zero_iff.1 hq)).symm
    · by_cases h : Ω.top = N
      · have hs := Net.Cycle.size_of_top_eq Ω h
        have hm : Ω.side₁.nodes.length < Ω.size - 1 := by omega
        rw [nc_edgeLen_of_eq_of_gt Ω h hm,
          show Ω.size - 1 + 1 = Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1 by omega,
          ncE_last]
      · have hs := Net.Cycle.size_of_top_ne Ω h
        rw [nc_edgeLen_of_ne Ω h,
          show Ω.size - 1 = Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1 by omega, ncE_last]
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < Ω.side₂.nodes.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [pendDist, cyclePendants_side₂ Ω hi]
      rfl
    · dsimp only
      split_ifs with hiq
      · rw [ncTopLen_of_pos (by omega), List.getElem_reverse]
        exact congrArg (fun n : ℝ × ℝ × PNet X => n.1) (getElem_congr_idx (by omega))
      · rw [List.getElem_reverse]
        have hj : Ω.side₂.nodes.length - 1 - i < Ω.side₂.nodes.length := by omega
        by_cases h : Ω.top = N
        · have hs := Net.Cycle.size_of_top_eq Ω h
          have hm : Ω.side₁.nodes.length < Ω.size - (i + 1) - 1 := by omega
          rw [nc_edgeLen_of_eq_of_gt Ω h hm,
            show Ω.size - (i + 1) - 1 + 1 =
              Ω.side₁.nodes.length + 1 + (Ω.side₂.nodes.length - 1 - i) by omega,
            ncE_side₂ Ω hj]
        · have hs := Net.Cycle.size_of_top_ne Ω h
          rw [nc_edgeLen_of_ne Ω h,
            show Ω.size - (i + 1) - 1 =
              Ω.side₁.nodes.length + 1 + (Ω.side₂.nodes.length - 1 - i) by omega,
            ncE_side₂ Ω hj]

theorem pendDist_zero (x : Fin 4 → X) :
    pendDist Ω x 0 = Ω.below.forestDist x ᵥ* kingmanTransition Ω.ℓ := by
  rw [pendDist, cyclePendants_zero]
  rfl

/-- **The forest at the top node of the cycle** is `cycleTop` of the forests that the attached
subnetworks send to it. -/
private theorem forestDist_top_eq_cycleTop (x : Fin 4 → X) :
    Ω.top.forestDist x = cycleTop Ω.γ Ω.size Ω.side₁.nodes.length Ω.side₂.nodes.length
      Ω.edgeLen (ncTopLen Ω.side₁) (ncTopLen Ω.side₂) (pendDist Ω x) := by
  funext G
  rw [Net.Cycle.top, Net.forestDist]
  simp only [cycleTop, side₁_eq_armL, side₂_eq_armR, pendDist_zero]

/-! ### The forests sent by a subnetwork with one or two sampled lineages -/

/-- The forest at the top of an edge of length `b` above a network `M` with distinct leaf labels: a
probability distribution on good forests of the lineages sampled from `M` that contain their
singletons. -/
theorem forestDist_vecMul_supp (M : PNet X) (hM : M.leaves.Nodup) (x : Fin 4 → X) (b : ℝ)
    {G : Forest} (hG : (M.forestDist x ᵥ* kingmanTransition b) G ≠ 0) :
    IsGoodForest G ∧ ((univ.filter fun l => x l ∈ M.taxa).image fun l => {l}) ⊆ G ∧
      lineages G = univ.filter fun l => x l ∈ M.taxa := by
  have hG' : ∑ F, M.forestDist x F * kingmanTransition b F G ≠ 0 := hG
  obtain ⟨F, -, hF⟩ := Finset.exists_ne_zero_of_sum_ne_zero hG'
  have hF1 := left_ne_zero_of_mul hF
  rw [Net.forestDist_eq] at hF1
  obtain ⟨f1, f2, f3⟩ := Net.forestDistOf_single_support M hM (sampledAt x)
    (fun z _ => isGoodForest_singletons _) (fun z _ y _ hzy => disjoint_lineages_sampledAt x hzy)
    hF1
  obtain ⟨g1, g2, g3⟩ := kingmanTransition_support_good f1 (right_ne_zero_of_mul hF)
  have hlin : lineages F = univ.filter fun l => x l ∈ M.taxa := by
    rw [f3]
    ext l
    simp [sampledAt, lineages_image_singleton, Net.taxa]
  refine ⟨g1, fun C hC => g2 ?_, g3.trans hlin⟩
  obtain ⟨l, hl, rfl⟩ := mem_image.1 hC
  have hl' : x l ∈ M.leaves := by simpa [Net.taxa] using hl
  exact f2 (x l) hl' (by simp [sampledAt])

theorem forestDist_vecMul_sum (M : PNet X) (hM : M.leaves.Nodup) (x : Fin 4 → X) (b : ℝ) :
    ∑ G, (M.forestDist x ᵥ* kingmanTransition b) G = 1 := by
  rw [np_sum_vecMul (fun F hF => by
    rw [Net.forestDist_eq] at hF
    exact (Net.forestDistOf_single_support M hM (sampledAt x)
      (fun z _ => isGoodForest_singletons _)
      (fun z _ y _ hzy => disjoint_lineages_sampledAt x hzy) hF).1.1),
    Net.forestDist_eq]
  exact Net.forestDistOf_single_sum M hM _ (fun z _ => isGoodForest_singletons _)
    fun z _ y _ hzy => disjoint_lineages_sampledAt x hzy

/-- The forest of two lineages that have not coalesced. -/
abbrev apartF (l l' : Fin 4) : Forest := ({l, l'} : Finset (Fin 4)).image fun i => {i}

/-- The forest of two lineages that have coalesced. -/
abbrev mergedF (l l' : Fin 4) : Forest := insert {l, l'} (apartF l l')

/-- A probability distribution on good forests of two lineages that contain their singletons mixes
the two forests where they are apart and coalesced. -/
theorem dist_pair {μ : Forest → ℝ} {l l' : Fin 4} (hll : l ≠ l')
    (hsupp : ∀ G, μ G ≠ 0 → IsGoodForest G ∧ apartF l l' ⊆ G ∧ lineages G = {l, l'})
    (hsum : ∑ G, μ G = 1) :
    μ = μ (apartF l l') • Pi.single (apartF l l') 1 +
      (1 - μ (apartF l l')) • Pi.single (mergedF l l') 1 := by
  have hne : apartF l l' ≠ mergedF l l' := by
    intro h
    have : ({l, l'} : Finset (Fin 4)) ∈ apartF l l' := h ▸ mem_insert_self _ _
    simp only [apartF, mem_image, mem_insert, mem_singleton] at this
    obtain ⟨i, -, hi⟩ := this
    have h2 := congrArg Finset.card hi
    rw [card_singleton, card_pair hll] at h2
    omega
  have hcases : ∀ G, μ G ≠ 0 → G = apartF l l' ∨ G = mergedF l l' := by
    intro G hG
    obtain ⟨g1, g2, g3⟩ := hsupp G hG
    have hsub : ∀ C ∈ G, C = {l} ∨ C = {l'} ∨ C = {l, l'} := by
      intro C hC
      have hCl : C ⊆ {l, l'} := g3 ▸ subset_lineages hC
      have hCne := g1.1.1 C hC
      by_cases hl : l ∈ C <;> by_cases hl' : l' ∈ C
      · exact Or.inr (Or.inr (Subset.antisymm hCl (insert_subset hl (singleton_subset_iff.2 hl'))))
      · refine Or.inl (eq_singleton_iff_unique_mem.2 ⟨hl, fun m hm => ?_⟩)
        rcases mem_insert.1 (hCl hm) with h | h
        · exact h
        · exact absurd (mem_singleton.1 h ▸ hm) hl'
      · refine Or.inr (Or.inl (eq_singleton_iff_unique_mem.2 ⟨hl', fun m hm => ?_⟩))
        rcases mem_insert.1 (hCl hm) with h | h
        · exact absurd (h ▸ hm) hl
        · exact mem_singleton.1 h
      · obtain ⟨m, hm⟩ := hCne
        rcases mem_insert.1 (hCl hm) with h | h
        · exact absurd (h ▸ hm) hl
        · exact absurd (mem_singleton.1 h ▸ hm) hl'
    by_cases hm : ({l, l'} : Finset (Fin 4)) ∈ G
    · right
      refine Subset.antisymm (fun C hC => ?_) (insert_subset hm g2)
      rcases hsub C hC with rfl | rfl | rfl
      · exact mem_insert_of_mem (mem_image.2 ⟨l, by simp, rfl⟩)
      · exact mem_insert_of_mem (mem_image.2 ⟨l', by simp, rfl⟩)
      · exact mem_insert_self _ _
    · left
      refine Subset.antisymm (fun C hC => ?_) g2
      rcases hsub C hC with rfl | rfl | rfl
      · exact mem_image.2 ⟨l, by simp, rfl⟩
      · exact mem_image.2 ⟨l', by simp, rfl⟩
      · exact absurd hC hm
  have hzero : ∀ G, G ≠ apartF l l' → G ≠ mergedF l l' → μ G = 0 := fun G h1 h2 => by
    by_contra h
    rcases hcases G h with h | h
    · exact h1 h
    · exact h2 h
  have hsum' : μ (apartF l l') + μ (mergedF l l') = 1 := by
    rw [← hsum, Fintype.sum_eq_add _ _ hne fun G ⟨h1, h2⟩ => hzero G h1 h2]
  funext G
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h1 : G = apartF l l'
  · subst h1
    rw [ite_eq_left rfl, ite_eq_right hne]
    ring
  by_cases h2 : G = mergedF l l'
  · subst h2
    rw [ite_eq_right (Ne.symm hne), ite_eq_left rfl]
    linarith
  rw [ite_eq_right h1, ite_eq_right h2, hzero G h1 h2]
  ring

/-- The restriction of the forest of two lineages `l ≠ l'` apart to these two lineages, numbered
`0` and `1`. -/
private theorem restrict_apartF {l l' : Fin 4} (hll : l ≠ l') {e : Fin 2 ↪ Fin 4} (h0 : e 0 = l)
    (h1 : e 1 = l') : restrictForest e (apartF l l') = ({{0}, {1}} : Finset (Finset (Fin 2))) := by
  have he : ∀ j, e j = ![l, l'] j := fun j => by fin_cases j <;> simp [h0, h1]
  ext D
  rw [mem_restrictForest]
  simp only [apartF, mem_image, mem_insert, mem_singleton]
  constructor
  · rintro ⟨A, ⟨i, hi, rfl⟩, -, rfl⟩
    rcases hi with rfl | rfl
    · left
      ext j
      fin_cases j <;> simp [he, Ne.symm hll]
    · right
      ext j
      fin_cases j <;> simp [he, hll]
  · rintro (rfl | rfl)
    · refine ⟨{l}, ⟨l, Or.inl rfl, rfl⟩, ⟨0, by simp [h0]⟩, ?_⟩
      ext j
      fin_cases j <;> simp [he, Ne.symm hll]
    · refine ⟨{l'}, ⟨l', Or.inr rfl, rfl⟩, ⟨1, by simp [h1]⟩, ?_⟩
      ext j
      fin_cases j <;> simp [he, hll]

/-- The restriction of the forest of two coalesced lineages has their cluster. -/
private theorem univ_mem_restrict_mergedF {l l' : Fin 4} {e : Fin 2 ↪ Fin 4} (h0 : e 0 = l)
    (h1 : e 1 = l') : (univ : Finset (Fin 2)) ∈ restrictForest e (mergedF l l') := by
  have he : ∀ j, e j = ![l, l'] j := fun j => by fin_cases j <;> simp [h0, h1]
  refine (mem_restrictForest e).2 ⟨{l, l'}, mem_insert_self _ _, ⟨0, by simp [h0]⟩, ?_⟩
  ext j
  fin_cases j <;> simp [he]

/-- **The separation of a pair, read on four lineages.** If exactly the lineages `l ≠ l'` are
sampled from `M`, the probability that they are apart at the top of an edge of length `b` above
`M` is `Snaq.pairSep M b (x l) (x l')`. -/
theorem pairSep_eq (M : PNet X) (hM : M.leaves.Nodup) (x : Fin 4 → X) {l l' : Fin 4}
    (hll : l ≠ l') (hT : (univ.filter fun i => x i ∈ M.taxa) = {l, l'}) (b : ℝ) :
    (M.forestDist x ᵥ* kingmanTransition b) (apartF l l') = pairSep M b (x l) (x l') := by
  set e : Fin 2 ↪ Fin 4 := ⟨![l, l'], fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩ with he
  have he0 : e 0 = l := rfl
  have he1 : e 1 = l' := rfl
  have hxe : ![x l, x l'] = x ∘ e := by
    funext i
    fin_cases i <;> rfl
  set μ := M.forestDist x ᵥ* kingmanTransition b with hμ
  have hsupp : ∀ G, μ G ≠ 0 → IsGoodForest G ∧ apartF l l' ⊆ G ∧ lineages G = {l, l'} :=
    fun G hG => by
      have := forestDist_vecMul_supp M hM x b hG
      rw [hT] at this
      exact this
  have hpush : nr_push e μ = M.forestDist (x ∘ e) ᵥ* kingmanTransition b := by
    rw [hμ, nr_push_kT e (fun F hF => (nr_supp_net x M hM F hF).1.1), nr_net x e M hM]
  have hpair := dist_pair hll hsupp (forestDist_vecMul_sum M hM x b)
  unfold pairSep
  rw [hxe, ← hpush]
  unfold nr_push
  rw [Fintype.sum_eq_single (apartF l l') fun G hG => ?_,
    ite_eq_left (restrict_apartF hll he0 he1)]
  by_cases hm : G = mergedF l l'
  · subst hm
    refine ite_eq_right fun hr => ?_
    have := univ_mem_restrict_mergedF he0 he1
    rw [hr] at this
    exact absurd this (by decide)
  · have h0 : μ G = 0 := by
      rw [hpair]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, hG, hm, ite_false, smul_eq_mul,
        mul_zero, add_zero]
    simp [h0]

end Snaq
