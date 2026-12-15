module

public import Snaq.Components.Defs
public import Snaq.Components.Top
public import Phylogenetics.NMSC.Level1.Cycle
import Phylogenetics.NMSC.Level1.Process
import Phylogenetics.NMSC.Level1.Arms
import Phylogenetics.NMSC.Level1.Consistency

/-! # The subnetworks attached to a cycle, by position

The forest at the top node of a cycle `Ω` is `Snaq.cycleTop` of the forests that the subnetworks
attached to `Ω` (`Snaq.cyclePendants`, at the positions of `Phylogenetics.Net.Cycle.components`)
send to the cycle: the input at the position `h` is the forest at the top of the pendant edge of the
subnetwork there (`Snaq.pendDist`). A subnetwork with one sampled lineage sends it unchanged
(`Snaq.pendDist_of_le_one`); one with two sends them apart with probability `Snaq.pairSep`, and
coalesced otherwise (`Snaq.pendDist_of_pair`, `Snaq.pairSep_eq`).

`Snaq.sum_top_eq_pairCycleCF`: for four taxa in the components of `Ω`, at most two per component,
the expected score of the forest at the top node, with the lineages of the component of the root
added as singletons, is `Snaq.pairCycleCF` with `π = 1` at the position of the component of the
root. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

universe u

local notation "PNet" => Phylogenetics.Net
local notation "Forest" => Finset (Finset (Fin 4))

variable {X : Type u} [DecidableEq X] {N : PNet X} (Ω : N.Cycle)

/-! ### The subnetworks by position -/

/-- There is one attached subnetwork, or the component of the root, per component. -/
theorem cyclePendants_length : (cyclePendants Ω).length = Ω.size := by
  unfold cyclePendants Net.Cycle.size Net.Cycle.components
  split_ifs <;> simp

omit [DecidableEq X] in
/-- Position `0`: the network below the hybrid node. -/
theorem cyclePendants_zero : (cyclePendants Ω).getD 0 none = some (Ω.ℓ, Ω.below) := by
  simp [cyclePendants]

omit [DecidableEq X] in
/-- Position `i + 1 ≤ p`: the subnetwork hanging from the node at height `i + 1` of
`side₁`. -/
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
/-- Position `p + 1`: the component of the root, if the top node of the cycle is not the root. -/
theorem cyclePendants_root (h : Ω.top ≠ N) :
    (cyclePendants Ω).getD (Ω.side₁.nodes.length + 1) none = none := by
  rw [cyclePendants, ite_eq_right h, List.append_assoc, List.getD_append_right _ _ _ _ (by simp)]
  simp

/-- Position `d - (i + 1)`: the subnetwork hanging from the node at height `i + 1` of
`side₂`. -/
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
  · exact Net.Cycle.leaves_below_sublist Ω
  · exact (Net.Cycle.leaves_sublist_of_mem_side₁ Ω hn).trans (Net.Cycle.leaves_top_sublist Ω)
  · split_ifs at hr <;> simp at hr
  · exact (Net.Cycle.leaves_sublist_of_mem_side₂ Ω hn).trans (Net.Cycle.leaves_top_sublist Ω)

/-! ### The forest at the top node -/

/-- The forest that the subnetwork at position `h` sends to the cycle (to the hybrid node for
`h = 0`): its forest at the top of its pendant edge. -/
def pendDist (x : Fin 4 → X) (h : ℕ) : Forest → ℝ :=
  ((cyclePendants Ω).getD h none).elim (Pi.single ∅ 1)
    fun bm => bm.2.forestDist x ᵥ* kingmanTransition bm.1

/-- The side `side₁` is the arm `armL` of the inputs `pendDist`. -/
private theorem side₁_eq_armL (x : Fin 4 → X) (F : Forest) :
    Ω.side₁.forestDist x F =
      armL Ω.side₁.nodes.length Ω.edgeLen (Side.topLen Ω.side₁) (Pi.single F 1) (pendDist Ω x) := by
  rw [Side.forestDist_eq_armDist]
  unfold armL armG
  congr 1
  · congr 2
    split_ifs with hp
    · exact (Side.topLen_of_nodes_eq_nil (List.length_eq_zero_iff.1 hp)).symm
    · rw [Net.Cycle.edgeLen_of_lt Ω (Nat.pos_of_ne_zero hp), Net.Cycle.sideEdges_getD_zero]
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
      · rw [Side.topLen_of_pos (by omega), List.getElem_reverse]
        exact congrArg (fun n : ℝ × ℝ × PNet X => n.1) (getElem_congr_idx (by omega))
      · rw [Net.Cycle.edgeLen_of_lt Ω (by omega), Net.Cycle.sideEdges_getD_side₁ Ω hi]

/-- The side `side₂` is the arm `armR` of the inputs `pendDist`. -/
private theorem side₂_eq_armR (x : Fin 4 → X) (F : Forest) :
    Ω.side₂.forestDist x F =
      armR Ω.size Ω.side₂.nodes.length Ω.edgeLen (Side.topLen Ω.side₂) (Pi.single F 1)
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
    · exact (Side.topLen_of_nodes_eq_nil (List.length_eq_zero_iff.1 hq)).symm
    · by_cases h : Ω.top = N
      · have hs := Net.Cycle.size_of_top_eq Ω h
        have hm : Ω.side₁.nodes.length < Ω.size - 1 := by omega
        rw [Net.Cycle.edgeLen_of_top_eq_of_gt Ω h hm,
          show Ω.size - 1 + 1 = Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1 by omega,
          Net.Cycle.sideEdges_getD_last]
      · have hs := Net.Cycle.size_of_top_ne Ω h
        rw [Net.Cycle.edgeLen_of_top_ne Ω h,
          show Ω.size - 1 = Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1 by omega,
          Net.Cycle.sideEdges_getD_last]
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
      · rw [Side.topLen_of_pos (by omega), List.getElem_reverse]
        exact congrArg (fun n : ℝ × ℝ × PNet X => n.1) (getElem_congr_idx (by omega))
      · rw [List.getElem_reverse]
        have hj : Ω.side₂.nodes.length - 1 - i < Ω.side₂.nodes.length := by omega
        by_cases h : Ω.top = N
        · have hs := Net.Cycle.size_of_top_eq Ω h
          have hm : Ω.side₁.nodes.length < Ω.size - (i + 1) - 1 := by omega
          rw [Net.Cycle.edgeLen_of_top_eq_of_gt Ω h hm,
            show Ω.size - (i + 1) - 1 + 1 =
              Ω.side₁.nodes.length + 1 + (Ω.side₂.nodes.length - 1 - i) by omega,
            Net.Cycle.sideEdges_getD_side₂ Ω hj]
        · have hs := Net.Cycle.size_of_top_ne Ω h
          rw [Net.Cycle.edgeLen_of_top_ne Ω h,
            show Ω.size - (i + 1) - 1 =
              Ω.side₁.nodes.length + 1 + (Ω.side₂.nodes.length - 1 - i) by omega,
            Net.Cycle.sideEdges_getD_side₂ Ω hj]

/-- The hybrid node receives the forest at the top of the child edge of the hybrid node. -/
theorem pendDist_zero (x : Fin 4 → X) :
    pendDist Ω x 0 = Ω.below.forestDist x ᵥ* kingmanTransition Ω.ℓ := by
  rw [pendDist, cyclePendants_zero]
  rfl

/-- **The forest at the top node of the cycle** is `cycleTop` of the forests that the attached
subnetworks send to it. -/
private theorem forestDist_top_eq_cycleTop (x : Fin 4 → X) :
    Ω.top.forestDist x = cycleTop Ω.γ Ω.size Ω.side₁.nodes.length Ω.side₂.nodes.length
      Ω.edgeLen (Side.topLen Ω.side₁) (Side.topLen Ω.side₂) (pendDist Ω x) := by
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

/-- The forest at the top of an edge above a network is a probability distribution. -/
theorem forestDist_vecMul_sum (M : PNet X) (hM : M.leaves.Nodup) (x : Fin 4 → X) (b : ℝ) :
    ∑ G, (M.forestDist x ᵥ* kingmanTransition b) G = 1 := by
  rw [sum_vecMul_kingmanTransition (fun F hF => by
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
  have hpush : pushRestrict e μ = M.forestDist (x ∘ e) ᵥ* kingmanTransition b := by
    rw [hμ, pushRestrict_vecMul_kingmanTransition e
      (fun F hF => (Net.isGoodForest_of_forestDist_ne_zero M hM x hF).1),
      Net.pushRestrict_forestDist M hM x e]
  have hpair := dist_pair hll hsupp (forestDist_vecMul_sum M hM x b)
  unfold pairSep
  rw [hxe, ← hpush]
  unfold pushRestrict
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

/-- A subnetwork from which at most one lineage is sampled sends it unchanged. -/
theorem pendDist_of_le_one (x : Fin 4 → X) (pos : Fin 4 → ℕ) {h : ℕ} {b : ℝ} {M : PNet X}
    (hM : (cyclePendants Ω).getD h none = some (b, M))
    (hT : (univ.filter fun l => x l ∈ M.taxa) = univ.filter fun l => pos l = h)
    (h1 : #(univ.filter fun l => pos l = h) ≤ 1) :
    pendDist Ω x h = Pi.single (posForest pos h) 1 := by
  rw [pendDist, hM]
  show M.forestDist x ᵥ* kingmanTransition b = _
  rw [Net.forestDist_of_card_le_one M x (hT ▸ h1)]
  have hF : M.sampledForest x = posForest pos h := by
    unfold Net.sampledForest posForest
    rw [hT]
  rw [hF]
  exact single_vecMul_kingmanTransition (isGoodForest_singletons _).1
    ((card_le_card (roots_subset _)).trans (card_image_le.trans h1)) b

/-- A subnetwork from which two lineages `l ≠ l'` are sampled sends them apart with probability
`pairSep`, and coalesced otherwise. -/
theorem pendDist_of_pair (x : Fin 4 → X) (pos : Fin 4 → ℕ) {h : ℕ} {b : ℝ} {M : PNet X}
    (hM : (cyclePendants Ω).getD h none = some (b, M)) (hMnd : M.leaves.Nodup) {l l' : Fin 4}
    (hll : l ≠ l') (hT : (univ.filter fun i => x i ∈ M.taxa) = {l, l'})
    (hpos : (univ.filter fun i => pos i = h) = {l, l'}) :
    pendDist Ω x h = pairSep M b (x l) (x l') • Pi.single (posForest pos h) 1 +
      (1 - pairSep M b (x l) (x l')) •
        Pi.single (insert (univ.filter fun i => pos i = h) (posForest pos h)) 1 := by
  have hP : posForest pos h = apartF l l' := by
    unfold posForest
    rw [hpos]
  rw [hP, hpos, pendDist, hM]
  show M.forestDist x ᵥ* kingmanTransition b = _
  have hsupp : ∀ G, (M.forestDist x ᵥ* kingmanTransition b) G ≠ 0 →
      IsGoodForest G ∧ apartF l l' ⊆ G ∧ lineages G = {l, l'} := fun G hG => by
    have := forestDist_vecMul_supp M hMnd x b hG
    rw [hT] at this
    exact this
  rw [← pairSep_eq M hMnd x hll hT b]
  exact dist_pair hll hsupp (forestDist_vecMul_sum M hMnd x b)

/-- `Snaq.pairCycleCF` without its `let`s. -/
theorem pairCycleCF_def (d : ℕ) (γ : ℝ) (w : ℕ → ℝ) (π : ℕ → ℝ) (pos : Fin 4 → ℕ) :
    pairCycleCF d γ w π pos =
      ∑ M ∈ ((univ.image pos).filter fun i => #(univ.filter fun l => pos l = i) = 2).powerset,
        (∏ i ∈ M, (1 - π i)) *
          (∏ i ∈ ((univ.image pos).filter fun i => #(univ.filter fun l => pos l = i) = 2) \ M,
            π i) *
          if M.Nonempty then
            (if ∃ i ∈ M, (univ.filter fun l => pos l = i) = {0, 1} ∨
              (univ.filter fun l => pos l = i) = {2, 3} then 1 else 0)
          else
            ∑ A ∈ (univ.filter fun l => pos l = 0).powerset,
              γ ^ #A * (1 - γ) ^ #((univ.filter fun l => pos l = 0) \ A) *
                pathCF w (posSplit d pos A 0) (posSplit d pos A 1) (posSplit d pos A 2)
                  (posSplit d pos A 3) := rfl

/-- The shape of the displayed trees of `Ω`: its size, and the edges at the top node. -/
private theorem cycle_shape :
    (Ω.top = N → Ω.size = Ω.side₁.nodes.length + Ω.side₂.nodes.length + 1 ∧
      Side.topLen Ω.side₁ + Side.topLen Ω.side₂ = Ω.edgeLen Ω.side₁.nodes.length) ∧
    (Ω.top ≠ N → Ω.size = Ω.side₁.nodes.length + Ω.side₂.nodes.length + 2 ∧
      Side.topLen Ω.side₁ = Ω.edgeLen Ω.side₁.nodes.length ∧
      Side.topLen Ω.side₂ = Ω.edgeLen (Ω.side₁.nodes.length + 1)) := by
  refine ⟨fun h => ⟨Net.Cycle.size_of_top_eq Ω h, ?_⟩, fun h => ⟨Net.Cycle.size_of_top_ne Ω h, ?_⟩⟩
  · rw [Net.Cycle.edgeLen_length_side₁_of_top_eq Ω h, Net.Cycle.sideEdges_getD_length_side₁,
      Net.Cycle.sideEdges_getD_length_side₁_add_one]
  · rw [Net.Cycle.edgeLen_of_top_ne Ω h, Net.Cycle.edgeLen_of_top_ne Ω h,
      Net.Cycle.sideEdges_getD_length_side₁, Net.Cycle.sideEdges_getD_length_side₁_add_one]
    exact ⟨rfl, rfl⟩

/-- A set of two of the lineages, in increasing order. -/
theorem exists_lt_of_card_eq_two {T : Finset (Fin 4)} (h : #T = 2) :
    ∃ l l', l < l' ∧ T = {l, l'} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h
  rcases lt_or_gt_of_ne hab with h' | h'
  · exact ⟨a, b, h', rfl⟩
  · exact ⟨b, a, h', pair_comm a b⟩

open Classical in
/-- **The expected score at the top node of a cycle, up to two taxa per component.** For four
distinct taxa in the components of `Ω`, at most two per component, the expected score of the forest
at the top node of `Ω`, with the singletons of the lineages of the component of the root added, is
`pairCycleCF`, when the separations `π` are those of the pairs of the attached subnetworks and `π`
is `1` at the position of the component of the root. -/
theorem sum_top_eq_pairCycleCF (hN : N.leaves.Nodup) (x : Fin 4 → X) (pos : Fin 4 → ℕ)
    (hpos : ∀ l, pos l < Ω.size) (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) (π : ℕ → ℝ)
    (hπ : ∀ l l', l < l' → pos l = pos l' → (Ω.top = N ∨ pos l ≠ Ω.side₁.nodes.length + 1) →
      π (pos l) = cyclePairSep Ω (pos l) (x l) (x l'))
    (hπr : Ω.top ≠ N → #(univ.filter fun l => pos l = Ω.side₁.nodes.length + 1) = 2 →
      π (Ω.side₁.nodes.length + 1) = 1) :
    ∑ F, forestUnion (Ω.top.forestDist x)
        (Pi.single (if Ω.top = N then ∅ else posForest pos (Ω.side₁.nodes.length + 1)) 1) F *
        quartetScore F = pairCycleCF Ω.size Ω.γ Ω.edgeLen π pos := by
  rw [pairCycleCF_def]
  set p := Ω.side₁.nodes.length with hp
  set q := Ω.side₂.nodes.length with hq
  set d := Ω.size with hd
  set at_ : ℕ → Finset (Fin 4) := fun i => univ.filter fun l => pos l = i with hat
  set R : Forest := if Ω.top = N then ∅ else posForest pos (p + 1) with hR
  obtain ⟨hsh1, hsh2⟩ := cycle_shape Ω
  have hsize : (Ω.top = N ∧ d = p + q + 1) ∨ (Ω.top ≠ N ∧ d = p + q + 2) := by
    by_cases h : Ω.top = N
    · exact Or.inl ⟨h, (hsh1 h).1⟩
    · exact Or.inr ⟨h, (hsh2 h).1⟩
  have hpq : p + 1 ≤ d - q := by rcases hsize with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hqd : q < d := by omega
  -- the positions read by `cycleTop` are those of the attached subnetworks
  have hread : ∀ h, (h = 0 ∨ (1 ≤ h ∧ h ≤ p) ∨ (d - q ≤ h ∧ h < d)) ↔
      (h < d ∧ (Ω.top = N ∨ h ≠ p + 1)) := by
    intro h
    rcases hsize with ⟨ht, h'⟩ | ⟨ht, h'⟩
    · simp only [ht, true_or, and_true]
      omega
    · simp only [ht, false_or]
      omega
  have hcomp : ∀ l h, x l ∈ Ω.component h ↔ pos l = h := fun l h =>
    ⟨fun hm => by
      by_contra hne
      exact disjoint_left.1 (Net.Cycle.component_disjoint Ω hN hne) (hmem l) hm,
     fun he => he ▸ hmem l⟩
  have hpend : ∀ h, h < d → (Ω.top = N ∨ h ≠ p + 1) →
      ∃ b M, (cyclePendants Ω).getD h none = some (b, M) := by
    intro h hh hr
    rcases (hread h).2 ⟨hh, hr⟩ with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, cyclePendants_zero Ω⟩
    · obtain ⟨i, rfl⟩ : ∃ i, h = i + 1 := ⟨h - 1, by omega⟩
      exact ⟨_, _, cyclePendants_side₁ Ω (by omega)⟩
    · have := cyclePendants_side₂ Ω (i := d - h - 1) (by omega)
      rw [show Ω.size - (d - h - 1 + 1) = h by omega] at this
      exact ⟨_, _, this⟩
  have hTaxa : ∀ h b M, h < d → (cyclePendants Ω).getD h none = some (b, M) →
      (univ.filter fun l => x l ∈ M.taxa) = at_ h := by
    intro h b M hh hM
    have hc := component_eq_cyclePendants Ω hh
    rw [hM] at hc
    ext l
    simp only [mem_filter, mem_univ, true_and, hat]
    rw [← hcomp l h, hc]
    rfl
  -- the inputs: a mixture at the positions of the pairs
  set Q := (univ.image pos).filter fun i => #(at_ i) = 2 with hQ
  set α : ℕ → Forest → ℝ := fun h => Pi.single (posForest pos h) 1 with hα
  set β : ℕ → Forest → ℝ := fun h => Pi.single (insert (at_ h) (posForest pos h)) 1 with hβ
  have hmix : ∀ h, h < d → (Ω.top = N ∨ h ≠ p + 1) →
      pendDist Ω x h = if h ∈ Q then π h • α h + (1 - π h) • β h else α h := by
    intro h hh hr
    obtain ⟨b, M, hM⟩ := hpend h hh hr
    have hT := hTaxa h b M hh hM
    split_ifs with hQh
    · obtain ⟨l, l', hlt, hl⟩ := exists_lt_of_card_eq_two (mem_filter.1 hQh).2
      have hpl : pos l = h := (mem_filter.1 (hl ▸ mem_insert_self l {l'} : l ∈ at_ h)).2
      have hpl' : pos l' = h :=
        (mem_filter.1 (hl ▸ mem_insert_of_mem (mem_singleton_self l') : l' ∈ at_ h)).2
      rw [pendDist_of_pair Ω x pos hM ((cyclePendants_sublist Ω hM).nodup hN) hlt.ne
        (hT.trans hl) hl]
      have hπh : π h = pairSep M b (x l) (x l') := by
        rw [← hpl, hπ l l' hlt (hpl.trans hpl'.symm) (hpl ▸ hr), hpl]
        unfold cyclePairSep
        rw [hM]
      rw [hπh]
    · have h1 : #(at_ h) ≤ 1 := by
        have : #(at_ h) ≤ 2 := htwo h
        by_contra hc
        apply hQh
        refine mem_filter.2 ⟨?_, by omega⟩
        obtain ⟨l, hl⟩ := card_pos.1 (by omega : 0 < #(at_ h))
        exact mem_image.2 ⟨l, mem_univ _, (mem_filter.1 hl).2⟩
      exact pendDist_of_le_one Ω x pos hM hT h1
  -- the expected score, an affine function of the inputs
  set Φ : (ℕ → Forest → ℝ) → ℝ := fun ν => ∑ G, forestUnion
    (cycleTop Ω.γ d p q Ω.edgeLen (Side.topLen Ω.side₁) (Side.topLen Ω.side₂) ν) (Pi.single R 1) G *
      quartetScore G with hΦdef
  have hΦ : ∀ ν h c X Y, Φ (Function.update ν h (c • X + (1 - c) • Y)) =
      c * Φ (Function.update ν h X) + (1 - c) * Φ (Function.update ν h Y) := by
    intro ν h c X Y
    simp only [hΦdef, cycleTop_affine _ _ _ _ _ _ _ ν hpq hqd, forestUnion_add_left,
      forestUnion_smul_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [forestDist_top_eq_cycleTop, cycleTop_congr _ _ _ _ _ _ _ hqd
    (hmix 0 (by omega) (Or.inr (by omega)))
    (fun i h1 h2 => hmix i (by omega) (Or.inr (by omega)))
    (fun i h1 h2 => hmix i h2 ((hread i).1 (Or.inr (Or.inr ⟨h1, h2⟩))).2)]
  show Φ _ = _
  rw [expand_affine Φ hΦ Q π β α]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hMQ : M ⊆ Q := mem_powerset.1 hM
  by_cases hr : Ω.top ≠ N ∧ p + 1 ∈ M
  · -- the pair of the component of the root: its weight vanishes
    have hπ1 : π (p + 1) = 1 := hπr hr.1 (mem_filter.1 (hMQ hr.2)).2
    rw [prod_eq_zero (f := fun i => 1 - π i) hr.2 (by simp [hπ1])]
    simp only [zero_mul]
  congr 1
  have hMread : ∀ i ∈ M, i < d ∧ (Ω.top = N ∨ i ≠ p + 1) := by
    intro i hi
    obtain ⟨l, -, hl⟩ := mem_image.1 (mem_filter.1 (hMQ hi)).1
    refine ⟨hl ▸ hpos l, ?_⟩
    by_contra hc
    obtain ⟨h1, h2⟩ := not_or.1 hc
    exact hr ⟨h1, (not_not.1 h2) ▸ hi⟩
  by_cases hMn : M.Nonempty
  · -- coalesced pairs decide the split
    rw [ite_eq_left hMn]
    have hfun : (fun h => if h ∈ M then β h else α h) = fun h =>
        Pi.single (if h ∈ M then insert (at_ h) (posForest pos h) else posForest pos h) 1 := by
      funext h
      split_ifs <;> rfl
    show Φ _ = _
    rw [hΦdef]
    dsimp only
    rw [hfun]
    have hlin : ∀ h, lineages (if h ∈ M then insert (at_ h) (posForest pos h)
        else posForest pos h) = at_ h := by
      intro h
      split_ifs
      · rw [lineages_insert, posForest, lineages_image_singleton, union_self]
      · rw [posForest, lineages_image_singleton]
    have hdis : ∀ h h', h ≠ h' → Disjoint (at_ h) (at_ h') := fun h h' hne =>
      disjoint_filter.2 fun l _ h1 h2 => hne (h1.symm.trans h2)
    refine sum_cycleTop_clusters _ _ _ _ _ _ _ _ R hpq hqd (fun h => ?_) (fun h h' hne => ?_)
      ?_ ?_ hMn (fun i hi => ⟨?_, (mem_filter.1 (hMQ hi)).2⟩)
      (fun i hi => (hread i).2 (hMread i hi))
    · split_ifs with hh
      · obtain ⟨l, l', hlt, hl⟩ := exists_lt_of_card_eq_two (mem_filter.1 (hMQ hh)).2
        have hP : posForest pos h = singletonsOf {l, l'} := by unfold posForest; rw [← hl]
        rw [hP, hl]
        exact (isGoodForest_insert_pair hlt.ne).1
      · exact isGoodForest_singletons _
    · rw [hlin, hlin]
      exact hdis h h' hne
    · rw [hR]
      split_ifs
      · exact isGoodForest_empty
      · exact isGoodForest_singletons _
    · rw [hR]
      split_ifs with ht
      · rw [lineages_empty]
        exact disjoint_empty_right _
      · rw [posForest, lineages_image_singleton]
        unfold readForest
        rw [lineages_union, lineages_union, lineages_biUnion, lineages_biUnion, hlin,
          disjoint_union_left, disjoint_union_left, Finset.disjoint_sup_left,
          Finset.disjoint_sup_left]
        refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, hdis _ _ (by omega)⟩
        · rw [hlin]
          exact hdis _ _ (by simp at hi; omega)
        · rw [hlin]
          exact hdis _ _ (by simp at hi; rcases hsize with ⟨h1, -⟩ | ⟨-, h2⟩
                             · exact absurd h1 ht
                             · omega)
    · split_ifs
      exact mem_insert_self _ _
  · -- the lineages apart: the displayed trees
    rw [ite_eq_right hMn]
    have hM0 : M = ∅ := not_nonempty_iff_eq_empty.1 hMn
    subst hM0
    show Φ _ = _
    rw [hΦdef]
    dsimp only
    simp only [notMem_empty, ite_false]
    rw [cycleTop_posForest _ _ _ _ _ _ _ pos hpos hpq hqd, sum_forestUnion_single]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← sum_forestUnion_single]
    congr 2
    have hle : ∀ l, posSplit d pos A l ≤ d := fun l => by
      unfold posSplit
      split_ifs
      · exact le_rfl
      · exact (hpos l).le
    have htwo' : ∀ h, #(univ.filter fun l => posSplit d pos A l = h) ≤ 2 := by
      intro h
      by_cases hh : h = d
      · refine (card_le_card fun l hl => ?_).trans (htwo 0)
        have hl' : posSplit d pos A l = d := (mem_filter.1 hl).2.trans hh
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        unfold posSplit at hl'
        by_cases h' : l ∈ (univ.filter fun l => pos l = 0) \ A
        · exact (mem_filter.1 (mem_sdiff.1 h').1).2
        · rw [ite_eq_right h'] at hl'
          exact absurd hl' (hpos l).ne
      · refine (card_le_card fun l hl => ?_).trans (htwo h)
        have hl' : posSplit d pos A l = h := (mem_filter.1 hl).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        unfold posSplit at hl'
        by_cases h' : l ∈ (univ.filter fun l => pos l = 0) \ A
        · rw [ite_eq_left h'] at hl'
          exact absurd hl'.symm hh
        · rwa [ite_eq_right h'] at hl'
    rcases hsize with ⟨ht, h'⟩ | ⟨ht, h'⟩
    · have := top_score d p q false (by simp; exact h') Ω.edgeLen (Side.topLen Ω.side₁)
        (Side.topLen Ω.side₂) (by simp; exact (hsh1 ht).2) (posSplit d pos A) hle htwo'
      rw [hR, ite_eq_left ht]
      simpa using this
    · have := top_score d p q true (by simp; exact h') Ω.edgeLen (Side.topLen Ω.side₁)
        (Side.topLen Ω.side₂) (by simp; exact (hsh2 ht).2) (posSplit d pos A) hle htwo'
      rw [hR, ite_eq_right ht]
      simp only [ite_true] at this
      rw [posForest_posSplit A (by omega) (by omega)] at this
      exact this

end Snaq
