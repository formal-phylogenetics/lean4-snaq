module

public import Snaq.Identifiability.GoodTriangle
public import Phylogenetics.NMSC.Level1.MetricCycle.Basic
public import Snaq.Components.Cover

/-! # Cycles of type 1 relative to four taxa: transformed lengths on a cycle of any size

S1 Text, §1.2 replaces each hybridization "of type 1" of a 4-taxon network by an edge of a
transformed length: the quartet CFs of Networks 1, 2 and 4 are those of a quartet tree whose
internal edge is lengthened by `t̃₁` (`Snaq.subnetwork1`, `Snaq.subnetwork2`,
`Snaq.subnetwork4`). In a network with more taxa, a cycle `Ω` whose components hold four taxa, at
most two per component and not one per component, is of type 1 relative to them: its quartet CFs
are `Snaq.pairCycleCF` (`Snaq.quartetCF_eq_pairCycleCF`), and the two CFs of the splits that
separate a pair of taxa of one component are both `E / 3`, so that the CFs are those of a quartet
tree with `e^{-t} = E`. The empty components of `Ω` only lengthen the paths between the others.

With `π` the separations of the pairs (their transformed lengths `e^{-t₁}`), `γ` the inheritance
probability and `w` the edge lengths of `Ω`, and the pair `{a, b}` at the position `i`:

* the pair below the hybrid node (Subnetwork 1; `i = 0`, the two other taxa at `j ≠ m`):
  `E = π₀ (γ² e^{-w(0, j ∧ m)} + γ(1 - γ)(3 - e^{-w(j ∧ m, j ∨ m)}) + (1 - γ)² e^{-w(j ∨ m, d)})`
  (`Snaq.pairCycleCF_hybridPair`);
* one other taxon below the hybrid node (Subnetwork 2; the fourth taxon at `m`):
  `E = πᵢ (γ e^{-w(i ∧ m, i)} + (1 - γ) e^{-w(i, i ∨ m)})` (`Snaq.pairCycleCF_hybridSingle`);
* no taxon below the hybrid node: the hybrid edges carry no lineage and the cycle is the path
  `1 — ⋯ — d - 1`, a tree (`Snaq.pairCycleCF_noHybrid`);
* a second pair `{c, e}` at `j` (Subnetwork 4 if one of the pairs is below the hybrid node,
  `E = π₀ πⱼ (γ² e^{-w(0, j)} + 2γ(1 - γ) + (1 - γ)² e^{-w(j, d)})`,
  `Snaq.pairCycleCF_twoPairs_hybrid`;
  a tree otherwise, `E = πᵢ πⱼ e^{-w(i ∧ j, i ∨ j)}`, `Snaq.pairCycleCF_twoPairs_noHybrid`).

Here `w(a, b) = Phylogenetics.pathLen w a b` is the length of the path of the cycle between the
positions `a ≤ b`, and the positions of the lineages `a, c, b, e` are the arguments of
`Snaq.pairCycleCF`: `pairCycleCF ![i, j, i, m]` is `CF(ac|be)`.

`Snaq.cycle_typeOne` applies these to a cycle of a network through
`Snaq.quartetCF_eq_pairCycleCF`. `Snaq.tree_typeZero` is the case of a tree node above a pair:
the subnetworks below it are replaced by cherries with the transformed lengths of their pairs, and
the CFs are those of a quartet tree. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real Matrix

universe u

local notation "PNet" => Phylogenetics.Net
local notation "Forest" => Finset (Finset (Fin 4))

/-- The number of the four lineages at the position `r`. -/
theorem card_filter_vec (a b c e r : ℕ) :
    #(univ.filter fun l => (![a, b, c, e] : Fin 4 → ℕ) l = r) =
      (if a = r then 1 else 0) + (if b = r then 1 else 0) + (if c = r then 1 else 0) +
        (if e = r then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  rfl

/-- With a pair at `i` and two single lineages at `j ≠ m`, the positions that hold two lineages
are `{i}`. -/
theorem pairs_one {i j m : ℕ} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    ((univ.image (![i, j, i, m] : Fin 4 → ℕ)).filter fun r =>
      #(univ.filter fun l => (![i, j, i, m] : Fin 4 → ℕ) l = r) = 2) = {i} := by
  ext r
  simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton, card_filter_vec]
  constructor
  · rintro ⟨-, h⟩
    by_contra hr
    split_ifs at h <;> omega
  · rintro rfl
    refine ⟨⟨0, rfl⟩, ?_⟩
    split_ifs <;> omega

/-- With two pairs at `i ≠ j`, the positions that hold two lineages are `{i, j}`. -/
theorem pairs_two {i j : ℕ} (hij : i ≠ j) :
    ((univ.image (![i, j, i, j] : Fin 4 → ℕ)).filter fun r =>
      #(univ.filter fun l => (![i, j, i, j] : Fin 4 → ℕ) l = r) = 2) = {i, j} := by
  ext r
  simp only [mem_filter, mem_image, mem_univ, true_and, mem_insert, mem_singleton,
    card_filter_vec]
  constructor
  · rintro ⟨-, h⟩
    by_contra hr
    push Not at hr
    split_ifs at h <;> omega
  · rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, by split_ifs <;> omega⟩
    · exact ⟨⟨1, rfl⟩, by split_ifs <;> omega⟩

/-- The lineages `0` and `2` at one position do not decide the split `01|23`. -/
theorem not_pairMajor_one {i j m : ℕ} (hij : i ≠ j) (him : i ≠ m) :
    ¬ PairMajor ![i, j, i, m] i := by
  have h : (univ.filter fun l => (![i, j, i, m] : Fin 4 → ℕ) l = i) = {0, 2} := by
    ext l
    fin_cases l <;> simp [Ne.symm hij, Ne.symm him]
  unfold PairMajor
  rw [h]
  decide

/-- The lineages `0, 2` and `1, 3` at two positions do not decide the split `01|23`. -/
theorem not_pairMajor_two {i j : ℕ} (hij : i ≠ j) :
    ¬ (PairMajor ![i, j, i, j] i ∨ PairMajor ![i, j, i, j] j) := by
  have hi : (univ.filter fun l => (![i, j, i, j] : Fin 4 → ℕ) l = i) = {0, 2} := by
    ext l
    fin_cases l <;> simp [Ne.symm hij]
  have hj : (univ.filter fun l => (![i, j, i, j] : Fin 4 → ℕ) l = j) = {1, 3} := by
    ext l
    fin_cases l <;> simp [hij]
  unfold PairMajor
  rw [hi, hj]
  decide

/-- Evaluates the positions `posSplit` of explicit lineages. -/
macro "pos_eval" h:term : tactic => `(tactic|
  simp (config := {decide := true}) only [posSplit, $h:term, mem_sdiff, mem_insert, mem_singleton,
    ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, add_zero,
    mul_one, one_mul])

section Formulas

variable (d : ℕ) (γ : ℝ) (w p : ℕ → ℝ)

/-- **Subnetwork 1 on a cycle** (`snaq:sub1`; S1 Text, §1.2, Subnetwork 1 used inside a larger
network): the pair `{a, b}` below the hybrid node, the two other taxa at the
positions `j ≠ m`. The CF of a split that separates `a` and `b` is `E / 3`. -/
theorem pairCycleCF_hybridPair {j m : ℕ} (hj : 0 < j) (hm : 0 < m) (hjm : j ≠ m) (hjd : j < d)
    (hmd : m < d) :
    pairCycleCF d γ w p ![0, j, 0, m] = 1 / 3 * (p 0 * (γ ^ 2 * exp (-pathLen w 0 (min j m)) +
      γ * (1 - γ) * (3 - exp (-pathLen w (min j m) (max j m))) +
        (1 - γ) ^ 2 * exp (-pathLen w (max j m) d))) := by
  have hH : (univ.filter fun l => (![0, j, 0, m] : Fin 4 → ℕ) l = 0) = {0, 2} := by
    ext l
    fin_cases l <;> simp <;> omega
  rw [pairCycleCF_of_pairs_eq_singleton 0 (pairs_one (by omega) (by omega) hjm),
    ite_eq_right (not_pairMajor_one (by omega) (by omega)), hybridSum_pair 0 2 (by decide) hH]
  pos_eval hH
  rw [mb_pathCF_eq w 0 j 0 m 0 (min j m) (by omega) (by omega),
    ite_eq_right (by omega), mb_pathCF_eq w d j d m (max j m) d (by omega) (by omega),
    ite_eq_right (by omega)]
  rcases Nat.lt_or_gt_of_ne hjm with h | h
  · rw [mb_pathCF_eq w 0 j d m j m (by omega) (by omega), ite_eq_left (by omega),
      mb_pathCF_eq w d j 0 m j m (by omega) (by omega), ite_eq_right (by omega),
      min_eq_left h.le, max_eq_right h.le]
    ring
  · rw [mb_pathCF_eq w 0 j d m m j (by omega) (by omega), ite_eq_right (by omega),
      mb_pathCF_eq w d j 0 m m j (by omega) (by omega), ite_eq_left (by omega),
      min_eq_right h.le, max_eq_left h.le]
    ring

/-- **Subnetwork 2 on a cycle** (`snaq:sub2`; S1 Text, §1.2, Subnetwork 2 used inside a larger
network): the pair `{a, b}` at the position `i ≠ 0`, the taxon `c` below the
hybrid node, the taxon `e` at `m ≠ 0, i`. The CF of the split `ac|be` is `E / 3`. -/
theorem pairCycleCF_hybridSingle {i m : ℕ} (hi : 0 < i) (hm : 0 < m) (him : i ≠ m) (hid : i < d)
    (hmd : m < d) :
    pairCycleCF d γ w p ![i, 0, i, m] = 1 / 3 * (p i * (γ * exp (-pathLen w (min i m) i) +
      (1 - γ) * exp (-pathLen w i (max i m)))) := by
  have hH : (univ.filter fun l => (![i, 0, i, m] : Fin 4 → ℕ) l = 0) = {1} := by
    ext l
    fin_cases l <;> simp <;> omega
  rw [pairCycleCF_of_pairs_eq_singleton i (pairs_one (by omega) him (by omega)),
    ite_eq_right (not_pairMajor_one (by omega) him), hybridSum_single 1 hH]
  pos_eval hH
  rw [mb_pathCF_eq w i 0 i m (min i m) i (by omega) (by omega), ite_eq_right (by omega),
    mb_pathCF_eq w i d i m i (max i m) (by omega) (by omega), ite_eq_right (by omega)]
  ring

/-- **Subnetwork 2 on a cycle** (`snaq:sub2`), the other split that separates the pair: `CF(ae|bc)`
with `c` below the hybrid node is `E / 3` as well. -/
theorem pairCycleCF_hybridSingle' {i m : ℕ} (hi : 0 < i) (hm : 0 < m) (him : i ≠ m) (hid : i < d)
    (hmd : m < d) :
    pairCycleCF d γ w p ![i, m, i, 0] = 1 / 3 * (p i * (γ * exp (-pathLen w (min i m) i) +
      (1 - γ) * exp (-pathLen w i (max i m)))) := by
  have hH : (univ.filter fun l => (![i, m, i, 0] : Fin 4 → ℕ) l = 0) = {3} := by
    ext l
    fin_cases l <;> simp <;> omega
  rw [pairCycleCF_of_pairs_eq_singleton i (pairs_one him (by omega) (by omega)),
    ite_eq_right (not_pairMajor_one him (by omega)), hybridSum_single 3 hH]
  pos_eval hH
  rw [mb_pathCF_eq w i m i 0 (min i m) i (by omega) (by omega), ite_eq_right (by omega),
    mb_pathCF_eq w i m i d i (max i m) (by omega) (by omega), ite_eq_right (by omega)]
  ring

/-- **No taxon below the hybrid node**: the hybrid edges carry no lineage, and the CF of a split
that separates the pair `{a, b}` at `i` is that of the quartet tree on the path of the cycle,
scaled by the separation of the pair. -/
theorem pairCycleCF_noHybrid {i j m : ℕ} (hi : 0 < i) (hj : 0 < j) (hm : 0 < m) (hij : i ≠ j)
    (him : i ≠ m) (hjm : j ≠ m) :
    pairCycleCF d γ w p ![i, j, i, m] = p i * pathCF w i j i m ∧
      pairCycleCF d γ w p ![i, m, i, j] = p i * pathCF w i j i m := by
  have hH : ∀ j m : ℕ, 0 < j → 0 < m →
      (univ.filter fun l => (![i, j, i, m] : Fin 4 → ℕ) l = 0) = ∅ := fun j m hj hm => by
    ext l
    fin_cases l <;> simp <;> omega
  constructor
  · rw [pairCycleCF_of_pairs_eq_singleton i (pairs_one hij him hjm),
      ite_eq_right (not_pairMajor_one hij him), hybridSum_empty (hH j m hj hm)]
    pos_eval hH j m hj hm
  · rw [pairCycleCF_of_pairs_eq_singleton i (pairs_one him hij (Ne.symm hjm)),
      ite_eq_right (not_pairMajor_one him hij), hybridSum_empty (hH m j hm hj)]
    pos_eval hH m j hm hj
    rw [pathCF_swap_pairs w i j i m]

/-- **Subnetwork 4 on a cycle** (`snaq:sub4`; S1 Text, §1.2, Subnetwork 4 used inside a larger
network): the pair `{a, b}` below the hybrid node and the pair `{c, e}` at
`j ≠ 0`. The CF of a split that separates the pairs' taxa is `E / 3`. -/
theorem pairCycleCF_twoPairs_hybrid {j : ℕ} (hj : 0 < j) (hjd : j < d) :
    pairCycleCF d γ w p ![0, j, 0, j] = 1 / 3 * (p 0 * p j * (γ ^ 2 * exp (-pathLen w 0 j) +
      2 * γ * (1 - γ) + (1 - γ) ^ 2 * exp (-pathLen w j d))) := by
  have hH : (univ.filter fun l => (![0, j, 0, j] : Fin 4 → ℕ) l = 0) = {0, 2} := by
    ext l
    fin_cases l <;> simp <;> omega
  have hmaj := not_pairMajor_two (i := 0) (j := j) (by omega)
  rw [pairCycleCF_of_pairs_eq_pair 0 j (by omega) (pairs_two (by omega)), ite_eq_right hmaj,
    ite_eq_right (fun h => hmaj (Or.inl h)), ite_eq_right (fun h => hmaj (Or.inr h)),
    hybridSum_pair 0 2 (by decide) hH]
  pos_eval hH
  rw [mb_pathCF_eq w 0 j 0 j 0 j (by omega) (by omega), ite_eq_right (by omega),
    mb_pathCF_eq w 0 j d j j j (by omega) (by omega), ite_eq_right (by omega),
    mb_pathCF_eq w d j 0 j j j (by omega) (by omega), ite_eq_right (by omega),
    mb_pathCF_eq w d j d j j d (by omega) (by omega), ite_eq_right (by omega), pathLen_self,
    neg_zero, exp_zero]
  ring

/-- **Subnetwork 4 on a cycle** (`snaq:sub4`), with the pair `{c, e}` below the hybrid node. -/
theorem pairCycleCF_twoPairs_hybrid' {i : ℕ} (hi : 0 < i) (hid : i < d) :
    pairCycleCF d γ w p ![i, 0, i, 0] = 1 / 3 * (p i * p 0 * (γ ^ 2 * exp (-pathLen w 0 i) +
      2 * γ * (1 - γ) + (1 - γ) ^ 2 * exp (-pathLen w i d))) := by
  have hH : (univ.filter fun l => (![i, 0, i, 0] : Fin 4 → ℕ) l = 0) = {1, 3} := by
    ext l
    fin_cases l <;> simp <;> omega
  have hmaj := not_pairMajor_two (i := i) (j := 0) (by omega)
  rw [pairCycleCF_of_pairs_eq_pair i 0 (by omega) (pairs_two (by omega)), ite_eq_right hmaj,
    ite_eq_right (fun h => hmaj (Or.inl h)), ite_eq_right (fun h => hmaj (Or.inr h)),
    hybridSum_pair 1 3 (by decide) hH]
  pos_eval hH
  rw [mb_pathCF_eq w i 0 i 0 0 i (by omega) (by omega), ite_eq_right (by omega),
    mb_pathCF_eq w i 0 i d i i (by omega) (by omega), ite_eq_right (by omega),
    mb_pathCF_eq w i d i 0 i i (by omega) (by omega), ite_eq_right (by omega),
    mb_pathCF_eq w i d i d i d (by omega) (by omega), ite_eq_right (by omega), pathLen_self,
    neg_zero, exp_zero]
  ring

/-- **Two pairs, no taxon below the hybrid node**: the cycle is a path, and the CF of a split that
separates the pairs' taxa is `E / 3` with `E` the product of the separations of the pairs and of
`e^{-w}` along the path between them. -/
theorem pairCycleCF_twoPairs_noHybrid {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j) :
    pairCycleCF d γ w p ![i, j, i, j] =
      1 / 3 * (p i * p j * exp (-pathLen w (min i j) (max i j))) := by
  have hH : (univ.filter fun l => (![i, j, i, j] : Fin 4 → ℕ) l = 0) = ∅ := by
    ext l
    fin_cases l <;> simp <;> omega
  have hmaj := not_pairMajor_two hij
  rw [pairCycleCF_of_pairs_eq_pair i j hij (pairs_two hij), ite_eq_right hmaj,
    ite_eq_right (fun h => hmaj (Or.inl h)), ite_eq_right (fun h => hmaj (Or.inr h)),
    hybridSum_empty hH]
  pos_eval hH
  rw [mb_pathCF_eq w i j i j (min i j) (max i j) (by omega) (by omega), ite_eq_right (by omega)]
  ring

end Formulas

/-! ### A cycle of type 1 relative to four taxa -/

section Cycle

variable {X : Type u} [DecidableEq X]

/-- The separation of two taxa of a subnetwork does not depend on their order. -/
theorem pairSep_swap (M : PNet X) (hM : M.leaves.Nodup) (x : Fin 4 → X) {l l' : Fin 4}
    (hll : l ≠ l') (hT : (univ.filter fun i => x i ∈ M.taxa) = {l, l'}) (b : ℝ) :
    pairSep M b (x l) (x l') = pairSep M b (x l') (x l) := by
  rw [← pairSep_eq M hM x hll hT b, ← pairSep_eq M hM x hll.symm (by rw [hT, pair_comm]) b]
  simp only [apartF, pair_comm]

/-- **A cycle of type 1 relative to four taxa** (S1 Text, §1.2, on a cycle of any size): if the
taxa `y 0, y 1` are in one component of the cycle `Ω` and `y 2, y 3` in other components, at most
two taxa per component, the two splits that separate `y 0` and `y 1` have the same CF. Both are
`E / 3`, with `E` the transformed length of the cycle (`Snaq.pairCycleCF_hybridPair`,
`Snaq.pairCycleCF_hybridSingle`, `Snaq.pairCycleCF_noHybrid`, `Snaq.pairCycleCF_twoPairs_hybrid`,
`Snaq.pairCycleCF_twoPairs_noHybrid`): the CFs are those of the network with the cycle replaced
by an edge. The pair `y 2, y 3`, if it shares a component, is in a subnetwork attached to `Ω`. -/
theorem cycle_typeOne (N : PNet X) (hN : N.leaves.Nodup) (Ω : N.Cycle) (y : Fin 4 → X)
    (hy : Function.Injective y) (P : Fin 4 → ℕ) (hP : ∀ l, P l < Ω.size)
    (hmem : ∀ l, y l ∈ Ω.component (P l)) (h01 : P 1 = P 0) (h02 : P 2 ≠ P 0) (h03 : P 3 ≠ P 0)
    (hpend : P 2 = P 3 → Ω.top = N ∨ P 2 ≠ Ω.side₁.nodes.length + 1) :
    N.quartetCF (y 0) (y 2) (y 1) (y 3) = N.quartetCF (y 0) (y 3) (y 1) (y 2) := by
  have hP' : P = ![P 0, P 0, P 2, P 3] := by
    funext l
    fin_cases l <;> simp [h01]
  generalize P 0 = i at *
  generalize P 2 = j at *
  generalize P 3 = m at *
  subst hP'
  have hi : i < Ω.size := by simpa using hP 0
  have hj : j < Ω.size := by simpa using hP 2
  have hm : m < Ω.size := by simpa using hP 3
  have hm0 : y 0 ∈ Ω.component i := by simpa using hmem 0
  have hm1 : y 1 ∈ Ω.component i := by simpa using hmem 1
  have hm2 : y 2 ∈ Ω.component j := by simpa using hmem 2
  have hm3 : y 3 ∈ Ω.component m := by simpa using hmem 3
  -- the separations of the pairs
  set sp : ℕ → ℝ := fun r => if r = i then cyclePairSep Ω i (y 0) (y 1) else
    cyclePairSep Ω r (y 2) (y 3) with hsp
  have hsym : j = m → cyclePairSep Ω j (y 3) (y 2) = cyclePairSep Ω j (y 2) (y 3) := by
    intro hjm
    obtain ⟨b, M, hM⟩ := exists_cyclePendants Ω hj (by simpa [hjm] using hpend)
    have hc := component_eq_of_cyclePendants Ω hj hM
    have hMnd : M.leaves.Nodup := (cyclePendants_sublist Ω hM).nodup hN
    have hT : (univ.filter fun l => y l ∈ M.taxa) = {2, 3} := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [← hc]
      constructor
      · intro hl
        fin_cases l
        · exact absurd hl (disjoint_left.1 (Net.Cycle.component_disjoint Ω hN (Ne.symm h02)) hm0)
        · exact absurd hl (disjoint_left.1 (Net.Cycle.component_disjoint Ω hN (Ne.symm h02)) hm1)
        · simp
        · simp
      · rintro (rfl | rfl)
        · exact hm2
        · exact hjm ▸ hm3
    unfold cyclePairSep
    rw [hM]
    exact (pairSep_swap M hMnd y (by decide) hT b).symm
  -- the two splits through `Snaq.quartetCF_eq_pairCycleCF`
  have hy1 : Function.Injective ![y 0, y 2, y 1, y 3] := by
    have : ![y 0, y 2, y 1, y 3] = y ∘ (![0, 2, 1, 3] : Fin 4 → Fin 4) := by
      funext l
      fin_cases l <;> rfl
    rw [this]
    exact hy.comp (by decide)
  have hy2 : Function.Injective ![y 0, y 3, y 1, y 2] := by
    have : ![y 0, y 3, y 1, y 2] = y ∘ (![0, 3, 1, 2] : Fin 4 → Fin 4) := by
      funext l
      fin_cases l <;> rfl
    rw [this]
    exact hy.comp (by decide)
  have e1 := quartetCF_eq_pairCycleCF N hN Ω ![y 0, y 2, y 1, y 3] hy1 ![i, j, i, m]
    (fun l => by fin_cases l <;> simpa) (fun l => by fin_cases l <;> simpa)
    (fun r => by rw [card_filter_vec]; split_ifs <;> omega) sp (fun l l' hll hpp => by
      fin_cases l <;> fin_cases l' <;> simp at hll hpp ⊢ <;> first
        | omega
        | (simp [hsp]; done)
        | (subst hpp; simp [hsp, h02]))
  have e2 := quartetCF_eq_pairCycleCF N hN Ω ![y 0, y 3, y 1, y 2] hy2 ![i, m, i, j]
    (fun l => by fin_cases l <;> simpa) (fun l => by fin_cases l <;> simpa)
    (fun r => by rw [card_filter_vec]; split_ifs <;> omega) sp (fun l l' hll hpp => by
      fin_cases l <;> fin_cases l' <;> simp at hll hpp ⊢ <;> first
        | omega
        | (simp [hsp]; done)
        | (subst hpp; simp [hsp, h02, hsym rfl]))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e1 e2
  rw [e1, e2]
  -- the transformed lengths
  by_cases hjm : j = m
  · -- two pairs: a 2-cycle relative to the four taxa (Subnetwork 4) or a path
    subst hjm
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      rw [pairCycleCF_twoPairs_hybrid _ _ _ _ (by omega) hj]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      rw [pairCycleCF_twoPairs_hybrid' _ _ _ _ hi0 hi]
    rw [pairCycleCF_twoPairs_noHybrid _ _ _ _ hi0 hj0 (Ne.symm h02)]
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0
    rw [pairCycleCF_hybridPair _ _ _ _ (by omega) (by omega) hjm hj hm,
      pairCycleCF_hybridPair _ _ _ _ (by omega) (by omega) (Ne.symm hjm) hm hj, min_comm m j,
      max_comm m j]
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    rw [pairCycleCF_hybridSingle _ _ _ _ hi0 (by omega) (by omega) hi hm,
      pairCycleCF_hybridSingle' _ _ _ _ hi0 (by omega) (by omega) hi hm]
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    rw [pairCycleCF_hybridSingle' _ _ _ _ hi0 hj0 (by omega) hi hj,
      pairCycleCF_hybridSingle _ _ _ _ hi0 hj0 (by omega) hi hj]
  rw [(pairCycleCF_noHybrid _ _ _ _ hi0 hj0 hm0 (by omega) (by omega) hjm).1,
    (pairCycleCF_noHybrid _ _ _ _ hi0 hj0 hm0 (by omega) (by omega) hjm).2]

end Cycle

/-! ### A tree node above a pair: the quartet tree -/

section Tree

variable {X : Type u} [DecidableEq X]

/-- The expected value of a function of a forest with a point mass. -/
theorem sum_smul_single (c : ℝ) (F : Forest) (φ : Forest → ℝ) :
    ∑ G, (c • Pi.single F (1 : ℝ)) G * φ G = c * φ F := by
  simp [Pi.single_apply]

/-- The expected value of a function of the union of two independent two-point forests. -/
theorem sum_union_two_point (a c : ℝ) (A B C D : Forest) (φ : Forest → ℝ) :
    ∑ G, forestUnion (a • Pi.single A 1 + (1 - a) • Pi.single B 1)
        (c • Pi.single C 1 + (1 - c) • Pi.single D 1) G * φ G =
      a * c * φ (A ∪ C) + a * (1 - c) * φ (A ∪ D) + (1 - a) * c * φ (B ∪ C) +
        (1 - a) * (1 - c) * φ (B ∪ D) := by
  simp only [forestUnion_add_left, forestUnion_smul_left, forestUnion_add_right,
    forestUnion_smul_right, forestUnion_single_single, smul_add, smul_smul]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, sum_smul_single]
  ring

/-- The forest at the top of the pendant edge of a subnetwork from which exactly one of the four
lineages is sampled. -/
theorem forestDist_vecMul_single (M : PNet X) (x : Fin 4 → X) {k : Fin 4}
    (hT : (univ.filter fun i => x i ∈ M.taxa) = {k}) (b : ℝ) :
    M.forestDist x ᵥ* kingmanTransition b = Pi.single {{k}} 1 := by
  have h1 : #(univ.filter fun i => x i ∈ M.taxa) ≤ 1 := by rw [hT, card_singleton]
  rw [Net.forestDist_of_card_le_one M x h1]
  have hF : M.sampledForest x = {{k}} := by
    unfold Net.sampledForest
    rw [hT, image_singleton]
  have hk : ({{k}} : Forest) = ({k} : Finset (Fin 4)).image fun i => {i} := by
    rw [image_singleton]
  rw [hF, hk]
  exact single_vecMul_kingmanTransition (isForest_image_singleton {k})
    (by rw [roots_image_singleton, image_singleton, card_singleton]) b

/-- The forest at the top of the pendant edge of a subnetwork from which exactly two lineages
are sampled: apart with probability `pairSep`, coalesced otherwise. -/
theorem forestDist_vecMul_pair (M : PNet X) (hM : M.leaves.Nodup) (x : Fin 4 → X) {l l' : Fin 4}
    (hll : l ≠ l') (hT : (univ.filter fun i => x i ∈ M.taxa) = {l, l'}) (b : ℝ) :
    M.forestDist x ᵥ* kingmanTransition b =
      pairSep M b (x l) (x l') • Pi.single (apartF l l') 1 +
        (1 - pairSep M b (x l) (x l')) • Pi.single (mergedF l l') 1 := by
  have hsupp : ∀ G, (M.forestDist x ᵥ* kingmanTransition b) G ≠ 0 →
      IsGoodForest G ∧ apartF l l' ⊆ G ∧ lineages G = {l, l'} := fun G hG => by
    have := forestDist_vecMul_supp M hM x b hG
    rw [hT] at this
    exact this
  rw [← pairSep_eq M hM x hll hT b]
  exact dist_pair hll hsupp (forestDist_vecMul_sum M hM x b)

/-- **A tree node above a pair: the quartet tree** (S1 Text, §1.3, `h = 0`). Let `C` be a
subnetwork of `N` that joins two subnetworks `M` (edge `b`) and `M'` (edge `b'`), with the taxa
`y 0, y 1` in `M` and `y 2` (and `y 3`, or `y 3` outside `C`) in `M'`. The subnetworks are
replaced by cherries with the transformed lengths of their pairs (`Snaq.forestDist_vecMul_pair`):
the CFs of the two splits that separate `y 0` and `y 1` are both `E / 3`, with
`E = pairSep M b (y 0) (y 1)`, times `pairSep M' b' (y 2) (y 3)` if `y 3` is in `M'`, so that the
CFs are those of a quartet tree with `e^{-t} = E`. -/
theorem tree_typeZero (N : PNet X) (hN : N.leaves.Nodup) {C M M' : PNet X} {b b' : ℝ}
    (hC : C ∈ N.subnets) (hM : M ∈ N.subnets) (hM' : M' ∈ N.subnets)
    (hCfd : ∀ s : Fin 4 → X, C.forestDist s =
      forestUnion (M.forestDist s ᵥ* kingmanTransition b) (M'.forestDist s ᵥ* kingmanTransition b'))
    (hCt : ∀ z, z ∈ M.taxa ∨ z ∈ M'.taxa → z ∈ C.taxa) (y : Fin 4 → X)
    (hyN : ∀ l, y l ∈ N.taxa)
    (hT : (univ.filter fun l => y l ∈ M.taxa) = {0, 1})
    (hT' : (univ.filter fun l => y l ∈ M'.taxa) = {2} ∨
      (univ.filter fun l => y l ∈ M'.taxa) = {2, 3}) :
    N.quartetCF (y 0) (y 2) (y 1) (y 3) = N.quartetCF (y 0) (y 3) (y 1) (y 2) := by
  have hMnd : M.leaves.Nodup := (Net.leaves_sublist_of_mem_subnets hM).nodup hN
  have hM'nd : M'.leaves.Nodup := (Net.leaves_sublist_of_mem_subnets hM').nodup hN
  have hin : ∀ l, y l ∈ M.taxa ↔ l = 0 ∨ l = 1 := fun l => by
    have := congrArg (l ∈ ·) hT
    simpa using this
  have hin' : y 2 ∈ M'.taxa := by
    rcases hT' with h | h
    · exact (mem_filter.1 (h ▸ mem_singleton_self 2 : (2 : Fin 4) ∈ _)).2
    · exact (mem_filter.1 (h ▸ mem_insert_self 2 {3} : (2 : Fin 4) ∈ _)).2
  -- the two orderings
  set t₁ : Fin 4 → X := ![y 0, y 2, y 1, y 3] with ht₁
  set t₂ : Fin 4 → X := ![y 0, y 3, y 1, y 2] with ht₂
  have hfilt : ∀ (t : Fin 4 → X) (σ : Fin 4 → Fin 4), t = y ∘ σ →
      ∀ (P : PNet X) (S : Finset (Fin 4)),
      (univ.filter fun l => y l ∈ P.taxa) = S →
        (univ.filter fun l => t l ∈ P.taxa) = univ.filter fun l => σ l ∈ S := by
    intro t σ ht P S hS
    ext l
    rw [ht, ← hS]
    simp
  have h1 : t₁ = y ∘ ![0, 2, 1, 3] := by funext l; fin_cases l <;> rfl
  have h2 : t₂ = y ∘ ![0, 3, 1, 2] := by funext l; fin_cases l <;> rfl
  have hC3 : ∀ (t : Fin 4 → X) (S : Finset (Fin 4)), #S = 3 → (∀ l ∈ S, t l ∈ C.taxa) →
      3 ≤ #(univ.filter fun l => t l ∈ C.taxa) := fun t S hS hsub => by
    rw [← hS]
    exact card_le_card fun l hl => mem_filter.2 ⟨mem_univ _, hsub l hl⟩
  have hy0 : y 0 ∈ C.taxa := hCt _ (Or.inl ((hin 0).2 (Or.inl rfl)))
  have hy1 : y 1 ∈ C.taxa := hCt _ (Or.inl ((hin 1).2 (Or.inr rfl)))
  have hy2 : y 2 ∈ C.taxa := hCt _ (Or.inr hin')
  have hxN : ∀ (t : Fin 4 → X) (σ : Fin 4 → Fin 4), t = y ∘ σ → ∀ l, t l ∈ N.taxa :=
    fun t σ ht l => by rw [ht]; exact hyN _
  show N.quartetCF (t₁ 0) (t₁ 1) (t₁ 2) (t₁ 3) = N.quartetCF (t₂ 0) (t₂ 1) (t₂ 2) (t₂ 3)
  rw [quartetCF_eq_sum_subnet N hN C hC t₁ (hxN t₁ _ h1) (hC3 t₁ {0, 1, 2} (by decide)
      (by simp [ht₁, hy0, hy1, hy2])),
    quartetCF_eq_sum_subnet N hN C hC t₂ (hxN t₂ _ h2) (hC3 t₂ {0, 2, 3} (by decide)
      (by simp [ht₂, hy0, hy1, hy2])), hCfd, hCfd]
  have hp₁ := forestDist_vecMul_pair M hMnd t₁ (l := 0) (l' := 2) (by decide)
    (by rw [hfilt t₁ _ h1 M _ hT]; decide) b
  have hp₂ := forestDist_vecMul_pair M hMnd t₂ (l := 0) (l' := 2) (by decide)
    (by rw [hfilt t₂ _ h2 M _ hT]; decide) b
  have e₁ : pairSep M b (t₁ 0) (t₁ 2) = pairSep M b (y 0) (y 1) := rfl
  have e₂ : pairSep M b (t₂ 0) (t₂ 2) = pairSep M b (y 0) (y 1) := rfl
  rw [e₁] at hp₁
  rw [e₂] at hp₂
  rw [hp₁, hp₂]
  rcases hT' with h | h
  · -- `y 3` outside `C`: a single lineage from `M'`
    rw [forestDist_vecMul_single M' t₁ (k := 1) (by rw [hfilt t₁ _ h1 M' _ h]; decide) b',
      forestDist_vecMul_single M' t₂ (k := 3) (by rw [hfilt t₂ _ h2 M' _ h]; decide) b',
      sum_forestUnion_single, sum_forestUnion_single, sum_two_point, sum_two_point]
    simp (config := {decide := true}) only [quartetScore]
  · -- the pair `y 2, y 3` in `M'`
    have hq₁ := forestDist_vecMul_pair M' hM'nd t₁ (l := 1) (l' := 3) (by decide)
      (by rw [hfilt t₁ _ h1 M' _ h]; decide) b'
    have hq₂ := forestDist_vecMul_pair M' hM'nd t₂ (l := 3) (l' := 1) (by decide)
      (by rw [hfilt t₂ _ h2 M' _ h]; decide) b'
    have f₁ : pairSep M' b' (t₁ 1) (t₁ 3) = pairSep M' b' (y 2) (y 3) := rfl
    have f₂ : pairSep M' b' (t₂ 3) (t₂ 1) = pairSep M' b' (y 2) (y 3) := rfl
    rw [f₁] at hq₁
    rw [f₂] at hq₂
    rw [hq₁, hq₂, sum_union_two_point, sum_union_two_point]
    simp (config := {decide := true}) only [quartetScore]

end Tree

end Snaq
