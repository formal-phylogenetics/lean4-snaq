module

public import Phylogenetics.NMSC.Level1.Arms

/-! # The displayed tree of a cycle, with up to two lineages per position

`Phylogenetics.displayed_score` computes the expected score `Phylogenetics.quartetScore` of the
forest at the top node of a displayed tree of a cycle (two arms of a path meeting at the top node)
when the four lineages sit at distinct positions. `Snaq.top_score` allows up to two lineages at a
position: the lineages of a position enter the arm together, as singletons, and those of the
position of the component of the root join at the top node. The value is still
`Phylogenetics.pathCF`, which separates the two lowest positions from the two highest; when the two
middle positions coincide, it is `1/3`.

The proof reduces to distinct positions. Doubling the path (each node `h` becomes two nodes `2h`
and `2h + 1` joined by an edge of length `0`, the edge from `2h + 1` to `2h + 2` having the length
of the edge from `h` to `h + 1`) and sending the two lineages of a position to the two copies of its
node does not change the arms (`Snaq.leftArm_double`, `Snaq.rightArm_double`) nor `pathCF`
(`Snaq.pathCF_double`). The lineages of the component of the root join the left arm at a last node,
the top node, with an edge of length `0` above it (`Snaq.leftArm_succ`). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

/-! ### Unions of independent forests -/

/-- The kernel that adds two independent forests. -/
theorem unionKernel_mul_apply {L : Type*} [Fintype L] [DecidableEq L]
    (ν ρ : Finset (Finset L) → ℝ) (F G : Finset (Finset L)) :
    (unionKernel ν * unionKernel ρ) F G =
      ∑ E, ∑ E', if F ∪ E ∪ E' = G then ν E * ρ E' else 0 := by
  simp only [Matrix.mul_apply, unionKernel, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E' _ => ?_
  rw [Finset.sum_eq_single (F ∪ E) (fun H _ hH => by rw [ite_eq_right (Ne.symm hH), zero_mul])
    (fun h => absurd (mem_univ _) h)]
  simp only [ite_true]
  split_ifs <;> simp

/-- Adding two independent forests in either order. -/
theorem forestUnion_right_comm {L : Type*} [Fintype L] [DecidableEq L]
    (μ ν ρ : Finset (Finset L) → ℝ) :
    forestUnion (forestUnion μ ν) ρ = forestUnion (forestUnion μ ρ) ν := by
  have h : unionKernel ν * unionKernel ρ = unionKernel ρ * unionKernel ν := by
    ext F G
    rw [unionKernel_mul_apply, unionKernel_mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun E' _ => ?_
    rw [union_right_comm, mul_comm]
  rw [forestUnion_eq_vecMul, forestUnion_eq_vecMul, forestUnion_eq_vecMul,
    forestUnion_eq_vecMul, vecMul_vecMul, vecMul_vecMul, h]

/-- Adding two deterministic forests one after the other. -/
theorem forestUnion_single_single_right {L : Type*} [Fintype L] [DecidableEq L]
    (μ : Finset (Finset L) → ℝ) (A B : Finset (Finset L)) :
    forestUnion (forestUnion μ (Pi.single A 1)) (Pi.single B 1) =
      forestUnion μ (Pi.single (A ∪ B) 1) := by
  have h : unionKernel (Pi.single A (1 : ℝ)) * unionKernel (Pi.single B 1) =
      unionKernel (Pi.single (A ∪ B) 1) := by
    ext F G
    rw [Matrix.mul_apply, unionKernel_single, unionKernel_single]
    simp only [unionKernel_single]
    rw [Fintype.sum_eq_single (F ∪ A) fun H hH => by rw [Pi.single_eq_of_ne hH, zero_mul],
      Pi.single_eq_same, one_mul, union_assoc]
  rw [forestUnion_eq_vecMul, forestUnion_eq_vecMul, forestUnion_eq_vecMul, vecMul_vecMul, h]

/-! ### Doubling the path -/

/-- The arm reads the lengths of its edges below its top only. -/
private theorem na_arm_congr (f : Fin 4 → ℕ) {e e' : ℕ → ℝ} {n : ℕ} (h : ∀ m < n, e m = e' m) :
    armByHeight f e n = armByHeight f e' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show forestUnion (armByHeight f e n) _ ᵥ* _ = forestUnion (armByHeight f e' n) _ ᵥ* _
    rw [ih fun m hm => h m (by omega), h n (by omega)]

/-- The lineages of the nodes `2h` and `2h + 1` of the doubled arm are those of the node `h`. -/
theorem posForest_double (f : Fin 4 → ℕ) (c : Fin 4 → ℕ) (hc : ∀ l, c l ≤ 1) (h : ℕ) :
    posForest (fun l => 2 * f l + c l) (2 * h) ∪ posForest (fun l => 2 * f l + c l) (2 * h + 1) =
      posForest f h := by
  unfold posForest
  rw [← image_union, ← filter_or]
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and]
  have := hc l
  omega

/-- **Doubling an arm.** The node `h` of an arm splits into the nodes `2h` and `2h + 1`, joined by
an edge of length `0`; each lineage of `h` enters at one of them. -/
private theorem na_arm_double (f c : Fin 4 → ℕ) (hc : ∀ l, c l ≤ 1) (e e' : ℕ → ℝ) (n : ℕ)
    (he : ∀ h < n, e' (2 * h) = 0 ∧ e' (2 * h + 1) = e h) :
    armByHeight (fun l => 2 * f l + c l) e' (2 * n) = armByHeight f e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h0, h1⟩ := he n (by omega)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    show forestUnion (forestUnion (armByHeight _ e' (2 * n)) _ ᵥ*
        kingmanTransition (e' (2 * n))) _ ᵥ*
      kingmanTransition (e' (2 * n + 1)) = forestUnion (armByHeight f e n) _ ᵥ* _
    rw [ih fun h hh => he h (by omega), h0, h1, kingmanTransition_zero, vecMul_one,
      forestUnion_single_single_right, posForest_double f c hc]

/-- The doubled path: the edge `2h` has length `0`, the edge `2h + 1` the length of the edge
`h`. -/
def dbl (W : ℕ → ℝ) (m : ℕ) : ℝ := if m % 2 = 0 then 0 else W (m / 2)

/-- The even edges of the doubled path have length `0`. -/
theorem dbl_even (W : ℕ → ℝ) (h : ℕ) : dbl W (2 * h) = 0 := by
  simp [dbl]

/-- The edge `2h + 1` of the doubled path has the length of the edge `h`. -/
theorem dbl_odd (W : ℕ → ℝ) (h : ℕ) : dbl W (2 * h + 1) = W h := by
  simp only [dbl]
  rw [ite_eq_right (by omega)]
  congr 1
  omega

/-- The left arm of the doubled path. -/
theorem leftArm_double (p : ℕ) (W : ℕ → ℝ) (tL : ℝ) (pos c : Fin 4 → ℕ) (hc : ∀ l, c l ≤ 1) :
    leftArm (2 * p + 1) (dbl W) tL (fun l => 2 * pos l + c l) = leftArm p W tL pos := by
  rw [leftArm_eq_armByHeight, leftArm_eq_armByHeight, show 2 * p + 1 + 1 = 2 * (p + 1) by ring]
  refine na_arm_double pos c hc _ _ _ fun h hh => ⟨?_, ?_⟩
  · simp only [leftArmLength]
    rw [ite_eq_right (by omega), dbl_even]
  · simp only [leftArmLength, dbl_odd]
    by_cases hp : h = p
    · rw [ite_eq_left (by omega), ite_eq_left hp]
    · rw [ite_eq_right (by omega), ite_eq_right hp]

/-- The right arm of the doubled path. -/
theorem rightArm_double (d q : ℕ) (hqd : q < d) (W : ℕ → ℝ) (tR : ℝ) (pos c : Fin 4 → ℕ)
    (hc : ∀ l, c l ≤ 1) (hle : ∀ l, pos l ≤ d) :
    rightArm (2 * d + 1) (2 * q + 1) (dbl W) tR (fun l => 2 * pos l + c l) =
      rightArm d q W tR pos := by
  rw [rightArm_eq_armByHeight (dbl W) tR (fun l => by have := hle l; have := hc l; omega)
      (by omega),
    rightArm_eq_armByHeight W tR hle hqd]
  have hf : (fun l => 2 * d + 1 - (2 * pos l + c l)) =
      fun l => 2 * (d - pos l) + (1 - c l) := by
    funext l
    have := hle l
    have := hc l
    omega
  rw [hf, show 2 * q + 1 + 1 = 2 * (q + 1) by ring]
  refine na_arm_double (fun l => d - pos l) (fun l => 1 - c l) (fun l => by omega) _ _ _
    fun h hh => ⟨?_, ?_⟩
  · simp only [rightArmLength]
    rw [ite_eq_right (by omega), show 2 * d + 1 - 2 * h - 1 = 2 * (d - h) by omega, dbl_even]
  · simp only [rightArmLength]
    by_cases hq : h = q
    · rw [ite_eq_left (by omega), ite_eq_left hq]
    · rw [ite_eq_right (by omega), ite_eq_right hq,
        show 2 * d + 1 - (2 * h + 1) - 1 = 2 * (d - h - 1) + 1 by omega, dbl_odd]

/-- The length of a path of the doubled path. -/
theorem pathLen_dbl (W : ℕ → ℝ) (a b : ℕ) : pathLen (dbl W) a b = pathLen W (a / 2) (b / 2) := by
  rcases le_or_gt a b with hab | hab
  · induction b, hab using Nat.le_induction with
    | base => simp [pathLen]
    | succ b hab ih =>
      unfold pathLen at ih ⊢
      rw [sum_Ico_succ_top hab, ih]
      rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
      · rw [dbl_even, add_zero, show (2 * k + 1) / 2 = 2 * k / 2 by omega]
      · rw [dbl_odd, show (2 * k + 1 + 1) / 2 = (2 * k + 1) / 2 + 1 by omega,
          sum_Ico_succ_top (by omega), show (2 * k + 1) / 2 = k by omega]
  · unfold pathLen
    rw [Ico_eq_empty (by omega), Ico_eq_empty (by omega), sum_empty, sum_empty]

/-- **`pathCF` on the doubled path.** Sending the lineage at position `a` to the node `2a` or
`2a + 1` of the doubled path does not change `pathCF`. -/
theorem pathCF_double (W : ℕ → ℝ) (pos c : Fin 4 → ℕ) (hc : ∀ l, c l ≤ 1) :
    pathCF (dbl W) (2 * pos 0 + c 0) (2 * pos 1 + c 1) (2 * pos 2 + c 2) (2 * pos 3 + c 3) =
      pathCF W (pos 0) (pos 1) (pos 2) (pos 3) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have hm : Monotone fun n : ℕ => n / 2 := fun a b h => Nat.div_le_div_right h
  have hd : ∀ l, (2 * pos l + c l) / 2 = pos l := fun l => by have := hc l; omega
  unfold pathCF
  simp only [pathLen_dbl, hm.map_min, hm.map_max, hd]
  by_cases hA : max (pos 0) (pos 1) < min (pos 2) (pos 3) ∨
      max (pos 2) (pos 3) < min (pos 0) (pos 1)
  · rw [ite_eq_left hA, ite_eq_left (by omega)]
  by_cases hB : max (2 * pos 0 + c 0) (2 * pos 1 + c 1) < min (2 * pos 2 + c 2) (2 * pos 3 + c 3) ∨
      max (2 * pos 2 + c 2) (2 * pos 3 + c 3) < min (2 * pos 0 + c 0) (2 * pos 1 + c 1)
  · -- the two middle positions coincide: both values are `1/3`
    have hmid : min (max (min (pos 0) (pos 1)) (min (pos 2) (pos 3)))
        (min (max (pos 0) (pos 1)) (max (pos 2) (pos 3))) =
        max (max (min (pos 0) (pos 1)) (min (pos 2) (pos 3)))
          (min (max (pos 0) (pos 1)) (max (pos 2) (pos 3))) := by omega
    rw [ite_eq_left hB, ite_eq_right hA, hmid]
    simp [pathLen]
    norm_num
  · rw [ite_eq_right hB, ite_eq_right hA]

/-- Up to two lineages per position: sending the second lineage of a position to the second copy
of its node makes the positions on the doubled path distinct. -/
theorem injective_double (pos : Fin 4 → ℕ) (htwo : ∀ h, #(univ.filter fun l => pos l = h) ≤ 2) :
    Function.Injective fun l => 2 * pos l + if ∃ l' < l, pos l' = pos l then 1 else 0 := by
  intro a b hab
  simp only at hab
  have hpos : pos a = pos b := by split_ifs at hab <;> omega
  by_contra hne
  -- the lower of `a` and `b` is the first lineage of their position, the other the second
  have key : ∀ a b : Fin 4, a < b → pos a = pos b →
      (if ∃ l' < a, pos l' = pos a then 1 else 0) = (if ∃ l' < b, pos l' = pos b then 1 else 0) →
        False := by
    intro a b hlt hp he
    have hb1 : (if ∃ l' < b, pos l' = pos b then 1 else 0) = 1 := ite_eq_left ⟨a, hlt, hp⟩
    rw [hb1] at he
    by_cases h : ∃ l' < a, pos l' = pos a
    · obtain ⟨l', hl', hl'a⟩ := h
      have h3 : 2 < #(univ.filter fun l => pos l = pos a) :=
        two_lt_card.2 ⟨l', mem_filter.2 ⟨mem_univ _, hl'a⟩, a, mem_filter.2 ⟨mem_univ _, rfl⟩,
          b, mem_filter.2 ⟨mem_univ _, hp.symm⟩, (by rintro rfl; exact lt_irrefl _ hl'),
          (by rintro rfl; exact lt_irrefl _ (hl'.trans hlt)),
          (by rintro rfl; exact lt_irrefl _ hlt)⟩
      exact absurd h3 (not_lt.2 (htwo (pos a)))
    · rw [ite_eq_right h] at he
      exact absurd he (by norm_num)
  have he : (if ∃ l' < a, pos l' = pos a then 1 else 0) =
      (if ∃ l' < b, pos l' = pos b then 1 else 0) := by
    split_ifs at hab ⊢ <;> omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h hpos he
  · exact key b a h hpos.symm he.symm

/-! ### The expected score at the top node -/

/-- **The displayed tree, up to two lineages per position**, when the top node lies inside the edge
`p` of the path (the two parts of the edge have the lengths `tL` and `tR`). -/
theorem displayed_score_ties (d p q : ℕ) (hd : d = p + q + 1) (W : ℕ → ℝ) (tL tR : ℝ)
    (ht : tL + tR = W p) (pos : Fin 4 → ℕ) (hle : ∀ l, pos l ≤ d)
    (htwo : ∀ h, #(univ.filter fun l => pos l = h) ≤ 2) :
    ∑ F, forestUnion (leftArm p W tL pos) (rightArm d q W tR pos) F * quartetScore F =
      pathCF W (pos 0) (pos 1) (pos 2) (pos 3) := by
  set c : Fin 4 → ℕ := fun l => if ∃ l' < l, pos l' = pos l then 1 else 0 with hcdef
  have hc : ∀ l, c l ≤ 1 := fun l => by simp only [hcdef]; split_ifs <;> omega
  rw [← leftArm_double p W tL pos c hc, ← rightArm_double d q (by omega) W tR pos c hc hle,
    ← pathCF_double W pos c hc]
  refine displayed_score (2 * d + 1) (2 * p + 1) (2 * q + 1) false (by simp; omega) (dbl W) tL tR
    ?_ (fun l => 2 * pos l + c l) (injective_double pos htwo) fun l => ?_
  · show tL + tR = dbl W (2 * p + 1)
    rw [dbl_odd]
    exact ht
  · have := hle l
    have := hc l
    show 2 * pos l + c l ≤ 2 * d + 1
    omega

/-- The left arm extended by the top node, which receives the lineages at position `p + 1`, with an
edge of length `0` above it. -/
theorem leftArm_succ (p : ℕ) (W : ℕ → ℝ) (tL : ℝ) (htL : tL = W p) (pos : Fin 4 → ℕ) :
    leftArm (p + 1) W 0 pos =
      forestUnion (leftArm p W tL pos) (Pi.single (posForest pos (p + 1)) 1) := by
  rw [leftArm_eq_armByHeight, leftArm_eq_armByHeight]
  show forestUnion (armByHeight pos (leftArmLength (p + 1) W 0) (p + 1)) _ ᵥ*
      kingmanTransition (leftArmLength (p + 1) W 0 (p + 1)) = _
  rw [show leftArmLength (p + 1) W 0 (p + 1) = 0 from ite_eq_left rfl, kingmanTransition_zero,
    vecMul_one, na_arm_congr pos fun m hm => ?_]
  simp only [leftArmLength]
  rw [ite_eq_right (by omega)]
  by_cases hm' : m = p
  · rw [ite_eq_left hm', hm', htL]
  · rw [ite_eq_right hm']

/-- **The expected score at the top node of a displayed tree, up to two lineages per position.**
The path `0 — 1 — ⋯ — d` with edge lengths `W`, its top node at the node `p + 1` (`rv = true`: the
lineages at position `p + 1`, of the component of the root, join at the top node) or inside the edge
`p` (`rv = false`), as in `Phylogenetics.displayed_score`; at most two lineages per position. The
expected score of the forest at the top node, with the lineages of the component of the root, is
`pathCF` of the positions. -/
theorem top_score (d p q : ℕ) (rv : Bool) (hd : d = p + q + 1 + (if rv then 1 else 0))
    (W : ℕ → ℝ) (tL tR : ℝ) (ht : if rv then tL = W p ∧ tR = W (p + 1) else tL + tR = W p)
    (pos : Fin 4 → ℕ) (hle : ∀ l, pos l ≤ d)
    (htwo : ∀ h, #(univ.filter fun l => pos l = h) ≤ 2) :
    ∑ F, forestUnion (forestUnion (leftArm p W tL pos) (rightArm d q W tR pos))
        (Pi.single (if rv then posForest pos (p + 1) else ∅) 1) F * quartetScore F =
      pathCF W (pos 0) (pos 1) (pos 2) (pos 3) := by
  cases rv with
  | false =>
    simp only [Bool.false_eq_true, ite_false, add_zero] at hd ht ⊢
    rw [forestUnion_single_empty]
    exact displayed_score_ties d p q hd W tL tR ht pos hle htwo
  | true =>
    simp only [ite_true] at hd ht ⊢
    rw [forestUnion_right_comm, ← leftArm_succ p W tL ht.1 pos]
    exact displayed_score_ties d (p + 1) q (by omega) W 0 tR (by rw [zero_add]; exact ht.2) pos
      hle htwo

end Snaq
