module

public import Snaq.Components.Arms
import all Phylogenetics.NMSC.Level1.Process
import all Phylogenetics.NMSC.Level1.Arms

/-! # The forest at the top node of a cycle, with general inputs

The forest at the top node of a cycle is a function of the forests that its components send to the
cycle: at the hybrid node (from below it) and at the nodes of the two sides (along their pendant
edges). `Snaq.cycleTop` is this function, for arbitrary distributions `ν h` of the forests arriving
at the positions `h` of the cycle; the two sides are arms (`Snaq.armG`) of the displayed trees.

* `Snaq.cycleTop_affine`: `cycleTop` is affine in each input; with `Snaq.expand_affine`, a
  distribution that mixes two forests at some positions expands into the deterministic choices.
* `Snaq.sum_cycleTop_clusters`: with deterministic good forests on disjoint lineages at the
  positions, `cycleTop` is a probability distribution on good forests that contain them, so a
  cluster of two lineages in one of them decides the expected score.
* `Snaq.cycleTop_posForest`: with the singletons of the lineages at each position, the lineages of
  the hybrid component take a side each, independently, and the sides are the arms `leftArm` and
  `rightArm` of `Phylogenetics.displayed_score`. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

local notation "Forest" => Finset (Finset (Fin 4))

/-! ### Arms with general inputs -/

/-- An arm of a cycle with general inputs: the forest with distribution `μ₀` enters at the bottom
and travels along an edge of length `t₀`; the `i`-th node above it (`i < n`) receives an independent
forest with distribution `g i`, and the edge above that node has length `t i`. -/
def armG (μ₀ : Forest → ℝ) (t₀ : ℝ) (n : ℕ) (g : ℕ → Forest → ℝ) (t : ℕ → ℝ) : Forest → ℝ :=
  armDist (μ₀ ᵥ* kingmanTransition t₀) ((List.range n).map fun i => (g i, t i))

/-- An arm without nodes: the forest entering at the bottom travels along the bottom edge. -/
theorem armG_zero (μ₀ : Forest → ℝ) (t₀ : ℝ) (g : ℕ → Forest → ℝ) (t : ℕ → ℝ) :
    armG μ₀ t₀ 0 g t = μ₀ ᵥ* kingmanTransition t₀ := rfl

/-- An arm with one more node on top. -/
theorem armG_succ (μ₀ : Forest → ℝ) (t₀ : ℝ) (n : ℕ) (g : ℕ → Forest → ℝ) (t : ℕ → ℝ) :
    armG μ₀ t₀ (n + 1) g t = forestUnion (armG μ₀ t₀ n g t) (g n) ᵥ* kingmanTransition (t n) := by
  simp only [armG, List.range_succ, List.map_append, List.map_singleton, armDist,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- An arm reads the inputs of its nodes only. -/
theorem armG_congr (μ₀ : Forest → ℝ) (t₀ : ℝ) (n : ℕ) {g g' : ℕ → Forest → ℝ} (t : ℕ → ℝ)
    (h : ∀ i < n, g i = g' i) : armG μ₀ t₀ n g t = armG μ₀ t₀ n g' t := by
  unfold armG
  congr 1
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]

/-- The union of independent forests is additive in its second argument. -/
theorem forestUnion_add_right {L : Type*} [Fintype L] [DecidableEq L]
    (μ ν ν' : Finset (Finset L) → ℝ) :
    forestUnion μ (ν + ν') = forestUnion μ ν + forestUnion μ ν' := by
  rw [forestUnion_comm, forestUnion_add_left, forestUnion_comm ν, forestUnion_comm ν']

/-- The union of independent forests is homogeneous in its second argument. -/
theorem forestUnion_smul_right {L : Type*} [Fintype L] [DecidableEq L] (c : ℝ)
    (μ ν : Finset (Finset L) → ℝ) :
    forestUnion μ (c • ν) = c • forestUnion μ ν := by
  rw [forestUnion_comm, forestUnion_smul_left, forestUnion_comm ν]

/-- An arm is linear in the forest entering at its bottom. -/
theorem armG_linear (c c' : ℝ) (μ μ' : Forest → ℝ) (t₀ : ℝ) (n : ℕ) (g : ℕ → Forest → ℝ)
    (t : ℕ → ℝ) :
    armG (c • μ + c' • μ') t₀ n g t = c • armG μ t₀ n g t + c' • armG μ' t₀ n g t := by
  induction n with
  | zero => simp only [armG_zero, add_vecMul, smul_vecMul]
  | succ n ih =>
    rw [armG_succ, armG_succ, armG_succ, ih, forestUnion_add_left, forestUnion_smul_left,
      forestUnion_smul_left, add_vecMul, smul_vecMul, smul_vecMul]

/-- An arm is affine in the input of each of its nodes. -/
theorem armG_affine (μ₀ : Forest → ℝ) (t₀ : ℝ) (n : ℕ) (g : ℕ → Forest → ℝ) (t : ℕ → ℝ)
    {k : ℕ} (hk : k < n) (c : ℝ) (X Y : Forest → ℝ) :
    armG μ₀ t₀ n (Function.update g k (c • X + (1 - c) • Y)) t =
      c • armG μ₀ t₀ n (Function.update g k X) t +
        (1 - c) • armG μ₀ t₀ n (Function.update g k Y) t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [armG_succ, armG_succ, armG_succ]
    rcases Nat.lt_or_ge k n with hkn | hkn
    · rw [ih hkn, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), forestUnion_add_left, forestUnion_smul_left,
        forestUnion_smul_left, add_vecMul, smul_vecMul, smul_vecMul]
    · obtain rfl : k = n := by omega
      have hc : ∀ Z, armG μ₀ t₀ k (Function.update g k Z) t = armG μ₀ t₀ k g t := fun Z =>
        armG_congr μ₀ t₀ k t fun i hi => Function.update_of_ne (by omega) _ _
      rw [hc, hc, hc, Function.update_self, Function.update_self, Function.update_self,
        forestUnion_add_right, forestUnion_smul_right, forestUnion_smul_right, add_vecMul,
        smul_vecMul, smul_vecMul]

/-- The lineages of a union of forests indexed by a finite set. -/
theorem lineages_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) (B : ι → Forest) :
    lineages (s.biUnion B) = s.sup fun i => lineages (B i) := by
  unfold lineages
  rw [sup_biUnion]

/-- The support of an arm, with good forests on disjoint lineages at its nodes. -/
private theorem armG_supp {μ₀ : Forest → ℝ} {B₀ : Forest} (hμ : np_GoodSupp μ₀ B₀) (t₀ : ℝ)
    (n : ℕ) (g : ℕ → Forest → ℝ) (Bg : ℕ → Forest) (hg : ∀ i < n, np_GoodSupp (g i) (Bg i))
    (hd0 : ∀ i < n, Disjoint (lineages B₀) (lineages (Bg i)))
    (hd : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (lineages (Bg i)) (lineages (Bg j))) (t : ℕ → ℝ) :
    np_GoodSupp (armG μ₀ t₀ n g t) (B₀ ∪ (range n).biUnion Bg) := by
  induction n with
  | zero =>
    rw [range_zero, biUnion_empty, union_empty, armG_zero]
    exact np_goodSupp_vecMul hμ t₀
  | succ n ih =>
    rw [armG_succ, range_add_one, biUnion_insert, union_comm (Bg n), ← union_assoc]
    refine np_goodSupp_vecMul (np_goodSupp_forestUnion (ih (fun i hi => hg i (by omega))
      (fun i hi => hd0 i (by omega)) fun i hi j hj => hd i (by omega) j (by omega))
      (hg n (by omega)) ?_) (t n)
    rw [lineages_union, lineages_biUnion, disjoint_union_left, Finset.disjoint_sup_left]
    exact ⟨hd0 n (by omega), fun i hi => hd i (by simp at hi; omega) n (by omega)
      (by simp at hi; omega)⟩

/-- The total mass of an arm. -/
private theorem armG_sum {μ₀ : Forest → ℝ} {B₀ : Forest} (hμ : np_GoodSupp μ₀ B₀)
    (hμ1 : ∑ F, μ₀ F = 1) (t₀ : ℝ) (n : ℕ) (g : ℕ → Forest → ℝ) (Bg : ℕ → Forest)
    (hg : ∀ i < n, np_GoodSupp (g i) (Bg i)) (hg1 : ∀ i < n, ∑ F, g i F = 1)
    (hd0 : ∀ i < n, Disjoint (lineages B₀) (lineages (Bg i)))
    (hd : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (lineages (Bg i)) (lineages (Bg j))) (t : ℕ → ℝ) :
    ∑ F, armG μ₀ t₀ n g t F = 1 := by
  induction n with
  | zero =>
    rw [armG_zero, np_sum_vecMul (fun H hH => (hμ H hH).1.1), hμ1]
  | succ n ih =>
    have hs := armG_supp hμ t₀ n g Bg (fun i hi => hg i (by omega)) (fun i hi => hd0 i (by omega))
      (fun i hi j hj => hd i (by omega) j (by omega)) t
    have hU := np_goodSupp_forestUnion hs (hg n (by omega)) (by
      rw [lineages_union, lineages_biUnion, disjoint_union_left, Finset.disjoint_sup_left]
      exact ⟨hd0 n (by omega), fun i hi => hd i (by simp at hi; omega) n (by omega)
        (by simp at hi; omega)⟩)
    rw [armG_succ, np_sum_vecMul (fun H hH => (hU H hH).1.1), np_sum_forestUnion,
      ih (fun i hi => hg i (by omega)) (fun i hi => hg1 i (by omega))
        (fun i hi => hd0 i (by omega)) (fun i hi j hj => hd i (by omega) j (by omega)),
      hg1 n (by omega), one_mul]

/-! ### The top node of a cycle -/

/-- The left arm of a cycle (positions `0, 1, …, p`) with the forest of distribution `μ₀` entering
at position `0` and the forests of distributions `ν h` at the positions `h = 1, …, p`; its edges are
those of `Phylogenetics.leftArm p W tL`. -/
def armL (p : ℕ) (W : ℕ → ℝ) (tL : ℝ) (μ₀ : Forest → ℝ) (ν : ℕ → Forest → ℝ) : Forest → ℝ :=
  armG μ₀ (if p = 0 then tL else W 0) p (fun i => ν (i + 1))
    fun i => if i + 1 = p then tL else W (i + 1)

/-- The right arm of a cycle (positions `d, d - 1, …, d - q`) with the forest of distribution `μd`
entering at position `d` and the forests of distributions `ν h` at the positions
`h = d - 1, …, d - q`; its edges are those of `Phylogenetics.rightArm d q W tR`. -/
def armR (d q : ℕ) (W : ℕ → ℝ) (tR : ℝ) (μd : Forest → ℝ) (ν : ℕ → Forest → ℝ) : Forest → ℝ :=
  armG μd (if q = 0 then tR else W (d - 1)) q (fun i => ν (d - (i + 1)))
    fun i => if i + 1 = q then tR else W (d - (i + 1) - 1)

/-- The left arm of `Phylogenetics.displayed_score` is `armL` of the singletons at the positions. -/
theorem leftArm_eq_armL (p : ℕ) (W : ℕ → ℝ) (tL : ℝ) (pos : Fin 4 → ℕ) :
    leftArm p W tL pos =
      armL p W tL (Pi.single (posForest pos 0) 1) fun h => Pi.single (posForest pos h) 1 := rfl

/-- The right arm of `Phylogenetics.displayed_score` is `armR` of the singletons at the
positions. -/
theorem rightArm_eq_armR (d q : ℕ) (W : ℕ → ℝ) (tR : ℝ) (pos : Fin 4 → ℕ) :
    rightArm d q W tR pos =
      armR d q W tR (Pi.single (posForest pos d) 1) fun h => Pi.single (posForest pos h) 1 := rfl

/-- **The forest at the top node of a cycle**, as a function of the distributions `ν h` of the
forests that arrive at the positions `h` of the cycle: `ν 0` at the hybrid node, where each of its
roots takes the side of `γ` (the left arm) with probability `γ`, independently; `ν h` at the node of
position `h` of the left arm (`1 ≤ h ≤ p`) or of the right arm (`d - q ≤ h ≤ d - 1`). -/
def cycleTop (γ : ℝ) (d p q : ℕ) (W : ℕ → ℝ) (tL tR : ℝ) (ν : ℕ → Forest → ℝ) :
    Forest → ℝ := fun G =>
  ∑ F, ν 0 F * ∑ A ∈ (roots F).powerset, γ ^ #A * (1 - γ) ^ #(roots F \ A) *
    forestUnion (armL p W tL (Pi.single (forestBelow F A) 1) ν)
      (armR d q W tR (Pi.single (forestBelow F (roots F \ A)) 1) ν) G

/-- The left arm reads the inputs at the positions `1, …, p` only. -/
theorem armL_congr (p : ℕ) (W : ℕ → ℝ) (tL : ℝ) (μ₀ : Forest → ℝ) {ν ν' : ℕ → Forest → ℝ}
    (h : ∀ i, 1 ≤ i → i ≤ p → ν i = ν' i) : armL p W tL μ₀ ν = armL p W tL μ₀ ν' :=
  armG_congr _ _ _ _ fun i hi => h (i + 1) (by omega) (by omega)

/-- The right arm reads the inputs at the positions `d - q, …, d - 1` only. -/
theorem armR_congr (d q : ℕ) (W : ℕ → ℝ) (tR : ℝ) (μd : Forest → ℝ) {ν ν' : ℕ → Forest → ℝ}
    (hqd : q < d) (h : ∀ i, d - q ≤ i → i < d → ν i = ν' i) :
    armR d q W tR μd ν = armR d q W tR μd ν' :=
  armG_congr _ _ _ _ fun i hi => h (d - (i + 1)) (by omega) (by omega)

/-- `cycleTop` reads the inputs at the positions of the cycle only (the position `p + 1` of the
component of the root, when `d - q = p + 2`, is not read). -/
theorem cycleTop_congr (γ : ℝ) (d p q : ℕ) (W : ℕ → ℝ) (tL tR : ℝ) {ν ν' : ℕ → Forest → ℝ}
    (hqd : q < d) (h0 : ν 0 = ν' 0) (h1 : ∀ i, 1 ≤ i → i ≤ p → ν i = ν' i)
    (h2 : ∀ i, d - q ≤ i → i < d → ν i = ν' i) :
    cycleTop γ d p q W tL tR ν = cycleTop γ d p q W tL tR ν' := by
  unfold cycleTop
  simp only [h0, armL_congr p W tL _ h1, armR_congr d q W tR _ hqd h2]

/-- **`cycleTop` is affine in each input.** -/
theorem cycleTop_affine (γ : ℝ) (d p q : ℕ) (W : ℕ → ℝ) (tL tR : ℝ) (ν : ℕ → Forest → ℝ)
    (hpq : p + 1 ≤ d - q) (hqd : q < d) (h : ℕ) (c : ℝ) (X Y : Forest → ℝ) :
    cycleTop γ d p q W tL tR (Function.update ν h (c • X + (1 - c) • Y)) =
      c • cycleTop γ d p q W tL tR (Function.update ν h X) +
        (1 - c) • cycleTop γ d p q W tL tR (Function.update ν h Y) := by
  by_cases h0 : h = 0
  · -- the hybrid node
    subst h0
    have hL : ∀ Z μ₀, armL p W tL μ₀ (Function.update ν 0 Z) = armL p W tL μ₀ ν := fun Z μ₀ =>
      armL_congr p W tL μ₀ fun i hi _ => Function.update_of_ne (by omega) _ _
    have hR : ∀ Z μd, armR d q W tR μd (Function.update ν 0 Z) = armR d q W tR μd ν :=
      fun Z μd => armR_congr d q W tR μd hqd fun i hi hi' => Function.update_of_ne (by omega) _ _
    ext G
    simp only [cycleTop, hL, hR, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  by_cases h1 : h ≤ p
  · -- a node of the left arm
    have hL : ∀ μ₀, armL p W tL μ₀ (Function.update ν h (c • X + (1 - c) • Y)) =
        c • armL p W tL μ₀ (Function.update ν h X) +
          (1 - c) • armL p W tL μ₀ (Function.update ν h Y) := by
      intro μ₀
      have hu : ∀ Z, (fun i => Function.update ν h Z (i + 1)) =
          Function.update (fun i => ν (i + 1)) (h - 1) Z := fun Z => by
        funext i
        simp only [Function.update_apply]
        congr 1
        exact propext ⟨fun e => by omega, fun e => by omega⟩
      unfold armL
      rw [hu, hu, hu]
      exact armG_affine _ _ _ _ _ (by omega) c X Y
    have hR : ∀ Z μd, armR d q W tR μd (Function.update ν h Z) = armR d q W tR μd ν :=
      fun Z μd => armR_congr d q W tR μd hqd fun i hi hi' => Function.update_of_ne (by omega) _ _
    ext G
    simp only [cycleTop, hL, hR, Function.update_of_ne (Ne.symm h0), forestUnion_add_left,
      forestUnion_smul_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun A _ => by ring
  by_cases h2 : d - q ≤ h ∧ h < d
  · -- a node of the right arm
    have hR : ∀ μd, armR d q W tR μd (Function.update ν h (c • X + (1 - c) • Y)) =
        c • armR d q W tR μd (Function.update ν h X) +
          (1 - c) • armR d q W tR μd (Function.update ν h Y) := by
      intro μd
      have hu : ∀ Z, armR d q W tR μd (Function.update ν h Z) =
          armG μd (if q = 0 then tR else W (d - 1)) q
            (Function.update (fun i => ν (d - (i + 1))) (d - h - 1) Z)
            fun i => if i + 1 = q then tR else W (d - (i + 1) - 1) := fun Z => by
        unfold armR
        refine armG_congr _ _ _ _ fun i hi => ?_
        simp only [Function.update_apply]
        congr 1
        exact propext ⟨fun e => by omega, fun e => by omega⟩
      rw [hu, hu, hu]
      exact armG_affine _ _ _ _ _ (by omega) c X Y
    have hL : ∀ Z μ₀, armL p W tL μ₀ (Function.update ν h Z) = armL p W tL μ₀ ν := fun Z μ₀ =>
      armL_congr p W tL μ₀ fun i hi hi' => Function.update_of_ne (by omega) _ _
    ext G
    simp only [cycleTop, hL, hR, Function.update_of_ne (Ne.symm h0), forestUnion_add_right,
      forestUnion_smul_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun A _ => by ring
  · -- a position that is not read
    have hc : ∀ Z, cycleTop γ d p q W tL tR (Function.update ν h Z) =
        cycleTop γ d p q W tL tR ν := fun Z =>
      cycleTop_congr γ d p q W tL tR hqd (Function.update_of_ne (Ne.symm h0) _ _)
        (fun i hi hi' => Function.update_of_ne (by omega) _ _)
        (fun i hi hi' => Function.update_of_ne (by omega) _ _)
    rw [hc, hc, hc, ← add_smul, add_sub_cancel, one_smul]

/-! ### Deterministic inputs: support and total mass -/

/-- The union of the inputs read by `cycleTop`. -/
def readForest (d p q : ℕ) (B : ℕ → Forest) : Forest :=
  (range p).biUnion (fun i => B (i + 1)) ∪ (range q).biUnion (fun i => B (d - (i + 1))) ∪ B 0

/-- The support of `cycleTop`, with good forests on disjoint lineages at the positions. -/
private theorem cycleTop_supp (γ : ℝ) (d p q : ℕ) (W : ℕ → ℝ) (tL tR : ℝ)
    (ν : ℕ → Forest → ℝ) (B : ℕ → Forest) (hpq : p + 1 ≤ d - q) (hqd : q < d)
    (hν : ∀ h, np_GoodSupp (ν h) (B h))
    (hB : ∀ h h', h ≠ h' → Disjoint (lineages (B h)) (lineages (B h'))) :
    np_GoodSupp (cycleTop γ d p q W tL tR ν) (readForest d p q B) := by
  unfold cycleTop readForest
  refine np_goodSupp_cycle (K₁ := fun F => armL p W tL (Pi.single F 1) ν)
    (K₂ := fun F => armR d q W tR (Pi.single F 1) ν) (hν 0) (fun F hF hFd => ?_)
    (fun F hF hFd => ?_) ?_ ?_ ?_
  · rw [lineages_biUnion, Finset.disjoint_sup_right] at hFd
    exact armG_supp (np_goodSupp_single hF) _ p _ (fun i => B (i + 1)) (fun i _ => hν (i + 1))
      (fun i hi => hFd (mem_range.2 hi)) (fun i _ j _ hij => hB _ _ (by omega)) _
  · rw [lineages_biUnion, Finset.disjoint_sup_right] at hFd
    exact armG_supp (np_goodSupp_single hF) _ q _ (fun i => B (d - (i + 1)))
      (fun i _ => hν (d - (i + 1))) (fun i hi => hFd (mem_range.2 hi))
      (fun i hi j hj hij => hB _ _ (by omega)) _
  · rw [lineages_biUnion, Finset.disjoint_sup_right]
    exact fun i _ => hB _ _ (by omega)
  · rw [lineages_biUnion, Finset.disjoint_sup_right]
    exact fun i hi => hB _ _ (by simp at hi; omega)
  · rw [lineages_biUnion, lineages_biUnion, Finset.disjoint_sup_left]
    intro i hi
    rw [Finset.disjoint_sup_right]
    exact fun j hj => hB _ _ (by simp at hi hj; omega)

/-- The total mass of `cycleTop`, with probability distributions at the positions. -/
private theorem cycleTop_sum (γ : ℝ) (d p q : ℕ) (W : ℕ → ℝ) (tL tR : ℝ)
    (ν : ℕ → Forest → ℝ) (B : ℕ → Forest) (hqd : q < d)
    (hν : ∀ h, np_GoodSupp (ν h) (B h)) (hν1 : ∀ h, ∑ F, ν h F = 1)
    (hB : ∀ h h', h ≠ h' → Disjoint (lineages (B h)) (lineages (B h'))) :
    ∑ G, cycleTop γ d p q W tL tR ν G = 1 := by
  unfold cycleTop
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun F _ => ?_).trans (hν1 0)
  rw [← Finset.mul_sum]
  by_cases hF : ν 0 F = 0
  · rw [hF, zero_mul]
  obtain ⟨f1, -, f3⟩ := hν 0 F hF
  have hsub : ∀ A, Disjoint (lineages (forestBelow F A)) (lineages (B 0)) → ∀ h, h ≠ 0 →
      Disjoint (lineages (forestBelow F A)) (lineages (B h)) := fun A _ h hh =>
    (hB 0 h (Ne.symm hh)).mono_left (f3 ▸ np_lineages_forestBelow_subset F A)
  have hw : ∑ A ∈ (roots F).powerset, ∑ G, γ ^ #A * (1 - γ) ^ #(roots F \ A) *
      forestUnion (armL p W tL (Pi.single (forestBelow F A) 1) ν)
        (armR d q W tR (Pi.single (forestBelow F (roots F \ A)) 1) ν) G = 1 := by
    refine (Finset.sum_congr rfl fun A hA => ?_).trans (np_sum_powerset_weights γ (roots F))
    rw [← Finset.mul_sum, np_sum_forestUnion]
    unfold armL armR
    rw [armG_sum (np_goodSupp_single (isGoodForest_forestBelow f1)) (by simp) _ p _
        (fun i => B (i + 1)) (fun i _ => hν (i + 1)) (fun i _ => hν1 (i + 1))
        (fun i _ => (hB 0 (i + 1) (by omega)).mono_left
          (f3 ▸ np_lineages_forestBelow_subset F A))
        (fun i _ j _ hij => hB _ _ (by omega)) _,
      armG_sum (np_goodSupp_single (isGoodForest_forestBelow f1)) (by simp) _ q _
        (fun i => B (d - (i + 1))) (fun i _ => hν (d - (i + 1))) (fun i _ => hν1 (d - (i + 1)))
        (fun i _ => (hB 0 (d - (i + 1)) (by omega)).mono_left
          (f3 ▸ np_lineages_forestBelow_subset F _))
        (fun i hi j hj hij => hB _ _ (by omega)) _, mul_one, mul_one]
  rw [Finset.sum_comm, hw, mul_one]

/-- Adding a deterministic forest `R` to a random forest, in an expected value. -/
theorem sum_forestUnion_single {L : Type*} [Fintype L] [DecidableEq L]
    (μ : Finset (Finset L) → ℝ) (R : Finset (Finset L)) (φ : Finset (Finset L) → ℝ) :
    ∑ G, forestUnion μ (Pi.single R 1) G * φ G = ∑ F, μ F * φ (F ∪ R) := by
  simp only [forestUnion_eq_vecMul, vecMul, dotProduct, unionKernel_single, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-- A cluster of two of the lineages `0, 1, 2, 3` other than `{0, 1}` and `{2, 3}` meets both. -/
theorem cross_pair' : ∀ C D : Finset (Fin 4), #C = 2 → ¬(C = {0, 1} ∨ C = {2, 3}) →
    (D = {0, 1} ∨ D = {2, 3}) → ¬(C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) := by
  decide

/-- The score of a forest with clusters `C i` of two lineages (`i ∈ M`): `1` if one of them is
`{0, 1}` or `{2, 3}`, `0` otherwise. -/
theorem quartetScore_of_clusters {G : Forest} (hG : IsForest G) {M : Finset ℕ}
    (hM : M.Nonempty) {C : ℕ → Finset (Fin 4)} (hC : ∀ i ∈ M, C i ∈ G ∧ #(C i) = 2) :
    quartetScore G = if ∃ i ∈ M, C i = {0, 1} ∨ C i = {2, 3} then 1 else 0 := by
  unfold quartetScore
  by_cases hex : ∃ i ∈ M, C i = {0, 1} ∨ C i = {2, 3}
  · obtain ⟨i, hi, h⟩ := hex
    have hG01 : ({0, 1} : Finset (Fin 4)) ∈ G ∨ ({2, 3} : Finset (Fin 4)) ∈ G := by
      rcases h with h | h
      · exact Or.inl (h ▸ (hC i hi).1)
      · exact Or.inr (h ▸ (hC i hi).1)
    rw [ite_eq_left hG01, ite_eq_left ⟨i, hi, h⟩]
  · rw [ite_eq_right hex]
    obtain ⟨i, hi⟩ := hM
    have hmin : ¬(C i = {0, 1} ∨ C i = {2, 3}) := fun h => hex ⟨i, hi, h⟩
    have hn : ¬(({0, 1} : Finset (Fin 4)) ∈ G ∨ ({2, 3} : Finset (Fin 4)) ∈ G) := by
      rintro (h | h)
      · exact cross_pair' (C i) {0, 1} (hC i hi).2 hmin (Or.inl rfl)
          (hG.2 _ (hC i hi).1 _ h)
      · exact cross_pair' (C i) {2, 3} (hC i hi).2 hmin (Or.inr rfl)
          (hG.2 _ (hC i hi).1 _ h)
    rw [ite_eq_right hn, ite_eq_left ⟨C i, (hC i hi).1, (hC i hi).2⟩]

/-- **A coalesced pair decides the split.** With good forests `B h` on disjoint lineages arriving
at the positions of the cycle and a good forest `R` added at the top node, if the forests `B i`
(`i ∈ M`, read by `cycleTop`) have clusters `C i` of two lineages, the expected score is `1` if one
of them is `{0, 1}` or `{2, 3}`, and `0` otherwise. -/
theorem sum_cycleTop_clusters (γ : ℝ) (d p q : ℕ) (W : ℕ → ℝ) (tL tR : ℝ) (B : ℕ → Forest)
    (R : Forest) (hpq : p + 1 ≤ d - q) (hqd : q < d) (hB : ∀ h, IsGoodForest (B h))
    (hBd : ∀ h h', h ≠ h' → Disjoint (lineages (B h)) (lineages (B h'))) (hR : IsGoodForest R)
    (hRd : Disjoint (lineages (readForest d p q B)) (lineages R)) {M : Finset ℕ}
    (hM : M.Nonempty) {C : ℕ → Finset (Fin 4)} (hC : ∀ i ∈ M, C i ∈ B i ∧ #(C i) = 2)
    (hMr : ∀ i ∈ M, i = 0 ∨ (1 ≤ i ∧ i ≤ p) ∨ (d - q ≤ i ∧ i < d)) :
    ∑ G, forestUnion (cycleTop γ d p q W tL tR fun h => Pi.single (B h) 1) (Pi.single R 1) G *
        quartetScore G = if ∃ i ∈ M, C i = {0, 1} ∨ C i = {2, 3} then 1 else 0 := by
  have hsupp := cycleTop_supp γ d p q W tL tR _ B hpq hqd (fun h => np_goodSupp_single (hB h)) hBd
  have hsum := cycleTop_sum γ d p q W tL tR _ B hqd (fun h => np_goodSupp_single (hB h))
    (fun h => by simp) hBd
  rw [sum_forestUnion_single]
  calc ∑ F, cycleTop γ d p q W tL tR (fun h => Pi.single (B h) 1) F * quartetScore (F ∪ R) =
      ∑ F, cycleTop γ d p q W tL tR (fun h => Pi.single (B h) 1) F *
        (if ∃ i ∈ M, C i = {0, 1} ∨ C i = {2, 3} then 1 else 0) := by
        refine Finset.sum_congr rfl fun F _ => ?_
        by_cases hF : cycleTop γ d p q W tL tR (fun h => Pi.single (B h) 1) F = 0
        · rw [hF, zero_mul, zero_mul]
        obtain ⟨f1, f2, f3⟩ := hsupp F hF
        have hFR : IsGoodForest (F ∪ R) := f1.union hR (f3 ▸ hRd)
        rw [quartetScore_of_clusters hFR.1 hM fun i hi => ⟨mem_union_left _ (f2 ?_), (hC i hi).2⟩]
        unfold readForest
        rcases hMr i hi with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_union_right _ (hC 0 hi).1
        · refine mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨i - 1, by simp; omega, ?_⟩))
          rw [show i - 1 + 1 = i by omega]
          exact (hC i hi).1
        · refine mem_union_left _ (mem_union_right _
            (mem_biUnion.2 ⟨d - i - 1, by simp; omega, ?_⟩))
          rw [show d - (d - i - 1 + 1) = i by omega]
          exact (hC i hi).1
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-! ### Expanding the mixtures -/

/-- **Expanding mixtures.** If `Φ` is affine in each input, and the input at each position `h ∈ Q`
is the mixture `π h • α h + (1 - π h) • β h` (the input `α h` elsewhere), then `Φ` is the
expectation of its values at the deterministic choices: `β h` at the positions `h ∈ M`, `α h`
elsewhere, with probability `∏_{i ∈ M} (1 - π i) ∏_{i ∈ Q \ M} π i`. -/
theorem expand_affine {V : Type*} [AddCommGroup V] [Module ℝ V] (Φ : (ℕ → V) → ℝ)
    (hΦ : ∀ ν h c X Y, Φ (Function.update ν h (c • X + (1 - c) • Y)) =
      c * Φ (Function.update ν h X) + (1 - c) * Φ (Function.update ν h Y))
    (Q : Finset ℕ) (π : ℕ → ℝ) (β : ℕ → V) :
    ∀ α : ℕ → V, Φ (fun h => if h ∈ Q then π h • α h + (1 - π h) • β h else α h) =
      ∑ M ∈ Q.powerset, (∏ i ∈ M, (1 - π i)) * (∏ i ∈ Q \ M, π i) *
        Φ (fun h => if h ∈ M then β h else α h) := by
  induction Q using Finset.induction_on with
  | empty => intro α; simp
  | insert a Q ha ih =>
    intro α
    set g : ℕ → V := fun h => if h ∈ Q then π h • α h + (1 - π h) • β h else α h with hg
    have hga : g a = α a := by simp [hg, ha]
    have hL : (fun h => if h ∈ insert a Q then π h • α h + (1 - π h) • β h else α h) =
        Function.update g a (π a • α a + (1 - π a) • β a) := by
      funext h
      by_cases hh : h = a
      · subst hh; simp
      · simp [hg, hh]
    have h1 : Function.update g a (α a) = g := by rw [← hga, Function.update_eq_self]
    have h2 : Function.update g a (β a) = fun h => if h ∈ Q then
        π h • Function.update α a (β a) h + (1 - π h) • β h else Function.update α a (β a) h := by
      funext h
      by_cases hh : h = a
      · subst hh; simp [ha]
      · simp [Function.update_of_ne hh, hg]
    rw [hL, hΦ, h1, h2, ih α, ih (Function.update α a (β a)), Finset.sum_powerset_insert ha,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun M hM => ?_
      have haM : a ∉ M := fun h => ha (mem_powerset.1 hM h)
      rw [insert_sdiff_of_notMem _ haM, prod_insert (fun h => ha (mem_sdiff.1 h).1)]
      ring
    · refine Finset.sum_congr rfl fun M hM => ?_
      have haM : a ∉ M := fun h => ha (mem_powerset.1 hM h)
      rw [prod_insert haM, insert_sdiff_insert, sdiff_insert_of_notMem ha]
      have hfun : (fun h => if h ∈ M then β h else Function.update α a (β a) h) =
          fun h => if h ∈ insert a M then β h else α h := by
        funext h
        by_cases hh : h = a
        · subst hh; simp [haM]
        · simp [hh]
      rw [hfun]
      ring

/-! ### The lineages apart -/

/-- The part of a forest of singletons below some of its singletons. -/
theorem forestBelow_sing (S T : Finset (Fin 4)) :
    forestBelow (S.image fun l => ({l} : Finset (Fin 4))) (T.image fun l => {l}) =
      (S ∩ T).image fun l => {l} := by
  ext C
  simp only [mem_forestBelow, mem_image, mem_inter]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, D, ⟨m, hm, rfl⟩, hlm⟩
    rw [singleton_subset_singleton] at hlm
    exact ⟨l, ⟨hl, hlm ▸ hm⟩, rfl⟩
  · rintro ⟨l, ⟨hl, hlT⟩, rfl⟩
    exact ⟨⟨l, hl, rfl⟩, {l}, ⟨l, hlT, rfl⟩, subset_rfl⟩

/-- The positions of the displayed tree in which the lineages of the hybrid component outside `A`
take the side of `1 - γ` (position `d`). -/
def posSplit (d : ℕ) (pos : Fin 4 → ℕ) (A : Finset (Fin 4)) (l : Fin 4) : ℕ :=
  if l ∈ (univ.filter fun l => pos l = 0) \ A then d else pos l

/-- Away from the two ends `0` and `d`, `posSplit` keeps the positions. -/
theorem posForest_posSplit {d : ℕ} {pos : Fin 4 → ℕ} (A : Finset (Fin 4)) {h : ℕ} (h0 : h ≠ 0)
    (hd : h ≠ d) : posForest (posSplit d pos A) h = posForest pos h := by
  unfold posForest posSplit
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and, mem_sdiff]
  split_ifs with hl
  · exact ⟨fun e => absurd e.symm hd, fun e => absurd (hl.1.symm.trans e).symm h0⟩
  · rfl

/-- At position `0`, `posSplit` keeps the lineages of `A`. -/
theorem posForest_posSplit_zero {d : ℕ} (hd : d ≠ 0) {pos : Fin 4 → ℕ} {A : Finset (Fin 4)}
    (hA : A ⊆ univ.filter fun l => pos l = 0) :
    posForest (posSplit d pos A) 0 = A.image fun l => {l} := by
  unfold posForest posSplit
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and, mem_sdiff]
  have := @hA l
  simp only [mem_filter, mem_univ, true_and] at this
  split_ifs with hl
  · exact ⟨fun e => absurd e hd, fun e => absurd e hl.2⟩
  · constructor
    · intro e
      by_contra hlA
      exact hl ⟨e, hlA⟩
    · exact this

/-- At position `d`, `posSplit` puts the lineages of the hybrid component outside `A`. -/
theorem posForest_posSplit_d {d : ℕ} {pos : Fin 4 → ℕ} (hlt : ∀ l, pos l < d)
    (A : Finset (Fin 4)) :
    posForest (posSplit d pos A) d =
      ((univ.filter fun l => pos l = 0) \ A).image fun l => {l} := by
  unfold posForest posSplit
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and, mem_sdiff]
  split_ifs with hl
  · exact ⟨fun _ => hl, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (hlt l).ne, fun e => absurd e hl⟩

/-- **The lineages apart.** With the singletons of the lineages at each position, the lineages of
the hybrid component (at position `0`) take the side of `γ` (the left arm, position `0`) or the
other (the right arm, position `d`) independently, and the sides are the arms of
`Phylogenetics.displayed_score`. -/
theorem cycleTop_posForest (γ : ℝ) (d p q : ℕ) (W : ℕ → ℝ) (tL tR : ℝ) (pos : Fin 4 → ℕ)
    (hlt : ∀ l, pos l < d) (hpq : p + 1 ≤ d - q) (hqd : q < d) :
    cycleTop γ d p q W tL tR (fun h => Pi.single (posForest pos h) 1) =
      ∑ A ∈ (univ.filter fun l => pos l = 0).powerset,
        (γ ^ #A * (1 - γ) ^ #((univ.filter fun l => pos l = 0) \ A)) •
          forestUnion (leftArm p W tL (posSplit d pos A))
            (rightArm d q W tR (posSplit d pos A)) := by
  set H := univ.filter fun l => pos l = 0 with hH
  have hd0 : d ≠ 0 := by have := hlt 0; omega
  have hP0 : posForest pos 0 = H.image fun l => {l} := rfl
  ext G
  simp only [cycleTop]
  rw [Fintype.sum_eq_single (posForest pos 0) fun F hF => by rw [Pi.single_eq_of_ne hF, zero_mul],
    Pi.single_eq_same, one_mul, hP0, na_roots_sing, powerset_image,
    sum_image fun A _ B _ h => image_injective (fun a b e => singleton_injective e) h]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAH : A ⊆ H := mem_powerset.1 hA
  rw [← image_sdiff _ _ fun a b e => singleton_injective e, forestBelow_sing, forestBelow_sing,
    inter_eq_right.2 hAH, inter_eq_right.2 sdiff_subset,
    card_image_of_injective _ fun a b e => singleton_injective e,
    card_image_of_injective _ fun a b e => singleton_injective e]
  congr 2
  · rw [leftArm_eq_armL, posForest_posSplit_zero hd0 hAH]
    refine armL_congr p W tL _ fun i hi hi' => ?_
    rw [posForest_posSplit A (by omega) (by omega)]
  · rw [rightArm_eq_armR, posForest_posSplit_d hlt]
    refine armR_congr d q W tR _ hqd fun i hi hi' => ?_
    rw [posForest_posSplit A (by omega) (by omega)]

end Snaq
