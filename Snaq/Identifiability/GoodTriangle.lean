module

public import Snaq.Identifiability.Defs
public import Snaq.Components.Pairs

/-! # The good triangle with `t₁₂ = 0` (main text, "Practical consequences"; Fig. 5)

The main text: for a good triangle (a 3-cycle whose three subtrees have at least two taxa) "we
enforced `t₁₂ = 0` to make the other 6 parameters identifiable", and the caption of Fig. 5 says the
same. The paper gives no argument for it; S1 Text, §3.2, counts 6 algebraically independent
equations for the 7 parameters. Allman, Baños, Garrote-López and Rhodes (2024, §6) report that the
map from the 6 parameters to the quartet CFs is 2-to-1, from computations they do not show. The
argument below is this formalization's own.

The network is `Snaq.goodTriangle6 θ 0` on the taxa `0, …, 5`: the hybrid component `{0, 1}` at
position `0` of the cycle, the cherry `{2, 3}` at position `1` (on the side of `γ`), the cherry
`{4, 5}` at position `2`. Write `g = γ = θ 0`, `xₘ = e^{-wₘ}` for the edges `w₀ = θ 3` (hybrid
edge of `γ`), `w₁ = θ 1` (tree edge), `w₂ = θ 2` (hybrid edge of `1 - γ`), and `p₁ = e^{-θ 4}`,
`p₂ = e^{-θ 5}` for the separations of the pairs `{2, 3}` and `{4, 5}` (the pair `{0, 1}` has
separation `1` since `t₁₂ = 0`). Every quartet has at most two taxa in each component, and its
CF is `1 - (2/3) E` or `(1/3) E` for one of six quantities (`Snaq.threeCycleE`,
`Snaq.threePairCF`):

* `E1 = p₁ (g + (1 - g) x₁)`, `E2 = p₂ ((1 - g) + g x₁)`, `E3 = p₁ p₂ x₁` (pairs of the cherries);
* `E4 = g² x₀ + (1 - g)² x₂ + g (1 - g)(3 - x₁)` (the hybrid pair and two single taxa);
* `E5 = p₁ (g² x₀ + (1 - g)² x₁ x₂ + 2 g (1 - g))`,
  `E6 = p₂ (g² x₀ x₁ + (1 - g)² x₂ + 2 g (1 - g))` (the hybrid pair and a cherry).

So two parameter vectors have the same quartet CFs exactly when they have the same `E1, …, E6`
(`Snaq.goodTriangle_sameCFs_iff`). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real

local notation "PNet" => Phylogenetics.Net

/-! ### The network -/

/-- A cherry on the taxa `i, j`, with pendant edges of length `1`. -/
def cherry (i j : Fin 6) : PNet (Fin 6) := .tree 1 (.leaf i) 1 (.leaf j)

/-- **A good triangle on six taxa** (Fig. 5, `k = 3`, `n₀ = n₁ = n₂ = 2`): the cycle has the hybrid
edge of `γ` (length `θ 3`, the paper's `t₂`) from the node of the cherry `{2, 3}` (pendant edge
`θ 4`, `t₁₀`), the tree edge `θ 1` (`t₀`) to the node of the cherry `{4, 5}` (pendant edge `θ 5`,
`t₁₁`), and the hybrid edge `θ 2` (`t₁`) from that node; the hybrid node is the parent of the
cherry `{0, 1}` by an edge of length `ℓ` (`t₁₂`); `γ = θ 0`. The root is the middle of the tree
edge of the cycle. -/
def goodTriangle6 (θ : Fin 6 → ℝ) (ℓ : ℝ) : PNet (Fin 6) :=
  .cycle (θ 0) (.node (θ 1 / 2) (θ 4) (cherry 2 3) (.hyb (θ 3)))
    (.node (θ 1 / 2) (θ 5) (cherry 4 5) (.hyb (θ 2))) ℓ (cherry 0 1)

/-- The parameters of A1 for the good triangle with `t₁₂ = 0`: `γ ∈ (0, 1)` and positive lengths. -/
def GoodTriangleParam (θ : Fin 6 → ℝ) : Prop := θ 0 < 1 ∧ ∀ i, 0 < θ i

/-- The denominator of `goodTriangleGamma`. -/
def goodTriangleDen (g y0 y1 y2 : ℝ) : ℝ :=
  g ^ 2 * y0 ^ 2 * y1 + 2 * g ^ 2 * y0 * y1 * y2 - 4 * g ^ 2 * y0 * y1 - g ^ 2 * y1 ^ 2 +
    g ^ 2 * y1 * y2 ^ 2 - 4 * g ^ 2 * y1 * y2 + 6 * g ^ 2 * y1 - g ^ 2 - 2 * g * y0 * y1 * y2 +
    2 * g * y0 * y1 + g * y1 ^ 2 - 2 * g * y1 * y2 ^ 2 + 6 * g * y1 * y2 - 6 * g * y1 + g +
    y1 * y2 ^ 2 - 2 * y1 * y2 + y1

/-- The involution of the good triangle with `t₁₂ = 0`, in the inheritance probability: with
`(y₀, y₁, y₂) = (e^{-t₂}, e^{-t₀}, e^{-t₁})` (the edges of the cycle from the hybrid edge of `γ`),
the other inheritance probability that gives the same quartet CFs. -/
def goodTriangleGamma (g y0 y1 y2 : ℝ) : ℝ :=
  -(g - 1) * (g * y0 + g * y1 + g * y2 - 3 * g - y2 + 1) *
      (g * y0 * y1 + g * y1 * y2 - g * y1 - g - y1 * y2 + y1) / goodTriangleDen g y0 y1 y2

/-! ### The quartet CFs of a 3-cycle with two taxa in each component

`Snaq.pairCycleCF` for `d = 3`, evaluated on each placement of four lineages at the positions
`0, 1, 2` with at most two per position. -/

/-- The part of `Snaq.pairCycleCF` where the pairs reach the cycle apart: the lineages at position
`0` take the hybrid edge of `γ` (those in `A`) or the other one. -/
def hybridSum (d : ℕ) (γ : ℝ) (w : ℕ → ℝ) (pos : Fin 4 → ℕ) : ℝ :=
  ∑ A ∈ (univ.filter fun l => pos l = 0).powerset,
    γ ^ #A * (1 - γ) ^ #((univ.filter fun l => pos l = 0) \ A) *
      pathCF w (posSplit d pos A 0) (posSplit d pos A 1) (posSplit d pos A 2) (posSplit d pos A 3)

/-- The lineages at position `r` are `{0, 1}` or `{2, 3}`: if they coalesce first, the gene tree
has the split `01|23`. -/
def PairMajor (pos : Fin 4 → ℕ) (r : ℕ) : Prop :=
  (univ.filter fun l => pos l = r) = {0, 1} ∨ (univ.filter fun l => pos l = r) = {2, 3}

instance (pos : Fin 4 → ℕ) (r : ℕ) : Decidable (PairMajor pos r) := by
  unfold PairMajor; infer_instance

/-- The subsets of a singleton. -/
private theorem powerset_singleton_eq {α : Type*} [DecidableEq α] (a : α) :
    ({a} : Finset α).powerset = {∅, {a}} := by
  ext t
  simp [subset_singleton_iff]

/-- `Snaq.pairCycleCF` with one position holding two lineages. -/
theorem pairCycleCF_one_pair {d : ℕ} {γ : ℝ} {w p : ℕ → ℝ} {pos : Fin 4 → ℕ} (r : ℕ)
    (hQ : ((univ.image pos).filter fun i => #(univ.filter fun l => pos l = i) = 2) = {r}) :
    pairCycleCF d γ w p pos =
      (1 - p r) * (if PairMajor pos r then 1 else 0) + p r * hybridSum d γ w pos := by
  rw [pairCycleCF_def, hQ, powerset_singleton_eq, sum_pair (by simp)]
  simp only [PairMajor, hybridSum]
  simp
  split_ifs <;> ring

/-- `Snaq.pairCycleCF` with two positions holding two lineages each. -/
theorem pairCycleCF_two_pairs {d : ℕ} {γ : ℝ} {w p : ℕ → ℝ} {pos : Fin 4 → ℕ} (r s : ℕ)
    (hrs : r ≠ s)
    (hQ : ((univ.image pos).filter fun i => #(univ.filter fun l => pos l = i) = 2) = {r, s}) :
    pairCycleCF d γ w p pos =
      (1 - p r) * (1 - p s) * (if PairMajor pos r ∨ PairMajor pos s then 1 else 0) +
        (1 - p r) * p s * (if PairMajor pos r then 1 else 0) +
        p r * (1 - p s) * (if PairMajor pos s then 1 else 0) + p r * p s * hybridSum d γ w pos := by
  rw [pairCycleCF_def, hQ, sum_powerset_insert (by simpa using hrs), powerset_singleton_eq,
    sum_pair (by simp), sum_pair (by simp)]
  have he : ({r, s} : Finset ℕ).erase s = {r} := by
    rw [erase_insert_of_ne hrs, erase_singleton, insert_empty]
  unfold PairMajor
  by_cases hr : (univ.filter fun l => pos l = r) = {0, 1} ∨
      (univ.filter fun l => pos l = r) = {2, 3} <;>
  by_cases hs : (univ.filter fun l => pos l = s) = {0, 1} ∨
      (univ.filter fun l => pos l = s) = {2, 3} <;>
  simp [hybridSum, hrs, sdiff_singleton_eq_erase, he, hr, hs] <;> ring

/-- `Snaq.hybridSum` with no lineage at position `0`. -/
theorem hybridSum_empty {d : ℕ} {γ : ℝ} {w : ℕ → ℝ} {pos : Fin 4 → ℕ}
    (hH : (univ.filter fun l => pos l = 0) = ∅) :
    hybridSum d γ w pos = pathCF w (posSplit d pos ∅ 0) (posSplit d pos ∅ 1)
      (posSplit d pos ∅ 2) (posSplit d pos ∅ 3) := by
  rw [hybridSum, hH]
  simp

/-- `Snaq.hybridSum` with one lineage `l` at position `0`. -/
theorem hybridSum_single {d : ℕ} {γ : ℝ} {w : ℕ → ℝ} {pos : Fin 4 → ℕ} (l : Fin 4)
    (hH : (univ.filter fun l => pos l = 0) = {l}) :
    hybridSum d γ w pos =
      γ * pathCF w (posSplit d pos {l} 0) (posSplit d pos {l} 1) (posSplit d pos {l} 2)
          (posSplit d pos {l} 3) +
        (1 - γ) * pathCF w (posSplit d pos ∅ 0) (posSplit d pos ∅ 1) (posSplit d pos ∅ 2)
          (posSplit d pos ∅ 3) := by
  rw [hybridSum, hH, powerset_singleton_eq, sum_pair (by simp)]
  simp
  ring

/-- `Snaq.hybridSum` with two lineages `l, l'` at position `0`. -/
theorem hybridSum_pair {d : ℕ} {γ : ℝ} {w : ℕ → ℝ} {pos : Fin 4 → ℕ} (l l' : Fin 4) (hll : l ≠ l')
    (hH : (univ.filter fun l => pos l = 0) = {l, l'}) :
    hybridSum d γ w pos =
      γ ^ 2 * pathCF w (posSplit d pos {l, l'} 0) (posSplit d pos {l, l'} 1)
          (posSplit d pos {l, l'} 2) (posSplit d pos {l, l'} 3) +
        γ * (1 - γ) * pathCF w (posSplit d pos {l} 0) (posSplit d pos {l} 1)
          (posSplit d pos {l} 2) (posSplit d pos {l} 3) +
        γ * (1 - γ) * pathCF w (posSplit d pos {l'} 0) (posSplit d pos {l'} 1)
          (posSplit d pos {l'} 2) (posSplit d pos {l'} 3) +
        (1 - γ) ^ 2 * pathCF w (posSplit d pos ∅ 0) (posSplit d pos ∅ 1) (posSplit d pos ∅ 2)
          (posSplit d pos ∅ 3) := by
  rw [hybridSum, hH, sum_powerset_insert (by simpa using hll), powerset_singleton_eq,
    sum_pair (by simp), sum_pair (by simp)]
  have he : ({l, l'} : Finset (Fin 4)) \ {l} = {l'} := by
    ext m
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro rfl
      exact ⟨Or.inr rfl, Ne.symm hll⟩
  simp [hll, he]
  ring

/-- **The six informative quantities of a 3-cycle with a pair in each component**, from the
inheritance probability `g`, `xₘ = e^{-wₘ}` for the edges of the cycle (`w₀` the hybrid edge of `g`,
`w₂` the other one) and the separations `p₀, p₁, p₂` of the pairs at the positions `0, 1, 2`. With
`E` one of them, the CF of a quartet is `1 - (2/3) E` for its split that keeps the pairs together
and `(1/3) E` for the two others (`Snaq.pairCycleCF_three`). -/
def threeCycleE (g x₀ x₁ x₂ p₀ p₁ p₂ : ℝ) : Fin 6 → ℝ :=
  ![p₁ * (g + (1 - g) * x₁),
    p₂ * ((1 - g) + g * x₁),
    p₁ * p₂ * x₁,
    p₀ * (g ^ 2 * x₀ + (1 - g) ^ 2 * x₂ + g * (1 - g) * (3 - x₁)),
    p₀ * p₁ * (g ^ 2 * x₀ + (1 - g) ^ 2 * x₁ * x₂ + 2 * g * (1 - g)),
    p₀ * p₂ * (g ^ 2 * x₀ * x₁ + (1 - g) ^ 2 * x₂ + 2 * g * (1 - g))]

/-- `Snaq.threeCycleE` from the edge lengths `w` and the separations `p` by position. -/
def threePairE (γ : ℝ) (w p : ℕ → ℝ) : Fin 6 → ℝ :=
  threeCycleE γ (exp (-w 0)) (exp (-w 1)) (exp (-w 2)) (p 0) (p 1) (p 2)

/-- The quartet CF of four lineages at the positions `pos` of a 3-cycle, at most two per position,
from the six quantities `E` (`Snaq.threeCycleE`): the quantity is chosen by the positions that hold
a pair, and the CF is `1 - (2/3) E` if the split `01|23` keeps the pairs together, `(1/3) E`
otherwise. -/
def threePairCF (pos : Fin 4 → ℕ) (E : Fin 6 → ℝ) : ℝ :=
  let Q := (univ.image pos).filter fun i => #(univ.filter fun l => pos l = i) = 2
  let e := if Q = {1} then E 0 else if Q = {2} then E 1 else if Q = {1, 2} then E 2 else
    if Q = {0} then E 3 else if Q = {0, 1} then E 4 else E 5
  if pos 0 = pos 1 ∨ pos 2 = pos 3 then 1 - 2 / 3 * e else 1 / 3 * e

/-- **The quartet CFs of a 3-cycle with at most two lineages per position** are those of
`Snaq.threePairCF`. -/
theorem pairCycleCF_three (γ : ℝ) (w p : ℕ → ℝ) (pos : Fin 4 → ℕ) (hpos : ∀ l, pos l < 3)
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) :
    pairCycleCF 3 γ w p pos = threePairCF pos (threePairE γ w p) := by
  have hp : pos = ![pos 0, pos 1, pos 2, pos 3] := by
    funext l
    fin_cases l <;> rfl
  have t0 := htwo 0
  have t1 := htwo 1
  have t2 := htwo 2
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h3 := hpos 3
  rw [hp] at t0 t1 t2 ⊢
  generalize pos 0 = a at *
  generalize pos 1 = b at *
  generalize pos 2 = c at *
  generalize pos 3 = e at *
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases e <;>
  first
  | (exfalso; revert t0 t1 t2; decide)
  | (first
      | (rw [pairCycleCF_one_pair 0]; rotate_right; decide)
      | (rw [pairCycleCF_one_pair 1]; rotate_right; decide)
      | (rw [pairCycleCF_one_pair 2]; rotate_right; decide)
      | (rw [pairCycleCF_two_pairs 0 1 (by decide)]; rotate_right; decide)
      | (rw [pairCycleCF_two_pairs 0 2 (by decide)]; rotate_right; decide)
      | (rw [pairCycleCF_two_pairs 1 2 (by decide)]; rotate_right; decide)
     first
      | (rw [hybridSum_empty]; rotate_right; decide)
      | (rw [hybridSum_single 0]; rotate_right; decide)
      | (rw [hybridSum_single 1]; rotate_right; decide)
      | (rw [hybridSum_single 2]; rotate_right; decide)
      | (rw [hybridSum_single 3]; rotate_right; decide)
      | (rw [hybridSum_pair 0 1 (by decide)]; rotate_right; decide)
      | (rw [hybridSum_pair 0 2 (by decide)]; rotate_right; decide)
      | (rw [hybridSum_pair 0 3 (by decide)]; rotate_right; decide)
      | (rw [hybridSum_pair 1 2 (by decide)]; rotate_right; decide)
      | (rw [hybridSum_pair 1 3 (by decide)]; rotate_right; decide)
      | (rw [hybridSum_pair 2 3 (by decide)]; rotate_right; decide)
     simp (config := {decide := true}) [posSplit, pathCF, pathLen, threePairCF, threePairE,
       threeCycleE, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Real.exp_add]
     ring)

/-! ### The quartet CFs of the good triangle -/

/-- The cycle of `Snaq.goodTriangle6`. -/
def goodTriangleCycle (θ : Fin 6 → ℝ) (ℓ : ℝ) : (goodTriangle6 θ ℓ).Cycle where
  γ := θ 0
  side₁ := .node (θ 1 / 2) (θ 4) (cherry 2 3) (.hyb (θ 3))
  side₂ := .node (θ 1 / 2) (θ 5) (cherry 4 5) (.hyb (θ 2))
  ℓ := ℓ
  below := cherry 0 1
  mem := by
    unfold goodTriangle6
    simp [Net.subnets]

/-- The top node of the cycle is the root. -/
theorem goodTriangleCycle_top (θ : Fin 6 → ℝ) (ℓ : ℝ) :
    (goodTriangleCycle θ ℓ).top = goodTriangle6 θ ℓ := rfl

/-- The components of the cycle: the cherries `{0, 1}`, `{2, 3}`, `{4, 5}`. -/
theorem goodTriangleCycle_components (θ : Fin 6 → ℝ) (ℓ : ℝ) :
    (goodTriangleCycle θ ℓ).components = [{0, 1}, {2, 3}, {4, 5}] := by
  unfold Net.Cycle.components
  rw [ite_eq_left (goodTriangleCycle_top θ ℓ)]
  simp [goodTriangleCycle, Side.nodes, Net.taxa, cherry, Net.leaves]

/-- The cycle has three nodes. -/
theorem goodTriangleCycle_size (θ : Fin 6 → ℝ) (ℓ : ℝ) : (goodTriangleCycle θ ℓ).size = 3 := by
  rw [Net.Cycle.size, goodTriangleCycle_components]
  rfl

/-- The edges of the cycle: `θ 3` (hybrid edge of `γ`), `θ 1`, `θ 2`. -/
theorem goodTriangleCycle_edgeLen (θ : Fin 6 → ℝ) (ℓ : ℝ) :
    (goodTriangleCycle θ ℓ).edgeLen 0 = θ 3 ∧ (goodTriangleCycle θ ℓ).edgeLen 1 = θ 1 ∧
      (goodTriangleCycle θ ℓ).edgeLen 2 = θ 2 := by
  unfold Net.Cycle.edgeLen Net.Cycle.edges
  rw [ite_eq_left (goodTriangleCycle_top θ ℓ)]
  simp [goodTriangleCycle, Side.nodes, Side.hybLen]

/-- The subnetworks attached to the cycle, with their edges. -/
theorem goodTriangleCycle_pendants (θ : Fin 6 → ℝ) (ℓ : ℝ) :
    cyclePendants (goodTriangleCycle θ ℓ) =
      [some (ℓ, cherry 0 1), some (θ 4, cherry 2 3), some (θ 5, cherry 4 5)] := by
  unfold cyclePendants
  rw [ite_eq_left (goodTriangleCycle_top θ ℓ)]
  simp [goodTriangleCycle, Side.nodes]

/-- The forest at a leaf, for two sampled lineages. -/
private theorem forestDist_leaf_two (s : Fin 2 → Fin 6) (x : Fin 6) :
    (Phylogenetics.Net.leaf x).forestDist s = Pi.single (sampledAt s x) 1 := by
  funext G
  simp [Net.forestDist, Pi.single_apply]

/-- The separation of the two taxa of a cherry with pendant edges `1`, at the top of an edge of
length `b` above it: `e^{-b}`. -/
theorem pairSep_cherry {a a' : Fin 6} (h : a ≠ a') (b : ℝ) :
    pairSep (.tree 1 (.leaf a) 1 (.leaf a')) b a a' = exp (-b) ∧
      pairSep (.tree 1 (.leaf a) 1 (.leaf a')) b a' a = exp (-b) := by
  have h1 : sampledAt ![a, a'] a = {{0}} := by
    ext C
    simp [sampledAt, Fin.exists_fin_two, h, eq_comm]
  have h2 : sampledAt ![a, a'] a' = {{1}} := by
    ext C
    simp [sampledAt, Fin.exists_fin_two, h.symm, eq_comm]
  have h1' : sampledAt ![a', a] a = {{1}} := by
    ext C
    simp [sampledAt, Fin.exists_fin_two, h, eq_comm]
  have h2' : sampledAt ![a', a] a' = {{0}} := by
    ext C
    simp [sampledAt, Fin.exists_fin_two, h.symm, eq_comm]
  have hF1 : IsForest ({{0}} : Finset (Finset (Fin 2))) := by unfold IsForest; decide
  have hF2 : IsForest ({{1}} : Finset (Finset (Fin 2))) := by unfold IsForest; decide
  have hF : IsForest ({{0}, {1}} : Finset (Finset (Fin 2))) := by unfold IsForest; decide
  have hr1 : #(roots ({{0}} : Finset (Finset (Fin 2)))) ≤ 1 := by unfold roots; decide
  have hr2 : #(roots ({{1}} : Finset (Finset (Fin 2)))) ≤ 1 := by unfold roots; decide
  have hr : roots ({{0}, {1}} : Finset (Finset (Fin 2))) = {{0}, {1}} := by unfold roots; decide
  have hfin : Matrix.vecMul (Pi.single ({{0}, {1}} : Finset (Finset (Fin 2))) (1 : ℝ))
      (kingmanTransition b) {{0}, {1}} = exp (-b) := by
    rw [single_vecMul_kingmanTransition_two hF (by decide) hr]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [ite_eq_left trivial, ite_eq_right (by decide)]
    ring
  unfold pairSep
  constructor
  · rw [Net.forestDist, forestDist_leaf_two, forestDist_leaf_two, h1, h2,
      single_vecMul_kingmanTransition hF1 hr1, single_vecMul_kingmanTransition hF2 hr2,
      forestUnion_single_single,
      show ({{0}} ∪ {{1}} : Finset (Finset (Fin 2))) = {{0}, {1}} from by decide, hfin]
  · rw [Net.forestDist, forestDist_leaf_two, forestDist_leaf_two, h1', h2',
      single_vecMul_kingmanTransition hF1 hr1, single_vecMul_kingmanTransition hF2 hr2,
      forestUnion_single_single,
      show ({{1}} ∪ {{0}} : Finset (Finset (Fin 2))) = {{0}, {1}} from by decide, hfin]

/-- The separations of the pairs of `Snaq.goodTriangle6 θ 0` by position: `1` for the hybrid
component (`t₁₂ = 0`), `e^{-θ 4}` and `e^{-θ 5}` for the cherries. -/
def goodTriangleSep (θ : Fin 6 → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 else if i = 1 then exp (-θ 4) else exp (-θ 5)

/-- The separation of two taxa of one component of `Snaq.goodTriangle6 θ 0`. -/
theorem goodTriangleCycle_pairSep (θ : Fin 6 → ℝ) {a b : Fin 6} (hab : a ≠ b)
    (h : (a : ℕ) / 2 = (b : ℕ) / 2) :
    cyclePairSep (goodTriangleCycle θ 0) ((a : ℕ) / 2) a b = goodTriangleSep θ ((a : ℕ) / 2) := by
  unfold cyclePairSep
  rw [goodTriangleCycle_pendants]
  fin_cases a <;> fin_cases b <;> simp at hab h ⊢ <;>
    simp [goodTriangleSep, cherry, (pairSep_cherry (by decide : (0 : Fin 6) ≠ 1) _).1,
      (pairSep_cherry (by decide : (0 : Fin 6) ≠ 1) _).2,
      (pairSep_cherry (by decide : (2 : Fin 6) ≠ 3) _).1,
      (pairSep_cherry (by decide : (2 : Fin 6) ≠ 3) _).2,
      (pairSep_cherry (by decide : (4 : Fin 6) ≠ 5) _).1,
      (pairSep_cherry (by decide : (4 : Fin 6) ≠ 5) _).2]

/-- The six quantities of `Snaq.goodTriangle6 θ 0` (`Snaq.threeCycleE`). -/
def goodTriangleE (θ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  threeCycleE (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) 1 (exp (-θ 4)) (exp (-θ 5))

/-- Four distinct taxa as a map from the lineages. -/
private theorem injective_of_nodup {a b c e : Fin 6} (h : [a, b, c, e].Nodup) :
    Function.Injective ![a, b, c, e] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  obtain ⟨⟨hab, hac, hae⟩, ⟨hbc, hbe⟩, hce⟩ := h
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- **The quartet CFs of the good triangle with `t₁₂ = 0`**: the CF of four distinct taxa is given
by the positions of their components (`x / 2` for the taxon `x`) and the six quantities
`Snaq.goodTriangleE`. -/
theorem goodTriangle_quartetCF (θ : Fin 6 → ℝ) {a b c e : Fin 6} (h : [a, b, c, e].Nodup) :
    (goodTriangle6 θ 0).quartetCF a b c e =
      threePairCF (fun l => ((![a, b, c, e] l : Fin 6) : ℕ) / 2) (goodTriangleE θ) := by
  set x : Fin 4 → Fin 6 := ![a, b, c, e] with hx
  have hxi := injective_of_nodup h
  have hN : (goodTriangle6 θ 0).leaves.Nodup := by
    simp [goodTriangle6, cherry, Net.leaves, Side.leaves]
  have hpos : ∀ l, ((x l : ℕ) / 2) < (goodTriangleCycle θ 0).size := fun l => by
    rw [goodTriangleCycle_size]
    have := (x l).isLt
    omega
  have hmem : ∀ l, x l ∈ (goodTriangleCycle θ 0).component ((x l : ℕ) / 2) := fun l => by
    unfold Net.Cycle.component
    rw [goodTriangleCycle_components]
    generalize x l = y
    fin_cases y <;> decide
  have hcomp : ∀ i : ℕ, #(univ.filter fun j : Fin 6 => (j : ℕ) / 2 = i) ≤ 2 := fun i => by
    rcases lt_or_ge i 3 with hi | hi
    · interval_cases i <;> decide
    · rw [filter_false_of_mem fun j _ => by have := j.isLt; omega]
      simp
  have htwo : ∀ i, #(univ.filter fun l => (x l : ℕ) / 2 = i) ≤ 2 := fun i =>
    (card_le_card_of_injOn x (fun l hl => by simpa using hl) hxi.injOn).trans (hcomp i)
  have hcf := quartetCF_eq_pairCycleCF (goodTriangle6 θ 0) hN (goodTriangleCycle θ 0) x hxi
    (fun l => (x l : ℕ) / 2) hpos hmem htwo (goodTriangleSep θ) (fun l l' hll hpp => by
      rw [goodTriangleCycle_pairSep θ (hxi.ne (ne_of_lt hll)) hpp])
  have hE : threePairE (θ 0) (goodTriangleCycle θ 0).edgeLen (goodTriangleSep θ) =
      goodTriangleE θ := by
    obtain ⟨e0, e1, e2⟩ := goodTriangleCycle_edgeLen θ 0
    simp only [threePairE, goodTriangleE, goodTriangleSep, e0, e1, e2]
    simp
  have : (goodTriangle6 θ 0).quartetCF a b c e = (goodTriangle6 θ 0).quartetCF (x 0) (x 1) (x 2)
      (x 3) := rfl
  rw [this, hcf, goodTriangleCycle_size]
  rw [show (goodTriangleCycle θ 0).γ = θ 0 from rfl, pairCycleCF_three _ _ _ _ (fun l => by
    have := (x l).isLt
    omega) htwo, hE]

/-- The taxa of `Snaq.goodTriangle6 θ 0` are `0, …, 5`. -/
theorem goodTriangle_mem_taxa (θ : Fin 6 → ℝ) (a : Fin 6) : a ∈ (goodTriangle6 θ 0).taxa := by
  simp only [Net.taxa, goodTriangle6, cherry, Net.leaves, Side.leaves, List.toFinset]
  fin_cases a <;> decide

/-- **Two good triangles with `t₁₂ = 0` have the same quartet CFs exactly when they have the same
six quantities** `Snaq.goodTriangleE`. -/
theorem goodTriangle_sameCFs_iff (θ θ' : Fin 6 → ℝ) :
    SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0) ↔ goodTriangleE θ' = goodTriangleE θ := by
  constructor
  · rintro ⟨-, h⟩
    have key : ∀ a b c e : Fin 6, [a, b, c, e].Nodup →
        threePairCF (fun l => ((![a, b, c, e] l : Fin 6) : ℕ) / 2) (goodTriangleE θ) =
          threePairCF (fun l => ((![a, b, c, e] l : Fin 6) : ℕ) / 2) (goodTriangleE θ') :=
      fun a b c e hn => by
        rw [← goodTriangle_quartetCF θ hn, ← goodTriangle_quartetCF θ' hn]
        exact h a (goodTriangle_mem_taxa θ a) b (goodTriangle_mem_taxa θ b)
          c (goodTriangle_mem_taxa θ c) e (goodTriangle_mem_taxa θ e) hn
    have k0 := key 2 3 0 4 (by decide)
    have k1 := key 4 5 0 2 (by decide)
    have k2 := key 2 3 4 5 (by decide)
    have k3 := key 0 1 2 4 (by decide)
    have k4 := key 0 1 2 3 (by decide)
    have k5 := key 0 1 4 5 (by decide)
    simp (config := {decide := true}) only [threePairCF] at k0 k1 k2 k3 k4 k5
    funext i
    fin_cases i
    · simp at k0 ⊢; linarith
    · simp at k1 ⊢; linarith
    · simp at k2 ⊢; linarith
    · simp at k3 ⊢; linarith
    · simp at k4 ⊢; linarith
    · simp at k5 ⊢; linarith
  · intro hE
    refine ⟨rfl, fun a _ b _ c _ e _ hn => ?_⟩
    rw [goodTriangle_quartetCF θ hn, goodTriangle_quartetCF θ' hn, hE]

/-! ### Not identifiable, and 2-to-1 -/

/-- **E5: with `t₁₂ = 0` the six other parameters of a good triangle are not identifiable**
(`snaq:practical`; refutes the main text's "we enforced `t₁₂ = 0` to make the other 6 parameters
identifiable" and the caption of Fig. 5, in the main text's sense of generic identifiability,
uniqueness off a set of measure zero, l. 612-615): on a nonempty open set of parameters, another
parameter vector gives the same quartet CFs. S1 Text, §3.1, takes finitely many solutions to mean
generic identifiability (E11); in that sense its "6 of them are identifiable if the remaining
parameter is known" (§3.2) holds, the map being 2-to-1 (`Snaq.goodTriangle_two_to_one`). -/
theorem goodTriangle_not_identifiable :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ θ ∈ U, GoodTriangleParam θ ∧
      ∃ θ', θ' ≠ θ ∧ GoodTriangleParam θ' ∧ SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0) := by
  sorry

/-- **The good triangle with `t₁₂ = 0` is 2-to-1** (`snaq:practical`, the corrected statement;
Allman, Baños, Garrote-López and Rhodes 2024, §6, "our computations (not shown) indicate that this
parameterization of CFs is 2-to-1"): if two parameter vectors give the same quartet CFs, their
inheritance probabilities are equal or related by `goodTriangleGamma` (where its denominator does
not vanish). -/
theorem goodTriangle_two_to_one (θ θ' : Fin 6 → ℝ) (hθ : GoodTriangleParam θ)
    (hθ' : GoodTriangleParam θ')
    (hD : goodTriangleDen (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) ≠ 0)
    (h : SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0)) :
    θ' 0 = θ 0 ∨ θ' 0 = goodTriangleGamma (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) := by
  sorry

/-- **In the good triangle with `t₁₂ = 0` the inheritance probability determines the other
parameters** (`snaq:practical`, the corrected statement): two parameter vectors with the same
quartet CFs and the same `γ` are equal. -/
theorem goodTriangle_eq_of_gamma (θ θ' : Fin 6 → ℝ) (hθ : GoodTriangleParam θ)
    (hθ' : GoodTriangleParam θ') (hγ : θ' 0 = θ 0)
    (h : SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0)) : θ' = θ := by
  sorry

end Snaq
