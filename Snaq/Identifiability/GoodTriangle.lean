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
(`Snaq.goodTriangle_sameCFs_iff`).

For another parameter vector `(G, X₀, X₁, X₂, P₁, P₂)` with the same `E1, …, E6`, the pair
`(G, X₁)` satisfies a relation `R₁ = 0` (from `E1, E2, E3`) and a relation `R₂ = 0` (from all
six); eliminating `X₁` leaves `(g - G) · Lin(G) = 0`, where `Lin` is linear in `G` with root
`Snaq.goodTriangleGamma` (`Snaq.goodTriangle_resultant`). With `G = g`, `R₁` leaves `X₁ = x₁` in
`(0, 1)` and the other parameters follow linearly.

With `G = goodTriangleGamma`, the same relations give the other parameter vector
(`Snaq.goodTriangleInv`), which is a parameter vector near the point `(γ, x₀, x₁, x₂, p₁, p₂) =
(67/100, 81/100, 69/100, 67/100, 3/4, 17/20)` (`Snaq.goodTrianglePoint`); there it is
`(72124591/94216300, 51127633/59607100, 57408575/86615628, 15071603/32972700, 165297/226100,
380817/419500)`. -/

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
theorem pairCycleCF_of_pairs_eq_singleton {d : ℕ} {γ : ℝ} {w p : ℕ → ℝ} {pos : Fin 4 → ℕ} (r : ℕ)
    (hQ : ((univ.image pos).filter fun i => #(univ.filter fun l => pos l = i) = 2) = {r}) :
    pairCycleCF d γ w p pos =
      (1 - p r) * (if PairMajor pos r then 1 else 0) + p r * hybridSum d γ w pos := by
  rw [pairCycleCF_def, hQ, powerset_singleton_eq, sum_pair (by simp)]
  simp only [PairMajor, hybridSum]
  simp
  split_ifs <;> ring

/-- `Snaq.pairCycleCF` with two positions holding two lineages each. -/
theorem pairCycleCF_of_pairs_eq_pair {d : ℕ} {γ : ℝ} {w p : ℕ → ℝ} {pos : Fin 4 → ℕ} (r s : ℕ)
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
      | (rw [pairCycleCF_of_pairs_eq_singleton 0]; rotate_right; decide)
      | (rw [pairCycleCF_of_pairs_eq_singleton 1]; rotate_right; decide)
      | (rw [pairCycleCF_of_pairs_eq_singleton 2]; rotate_right; decide)
      | (rw [pairCycleCF_of_pairs_eq_pair 0 1 (by decide)]; rotate_right; decide)
      | (rw [pairCycleCF_of_pairs_eq_pair 0 2 (by decide)]; rotate_right; decide)
      | (rw [pairCycleCF_of_pairs_eq_pair 1 2 (by decide)]; rotate_right; decide)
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
theorem pairSep_unitCherry {a a' : Fin 6} (h : a ≠ a') (b : ℝ) :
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
    simp [goodTriangleSep, cherry, (pairSep_unitCherry (by decide : (0 : Fin 6) ≠ 1) _).1,
      (pairSep_unitCherry (by decide : (0 : Fin 6) ≠ 1) _).2,
      (pairSep_unitCherry (by decide : (2 : Fin 6) ≠ 3) _).1,
      (pairSep_unitCherry (by decide : (2 : Fin 6) ≠ 3) _).2,
      (pairSep_unitCherry (by decide : (4 : Fin 6) ≠ 5) _).1,
      (pairSep_unitCherry (by decide : (4 : Fin 6) ≠ 5) _).2]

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

/-! ### Eliminating the parameters

Write `A₀ = g + (1 - g) x₁`, `B₀ = (1 - g) + g x₁` for the parameter vector
`(g, x₀, x₁, x₂, p₁, p₂)` and `A = G + (1 - G) X`, `B = (1 - G) + G X` for another one,
`(G, X₀, X, X₂, P₁, P₂)`. If the two have the same `E1, E2, E3`, then `E1 E2 X = E3 A B`, which
is `p₁ p₂ R₁ = 0`; if they have the same `E1, …, E6`, then
`E5 A E2 + E6 B E1 = (4 G (1 - G) + (1 + X)(E4 - G (1 - G)(3 - X))) E1 E2`, which is
`p₁ p₂ R₂ = 0` (`Snaq.goodTriangle_R_of_E`). Eliminating `X` between `R₁` and `R₂`
(`Snaq.goodTriangle_T_eq`, `Snaq.goodTriangle_S_eq`) leaves `(g - G) · Lin(G) = 0`. -/

/-- The relation `R₁` between the inheritance probability `G` and `X = e^{-t₀}` of a parameter
vector with the `E1, E2, E3` of `(g, x₁, …)`. -/
def goodTriangleR1 (g x₁ G X : ℝ) : ℝ :=
  G * (1 - G) * x₁ * (1 - X) ^ 2 - g * (1 - g) * (1 - x₁) ^ 2 * X

/-- The relation `R₂` between the inheritance probability `G` and `X = e^{-t₀}` of a parameter
vector with the `E1, …, E6` of `(g, x₀, x₁, x₂, …)`. -/
def goodTriangleR2 (g x₀ x₁ x₂ G X : ℝ) : ℝ :=
  (g ^ 2 * x₀ + (1 - g) ^ 2 * x₁ * x₂ + 2 * g * (1 - g)) * (G + (1 - G) * X) *
      ((1 - g) + g * x₁) +
    (g ^ 2 * x₀ * x₁ + (1 - g) ^ 2 * x₂ + 2 * g * (1 - g)) * ((1 - G) + G * X) *
      (g + (1 - g) * x₁) -
    (4 * (G * (1 - G)) + (1 + X) * ((g ^ 2 * x₀ + (1 - g) ^ 2 * x₂ + g * (1 - g) * (3 - x₁)) -
      G * (1 - G) * (3 - X))) * (g + (1 - g) * x₁) * ((1 - g) + g * x₁)

/-- The coefficient of `X` in `x₁ R₂ + A₀ B₀ R₁`, divided by `g (g - 1)(x₁ - 1)`. -/
def goodTriangleL1 (g x₀ x₁ x₂ G : ℝ) : ℝ :=
  G * (-g * x₀ * x₁ ^ 2 - g * x₀ * x₁ - g * x₁ ^ 2 * x₂ - g * x₁ * x₂ + 4 * g * x₁ + x₁ ^ 2 * x₂ +
    x₁ * x₂ - 2 * x₁) + g ^ 2 * x₀ * x₁ ^ 2 - g ^ 2 * x₀ * x₁ + g ^ 2 * x₁ ^ 2 * x₂ -
    g ^ 2 * x₁ ^ 2 - g ^ 2 * x₁ * x₂ + g ^ 2 + g * x₀ * x₁ - g * x₁ ^ 2 * x₂ + g * x₁ ^ 2 +
    2 * g * x₁ * x₂ - 2 * g * x₁ - g - x₁ * x₂ + x₁

/-- The constant coefficient of `x₁ R₂ + A₀ B₀ R₁` in `X`, divided by `g x₁ (g - 1)(x₁ - 1)`. -/
def goodTriangleL0 (g x₀ x₁ x₂ G : ℝ) : ℝ :=
  G * (g * x₀ * x₁ + g * x₀ + g * x₁ * x₂ + g * x₂ - 4 * g - x₁ * x₂ - x₂ + 2) +
    g ^ 2 * x₀ * x₁ - g ^ 2 * x₀ + g ^ 2 * x₁ ^ 2 + g ^ 2 * x₁ * x₂ - 4 * g ^ 2 * x₁ -
    g ^ 2 * x₂ + 3 * g ^ 2 - g * x₀ * x₁ - g * x₁ ^ 2 - 2 * g * x₁ * x₂ + 4 * g * x₁ + g * x₂ - g +
    x₁ * x₂ - x₁

/-- The factor of the resultant that is linear in `G`, with root `Snaq.goodTriangleGamma`. -/
def goodTriangleLin (g x₀ x₁ x₂ G : ℝ) : ℝ :=
  goodTriangleDen g x₀ x₁ x₂ * G + (g - 1) * (g * x₀ + g * x₁ + g * x₂ - 3 * g - x₂ + 1) *
      (g * x₀ * x₁ + g * x₁ * x₂ - g * x₁ - g - x₁ * x₂ + x₁)

/-- `x₁ R₂ + A₀ B₀ R₁` is linear in `X`. -/
theorem goodTriangle_T_eq (g x₀ x₁ x₂ G X : ℝ) :
    x₁ * goodTriangleR2 g x₀ x₁ x₂ G X +
        (g + (1 - g) * x₁) * ((1 - g) + g * x₁) * goodTriangleR1 g x₁ G X =
      g * (g - 1) * (x₁ - 1) *
        (goodTriangleL1 g x₀ x₁ x₂ G * X + x₁ * goodTriangleL0 g x₀ x₁ x₂ G) := by
  unfold goodTriangleR1 goodTriangleR2 goodTriangleL1 goodTriangleL0
  ring

/-- **The resultant of `R₁` and `R₂` in `X`**: `L₁² R₁` is `(g - G) · Lin(G)` times a factor in
`g, x₁`, plus a multiple of `L₁ X + x₁ L₀`. -/
theorem goodTriangle_S_eq (g x₀ x₁ x₂ G X : ℝ) :
    goodTriangleL1 g x₀ x₁ x₂ G ^ 2 * goodTriangleR1 g x₁ G X =
      (g - G) * goodTriangleLin g x₀ x₁ x₂ G *
          (-x₁ * (x₁ - 1) ^ 2 * (g * x₁ - g + 1) * (g * x₁ - g - x₁)) +
        (goodTriangleL1 g x₀ x₁ x₂ G * X + x₁ * goodTriangleL0 g x₀ x₁ x₂ G) *
          (G * (1 - G) * x₁ *
              (goodTriangleL1 g x₀ x₁ x₂ G * X - x₁ * goodTriangleL0 g x₀ x₁ x₂ G) -
            (2 * (G * (1 - G)) * x₁ + g * (1 - g) * (1 - x₁) ^ 2) *
              goodTriangleL1 g x₀ x₁ x₂ G) := by
  unfold goodTriangleR1 goodTriangleL1 goodTriangleL0 goodTriangleLin goodTriangleDen
  ring

/-- The six equations of two parameter vectors with the same `E1, …, E6`. -/
theorem threeCycleE_eq_iff {g x₀ x₁ x₂ p₁ p₂ G X₀ X₁ X₂ P₁ P₂ : ℝ} :
    threeCycleE G X₀ X₁ X₂ 1 P₁ P₂ = threeCycleE g x₀ x₁ x₂ 1 p₁ p₂ ↔
      P₁ * (G + (1 - G) * X₁) = p₁ * (g + (1 - g) * x₁) ∧
      P₂ * ((1 - G) + G * X₁) = p₂ * ((1 - g) + g * x₁) ∧
      P₁ * P₂ * X₁ = p₁ * p₂ * x₁ ∧
      G ^ 2 * X₀ + (1 - G) ^ 2 * X₂ + G * (1 - G) * (3 - X₁) =
        g ^ 2 * x₀ + (1 - g) ^ 2 * x₂ + g * (1 - g) * (3 - x₁) ∧
      P₁ * (G ^ 2 * X₀ + (1 - G) ^ 2 * X₁ * X₂ + 2 * G * (1 - G)) =
        p₁ * (g ^ 2 * x₀ + (1 - g) ^ 2 * x₁ * x₂ + 2 * g * (1 - g)) ∧
      P₂ * (G ^ 2 * X₀ * X₁ + (1 - G) ^ 2 * X₂ + 2 * G * (1 - G)) =
        p₂ * (g ^ 2 * x₀ * x₁ + (1 - g) ^ 2 * x₂ + 2 * g * (1 - g)) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    simp only [threeCycleE, one_mul] at h0 h1 h2 h3 h4 h5
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    funext i
    fin_cases i <;> simp [threeCycleE, h0, h1, h2, h3, h4, h5]

/-- **Two parameter vectors with the same `E1, …, E6` satisfy `R₁ = 0` and `R₂ = 0`.** -/
theorem goodTriangle_R_of_E {g x₀ x₁ x₂ p₁ p₂ G X₀ X₁ X₂ P₁ P₂ : ℝ} (hp₁ : p₁ ≠ 0)
    (hp₂ : p₂ ≠ 0) (h : threeCycleE G X₀ X₁ X₂ 1 P₁ P₂ = threeCycleE g x₀ x₁ x₂ 1 p₁ p₂) :
    goodTriangleR1 g x₁ G X₁ = 0 ∧ goodTriangleR2 g x₀ x₁ x₂ G X₁ = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := threeCycleE_eq_iff.1 h
  have hp : p₁ * p₂ ≠ 0 := mul_ne_zero hp₁ hp₂
  have e1 : p₁ * p₂ * goodTriangleR1 g x₁ G X₁ = 0 := by
    unfold goodTriangleR1
    linear_combination (-((G + (1 - G) * X₁) * ((1 - G) + G * X₁))) * h2 +
      (X₁ * P₂ * ((1 - G) + G * X₁)) * h0 + (X₁ * p₁ * (g + (1 - g) * x₁)) * h1
  have e2 : p₁ * p₂ * goodTriangleR2 g x₀ x₁ x₂ G X₁ = 0 := by
    unfold goodTriangleR2
    linear_combination
      (-((G + (1 - G) * X₁) * (p₂ * ((1 - g) + g * x₁)))) * h4 +
      (-((G + (1 - G) * X₁) * (P₁ * (G ^ 2 * X₀ + (1 - G) ^ 2 * X₁ * X₂ + 2 * G * (1 - G)))) +
        (4 * (G * (1 - G)) + (1 + X₁) * (G ^ 2 * X₀ + (1 - G) ^ 2 * X₂)) *
          (P₁ * (G + (1 - G) * X₁))) * h1 +
      (-(((1 - G) + G * X₁) * (p₁ * (g + (1 - g) * x₁)))) * h5 +
      (-(((1 - G) + G * X₁) * (P₂ * (G ^ 2 * X₀ * X₁ + (1 - G) ^ 2 * X₂ + 2 * G * (1 - G)))) +
        (4 * (G * (1 - G)) + (1 + X₁) * (G ^ 2 * X₀ + (1 - G) ^ 2 * X₂)) *
          (p₂ * ((1 - g) + g * x₁))) * h0 +
      ((1 + X₁) * (p₁ * (g + (1 - g) * x₁)) * (p₂ * ((1 - g) + g * x₁))) * h3
  exact ⟨(mul_eq_zero.1 e1).resolve_left hp, (mul_eq_zero.1 e2).resolve_left hp⟩

/-- The factor of the resultant in `g, x₁` alone does not vanish. -/
theorem goodTriangle_factor_ne_zero {g x₁ : ℝ} (hg : 0 < g) (hg1 : g < 1) (hx : 0 < x₁)
    (hx1 : x₁ < 1) : -x₁ * (x₁ - 1) ^ 2 * (g * x₁ - g + 1) * (g * x₁ - g - x₁) ≠ 0 := by
  have h1 : 0 < g * x₁ - g + 1 := by nlinarith
  have h2 : g * x₁ - g - x₁ < 0 := by nlinarith
  have h3 : (x₁ - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) h3) h1.ne') h2.ne

/-- **The resultant**: if `(G, X)` satisfy `R₁ = R₂ = 0` for a parameter vector `(g, x₀, x₁, x₂)`
with `g ∈ (0, 1)` and `x₁ ∈ (0, 1)`, then `G = g` or `Lin(G) = 0`. -/
theorem goodTriangle_resultant {g x₀ x₁ x₂ G X : ℝ} (hg : 0 < g) (hg1 : g < 1) (hx : 0 < x₁)
    (hx1 : x₁ < 1) (h1 : goodTriangleR1 g x₁ G X = 0) (h2 : goodTriangleR2 g x₀ x₁ x₂ G X = 0) :
    (g - G) * goodTriangleLin g x₀ x₁ x₂ G = 0 := by
  have hT : goodTriangleL1 g x₀ x₁ x₂ G * X + x₁ * goodTriangleL0 g x₀ x₁ x₂ G = 0 := by
    have h := goodTriangle_T_eq g x₀ x₁ x₂ G X
    rw [h1, h2, mul_zero, mul_zero, add_zero] at h
    have hne : g * (g - 1) * (x₁ - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hg.ne' (by linarith)) (by linarith)
    exact (mul_eq_zero.1 h.symm).resolve_left hne
  have h := goodTriangle_S_eq g x₀ x₁ x₂ G X
  rw [h1, hT, mul_zero, zero_mul, add_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_right (goodTriangle_factor_ne_zero hg hg1 hx hx1)

/-- At a root of `Lin`, the root `X` of `L₁ X + x₁ L₀` satisfies `R₁ = R₂ = 0`. -/
theorem goodTriangle_R_of_Lin {g x₀ x₁ x₂ G X : ℝ} (hx : x₁ ≠ 0)
    (hL1 : goodTriangleL1 g x₀ x₁ x₂ G ≠ 0) (hLin : goodTriangleLin g x₀ x₁ x₂ G = 0)
    (hT : goodTriangleL1 g x₀ x₁ x₂ G * X + x₁ * goodTriangleL0 g x₀ x₁ x₂ G = 0) :
    goodTriangleR1 g x₁ G X = 0 ∧ goodTriangleR2 g x₀ x₁ x₂ G X = 0 := by
  have hS := goodTriangle_S_eq g x₀ x₁ x₂ G X
  rw [hLin, hT, mul_zero, zero_mul, zero_mul, add_zero] at hS
  have h1 : goodTriangleR1 g x₁ G X = 0 :=
    (mul_eq_zero.1 hS).resolve_left (pow_ne_zero 2 hL1)
  have hT' := goodTriangle_T_eq g x₀ x₁ x₂ G X
  rw [h1, hT, mul_zero, mul_zero, add_zero] at hT'
  exact ⟨h1, (mul_eq_zero.1 hT').resolve_left hx⟩

/-! ### The other parameter vector

From `(g, x₀, x₁, x₂, p₁, p₂)`, the other parameter vector with the same `E1, …, E6`: the
inheritance probability `G = goodTriangleGamma`, the root `X` of `L₁ X + x₁ L₀`, then `P₁, P₂`
from `E1, E2`, and `(1 - G)² X₂`, `G² X₀` from `E4` and `E5`, which are linear in them. -/

/-- `e^{-t₀}` of the other parameter vector: the root of `L₁ X + x₁ L₀`. -/
def goodTriangleInvX (g x₀ x₁ x₂ G : ℝ) : ℝ :=
  -(x₁ * goodTriangleL0 g x₀ x₁ x₂ G) / goodTriangleL1 g x₀ x₁ x₂ G

/-- `e^{-t₁₀}` of the other parameter vector, from `E1`. -/
def goodTriangleInvP₁ (g x₁ p₁ G X : ℝ) : ℝ := p₁ * (g + (1 - g) * x₁) / (G + (1 - G) * X)

/-- `e^{-t₁₁}` of the other parameter vector, from `E2`. -/
def goodTriangleInvP₂ (g x₁ p₂ G X : ℝ) : ℝ := p₂ * ((1 - g) + g * x₁) / ((1 - G) + G * X)

/-- `(1 - G)² X₂` of the other parameter vector, times `A₀ (1 - X)`. -/
def goodTriangleInvNum (g x₀ x₁ x₂ G X : ℝ) : ℝ :=
  (g ^ 2 * x₀ + (1 - g) ^ 2 * x₂ + g * (1 - g) * (3 - x₁)) * (g + (1 - g) * x₁) -
    G * (1 - G) * (1 - X) * (g + (1 - g) * x₁) -
    (g ^ 2 * x₀ + (1 - g) ^ 2 * x₁ * x₂ + 2 * g * (1 - g)) * (G + (1 - G) * X)

/-- `e^{-t₁}` of the other parameter vector, from `E4` and `E5`. -/
def goodTriangleInvX₂ (g x₀ x₁ x₂ G X : ℝ) : ℝ :=
  goodTriangleInvNum g x₀ x₁ x₂ G X / ((g + (1 - g) * x₁) * (1 - X) * (1 - G) ^ 2)

/-- `e^{-t₂}` of the other parameter vector, from `E4` and `E5`. -/
def goodTriangleInvX₀ (g x₀ x₁ x₂ G X : ℝ) : ℝ :=
  ((g ^ 2 * x₀ + (1 - g) ^ 2 * x₂ + g * (1 - g) * (3 - x₁) - G * (1 - G) * (3 - X)) *
      (g + (1 - g) * x₁) * (1 - X) - goodTriangleInvNum g x₀ x₁ x₂ G X) /
    ((g + (1 - g) * x₁) * (1 - X) * G ^ 2)

/-- **The other parameter vector has the same `E1, …, E6`** when `(G, X)` satisfy `R₁ = R₂ = 0`. -/
theorem goodTriangle_E_inv {g x₀ x₁ x₂ p₁ p₂ G X : ℝ} (hR1 : goodTriangleR1 g x₁ G X = 0)
    (hR2 : goodTriangleR2 g x₀ x₁ x₂ G X = 0) (hA : G + (1 - G) * X ≠ 0)
    (hB : (1 - G) + G * X ≠ 0) (hA₀ : g + (1 - g) * x₁ ≠ 0) (hX : 1 - X ≠ 0) (hG : G ≠ 0)
    (hG₁ : 1 - G ≠ 0) :
    threeCycleE G (goodTriangleInvX₀ g x₀ x₁ x₂ G X) X (goodTriangleInvX₂ g x₀ x₁ x₂ G X) 1
        (goodTriangleInvP₁ g x₁ p₁ G X) (goodTriangleInvP₂ g x₁ p₂ G X) =
      threeCycleE g x₀ x₁ x₂ 1 p₁ p₂ := by
  -- `G² X₀ + (1 - G)² X X₂ + 2 G (1 - G)` and `G² X₀ X + (1 - G)² X₂ + 2 G (1 - G)`, times `A₀`
  have hV : (G ^ 2 * goodTriangleInvX₀ g x₀ x₁ x₂ G X +
      (1 - G) ^ 2 * X * goodTriangleInvX₂ g x₀ x₁ x₂ G X + 2 * G * (1 - G)) *
        (g + (1 - g) * x₁) =
      (g ^ 2 * x₀ + (1 - g) ^ 2 * x₁ * x₂ + 2 * g * (1 - g)) * (G + (1 - G) * X) := by
    unfold goodTriangleInvX₀ goodTriangleInvX₂ goodTriangleInvNum
    field_simp
    ring
  have hW : (G ^ 2 * goodTriangleInvX₀ g x₀ x₁ x₂ G X * X +
      (1 - G) ^ 2 * goodTriangleInvX₂ g x₀ x₁ x₂ G X + 2 * G * (1 - G)) *
        (g + (1 - g) * x₁) =
      (g ^ 2 * x₀ + (1 - g) ^ 2 * x₂ + g * (1 - g) * (3 - x₁) - G * (1 - G) * (3 - X)) *
          (1 + X) * (g + (1 - g) * x₁) + 4 * (G * (1 - G)) * (g + (1 - g) * x₁) -
        (g ^ 2 * x₀ + (1 - g) ^ 2 * x₁ * x₂ + 2 * g * (1 - g)) * (G + (1 - G) * X) := by
    unfold goodTriangleInvX₀ goodTriangleInvX₂ goodTriangleInvNum
    field_simp
    ring
  refine threeCycleE_eq_iff.2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold goodTriangleInvP₁
    field_simp
  · unfold goodTriangleInvP₂
    field_simp
  · unfold goodTriangleInvP₁ goodTriangleInvP₂
    field_simp
    unfold goodTriangleR1 at hR1
    linear_combination (-(p₁ * p₂)) * hR1
  · unfold goodTriangleInvX₀ goodTriangleInvX₂ goodTriangleInvNum
    field_simp
    ring
  · unfold goodTriangleInvP₁
    rw [div_mul_eq_mul_div, div_eq_iff hA]
    linear_combination p₁ * hV
  · unfold goodTriangleInvP₂
    rw [div_mul_eq_mul_div, div_eq_iff hB]
    have h : ((1 - g) + g * x₁) *
        (G ^ 2 * goodTriangleInvX₀ g x₀ x₁ x₂ G X * X +
          (1 - G) ^ 2 * goodTriangleInvX₂ g x₀ x₁ x₂ G X + 2 * G * (1 - G)) *
          (g + (1 - g) * x₁) =
        (g ^ 2 * x₀ * x₁ + (1 - g) ^ 2 * x₂ + 2 * g * (1 - g)) * ((1 - G) + G * X) *
          (g + (1 - g) * x₁) := by
      rw [mul_assoc, hW]
      unfold goodTriangleR2 at hR2
      linear_combination (-1) * hR2
    have h' := mul_right_cancel₀ hA₀ h
    linear_combination p₂ * h'

/-- The inheritance probability of the other parameter vector of `θ`. -/
def goodTriangleInvGamma (θ : Fin 6 → ℝ) : ℝ :=
  goodTriangleGamma (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2))

/-- `e^{-t₀}` of the other parameter vector of `θ`. -/
def goodTriangleInvT (θ : Fin 6 → ℝ) : ℝ :=
  goodTriangleInvX (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) (goodTriangleInvGamma θ)

/-- **The other parameter vector of the good triangle with `t₁₂ = 0`**, with the quartet CFs of `θ`
where it is a parameter vector (`Snaq.goodTriangle_inv_spec`). -/
def goodTriangleInv (θ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![goodTriangleInvGamma θ, -log (goodTriangleInvT θ),
    -log (goodTriangleInvX₂ (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) (goodTriangleInvGamma θ)
      (goodTriangleInvT θ)),
    -log (goodTriangleInvX₀ (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) (goodTriangleInvGamma θ)
      (goodTriangleInvT θ)),
    -log (goodTriangleInvP₁ (θ 0) (exp (-θ 1)) (exp (-θ 4)) (goodTriangleInvGamma θ)
      (goodTriangleInvT θ)),
    -log (goodTriangleInvP₂ (θ 0) (exp (-θ 1)) (exp (-θ 5)) (goodTriangleInvGamma θ)
      (goodTriangleInvT θ))]

/-- **The other parameter vector has the quartet CFs of `θ`** and is a parameter vector, when its
coordinates `G` and `e^{-t}` lie in `(0, 1)` and `goodTriangleDen`, `L₁` do not vanish. -/
theorem goodTriangle_inv_spec {θ : Fin 6 → ℝ} (hθ : GoodTriangleParam θ)
    (hD : goodTriangleDen (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) ≠ 0)
    (hL : goodTriangleL1 (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) (goodTriangleInvGamma θ) ≠ 0)
    (hG : goodTriangleInvGamma θ ∈ Set.Ioo 0 1) (hT : goodTriangleInvT θ ∈ Set.Ioo 0 1)
    (hX₂ : goodTriangleInvX₂ (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) (goodTriangleInvGamma θ)
      (goodTriangleInvT θ) ∈ Set.Ioo 0 1)
    (hX₀ : goodTriangleInvX₀ (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) (goodTriangleInvGamma θ)
      (goodTriangleInvT θ) ∈ Set.Ioo 0 1)
    (hP₁ : goodTriangleInvP₁ (θ 0) (exp (-θ 1)) (exp (-θ 4)) (goodTriangleInvGamma θ)
      (goodTriangleInvT θ) ∈ Set.Ioo 0 1)
    (hP₂ : goodTriangleInvP₂ (θ 0) (exp (-θ 1)) (exp (-θ 5)) (goodTriangleInvGamma θ)
      (goodTriangleInvT θ) ∈ Set.Ioo 0 1) :
    GoodTriangleParam (goodTriangleInv θ) ∧
      SameCFs (goodTriangle6 θ 0) (goodTriangle6 (goodTriangleInv θ) 0) := by
  have hneg : ∀ y : ℝ, y ∈ Set.Ioo 0 1 → 0 < -log y := fun y hy => neg_pos.2 (log_neg hy.1 hy.2)
  refine ⟨⟨hG.2, fun i => ?_⟩, (goodTriangle_sameCFs_iff θ _).2 ?_⟩
  · fin_cases i
    · exact hG.1
    · exact hneg _ hT
    · exact hneg _ hX₂
    · exact hneg _ hX₀
    · exact hneg _ hP₁
    · exact hneg _ hP₂
  have hE : goodTriangleE (goodTriangleInv θ) =
      threeCycleE (goodTriangleInvGamma θ)
        (goodTriangleInvX₀ (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) (goodTriangleInvGamma θ)
          (goodTriangleInvT θ)) (goodTriangleInvT θ)
        (goodTriangleInvX₂ (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) (goodTriangleInvGamma θ)
          (goodTriangleInvT θ)) 1
        (goodTriangleInvP₁ (θ 0) (exp (-θ 1)) (exp (-θ 4)) (goodTriangleInvGamma θ)
          (goodTriangleInvT θ))
        (goodTriangleInvP₂ (θ 0) (exp (-θ 1)) (exp (-θ 5)) (goodTriangleInvGamma θ)
          (goodTriangleInvT θ)) := by
    simp only [goodTriangleE, goodTriangleInv, Matrix.cons_val, neg_neg]
    rw [exp_log hT.1, exp_log hX₂.1, exp_log hX₀.1, exp_log hP₁.1, exp_log hP₂.1]
  rw [hE]
  have hg0 : 0 < θ 0 := hθ.2 0
  have hg1 : θ 0 < 1 := hθ.1
  have hx : 0 < exp (-θ 1) := exp_pos _
  have hLin : goodTriangleLin (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2))
      (goodTriangleInvGamma θ) = 0 := by
    unfold goodTriangleLin goodTriangleInvGamma goodTriangleGamma
    field_simp
    ring
  have hTeq : goodTriangleL1 (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) (goodTriangleInvGamma θ) *
      goodTriangleInvT θ + exp (-θ 1) *
        goodTriangleL0 (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) (goodTriangleInvGamma θ) =
      0 := by
    unfold goodTriangleInvT goodTriangleInvX
    field_simp
    ring
  obtain ⟨hR1, hR2⟩ := goodTriangle_R_of_Lin hx.ne' hL hLin hTeq
  have hT0 := hT.1
  have hT1 := hT.2
  have hG0 := hG.1
  have hG1 := hG.2
  exact goodTriangle_E_inv hR1 hR2 (by nlinarith) (by nlinarith) (by nlinarith) (by linarith)
    hG0.ne' (by linarith)

/-! ### Near the point `(67/100, 81/100, 69/100, 67/100, 3/4, 17/20)` -/

/-- The parameter vector with `(γ, e^{-t₂}, e^{-t₀}, e^{-t₁}, e^{-t₁₀}, e^{-t₁₁}) =
(67/100, 81/100, 69/100, 67/100, 3/4, 17/20)`, in the coordinates `θ` of `Snaq.goodTriangle6`. -/
def goodTrianglePoint : Fin 6 → ℝ :=
  ![67 / 100, -log (69 / 100), -log (67 / 100), -log (81 / 100), -log (3 / 4), -log (17 / 20)]

/-- A ratio of continuous functions is continuous where the denominator does not vanish. -/
private theorem continuousAt_ratio {α : Type*} [TopologicalSpace α] {n d : α → ℝ} {a : α}
    (hn : Continuous n) (hd : Continuous d) (h : d a ≠ 0) :
    ContinuousAt (fun x => n x / d x) a :=
  hn.continuousAt.div₀ hd.continuousAt h

/-- `θ ↦ g (θ, G θ)` is continuous at `θ₀` if `g` and `G` are. -/
private theorem continuousAt_comp_pair {g : (Fin 6 → ℝ) × ℝ → ℝ} {G : (Fin 6 → ℝ) → ℝ}
    {θ₀ : Fin 6 → ℝ} (hg : ContinuousAt g (θ₀, G θ₀)) (hG : ContinuousAt G θ₀) :
    ContinuousAt (fun θ => g (θ, G θ)) θ₀ :=
  ContinuousAt.comp' (f := fun θ => (θ, G θ)) hg (continuousAt_id.prodMk hG)

/-- `θ ↦ g (θ, G θ, T θ)` is continuous at `θ₀` if `g`, `G` and `T` are. -/
private theorem continuousAt_comp_triple {g : (Fin 6 → ℝ) × ℝ × ℝ → ℝ} {G T : (Fin 6 → ℝ) → ℝ}
    {θ₀ : Fin 6 → ℝ} (hg : ContinuousAt g (θ₀, G θ₀, T θ₀)) (hG : ContinuousAt G θ₀)
    (hT : ContinuousAt T θ₀) : ContinuousAt (fun θ => g (θ, G θ, T θ)) θ₀ :=
  ContinuousAt.comp' (f := fun θ => (θ, G θ, T θ)) hg (continuousAt_id.prodMk (hG.prodMk hT))

/-- **Near `Snaq.goodTrianglePoint`, the other parameter vector is a parameter vector with the same
quartet CFs and another inheritance probability.** At the point itself it is
`(72124591/94216300, 51127633/59607100, 57408575/86615628, 15071603/32972700, 165297/226100,
380817/419500)` in the coordinates `(γ, e^{-t₂}, e^{-t₀}, e^{-t₁}, e^{-t₁₀}, e^{-t₁₁})`. -/
theorem goodTriangle_eventually_inv :
    ∀ᶠ θ in nhds goodTrianglePoint, GoodTriangleParam θ ∧ goodTriangleInv θ ≠ θ ∧
      GoodTriangleParam (goodTriangleInv θ) ∧
      SameCFs (goodTriangle6 θ 0) (goodTriangle6 (goodTriangleInv θ) 0) := by
  set θ₀ := goodTrianglePoint
  have hexp : ∀ r : ℝ, 0 < r → exp (-(-log r)) = r := fun r hr => by rw [neg_neg, exp_log hr]
  have p0 : θ₀ 0 = 67 / 100 := rfl
  have p1 : exp (-θ₀ 1) = 69 / 100 := hexp _ (by norm_num)
  have p2 : exp (-θ₀ 2) = 67 / 100 := hexp _ (by norm_num)
  have p3 : exp (-θ₀ 3) = 81 / 100 := hexp _ (by norm_num)
  have p4 : exp (-θ₀ 4) = 3 / 4 := hexp _ (by norm_num)
  have p5 : exp (-θ₀ 5) = 17 / 20 := hexp _ (by norm_num)
  have hpos : ∀ i, 0 < θ₀ i := by
    have hl : ∀ r : ℝ, 0 < r → r < 1 → 0 < -log r := fun r h0 h1 => neg_pos.2 (log_neg h0 h1)
    intro i
    fin_cases i
    · show (0 : ℝ) < 67 / 100
      norm_num
    · exact hl _ (by norm_num) (by norm_num)
    · exact hl _ (by norm_num) (by norm_num)
    · exact hl _ (by norm_num) (by norm_num)
    · exact hl _ (by norm_num) (by norm_num)
    · exact hl _ (by norm_num) (by norm_num)
  -- the values at the point
  have hDv : goodTriangleDen (θ₀ 0) (exp (-θ₀ 3)) (exp (-θ₀ 1)) (exp (-θ₀ 2)) =
      53703291 / 2500000000 := by
    rw [p0, p1, p2, p3]
    norm_num [goodTriangleDen]
  have hGv : goodTriangleInvGamma θ₀ = 72124591 / 94216300 := by
    unfold goodTriangleInvGamma goodTriangleGamma
    rw [hDv, p0, p1, p2, p3]
    norm_num
  have hLv : goodTriangleL1 (θ₀ 0) (exp (-θ₀ 3)) (exp (-θ₀ 1)) (exp (-θ₀ 2))
      (goodTriangleInvGamma θ₀) = -48295856439171 / 471081500000000 := by
    rw [hGv, p0, p1, p2, p3]
    norm_num [goodTriangleL1]
  have hTv : goodTriangleInvT θ₀ = 57408575 / 86615628 := by
    unfold goodTriangleInvT goodTriangleInvX
    rw [hLv, hGv, p0, p1, p2, p3]
    norm_num [goodTriangleL0]
  have hAv : goodTriangleInvGamma θ₀ + (1 - goodTriangleInvGamma θ₀) * goodTriangleInvT θ₀ ≠ 0 := by
    rw [hGv, hTv]
    norm_num
  have hBv : (1 - goodTriangleInvGamma θ₀) + goodTriangleInvGamma θ₀ * goodTriangleInvT θ₀ ≠ 0 := by
    rw [hGv, hTv]
    norm_num
  have hX₂v : goodTriangleInvX₂ (θ₀ 0) (exp (-θ₀ 3)) (exp (-θ₀ 1)) (exp (-θ₀ 2))
      (goodTriangleInvGamma θ₀) (goodTriangleInvT θ₀) = 15071603 / 32972700 := by
    unfold goodTriangleInvX₂ goodTriangleInvNum
    rw [hTv, hGv, p0, p1, p2, p3]
    norm_num
  have hX₀v : goodTriangleInvX₀ (θ₀ 0) (exp (-θ₀ 3)) (exp (-θ₀ 1)) (exp (-θ₀ 2))
      (goodTriangleInvGamma θ₀) (goodTriangleInvT θ₀) = 51127633 / 59607100 := by
    unfold goodTriangleInvX₀ goodTriangleInvNum
    rw [hTv, hGv, p0, p1, p2, p3]
    norm_num
  have hP₁v : goodTriangleInvP₁ (θ₀ 0) (exp (-θ₀ 1)) (exp (-θ₀ 4)) (goodTriangleInvGamma θ₀)
      (goodTriangleInvT θ₀) = 165297 / 226100 := by
    unfold goodTriangleInvP₁
    rw [hTv, hGv, p0, p1, p4]
    norm_num
  have hP₂v : goodTriangleInvP₂ (θ₀ 0) (exp (-θ₀ 1)) (exp (-θ₀ 5)) (goodTriangleInvGamma θ₀)
      (goodTriangleInvT θ₀) = 380817 / 419500 := by
    unfold goodTriangleInvP₂
    rw [hTv, hGv, p0, p1, p5]
    norm_num
  -- continuity at the point
  have hcD : Continuous fun θ : Fin 6 → ℝ =>
      goodTriangleDen (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) := by
    unfold goodTriangleDen
    fun_prop
  have hcG : ContinuousAt goodTriangleInvGamma θ₀ := by
    unfold goodTriangleInvGamma goodTriangleGamma
    exact continuousAt_ratio (by fun_prop) hcD (by rw [hDv]; norm_num)
  have hcL : ContinuousAt (fun θ => goodTriangleL1 (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2))
      (goodTriangleInvGamma θ)) θ₀ := by
    have hc : Continuous fun q : (Fin 6 → ℝ) × ℝ =>
        goodTriangleL1 (q.1 0) (exp (-q.1 3)) (exp (-q.1 1)) (exp (-q.1 2)) q.2 := by
      unfold goodTriangleL1
      fun_prop
    exact continuousAt_comp_pair (g := fun q : (Fin 6 → ℝ) × ℝ =>
      goodTriangleL1 (q.1 0) (exp (-q.1 3)) (exp (-q.1 1)) (exp (-q.1 2)) q.2) hc.continuousAt hcG
  have hcT : ContinuousAt goodTriangleInvT θ₀ := by
    unfold goodTriangleInvT goodTriangleInvX
    exact continuousAt_comp_pair (continuousAt_ratio
      (n := fun q : (Fin 6 → ℝ) × ℝ =>
        -(exp (-q.1 1) * goodTriangleL0 (q.1 0) (exp (-q.1 3)) (exp (-q.1 1)) (exp (-q.1 2)) q.2))
      (d := fun q : (Fin 6 → ℝ) × ℝ =>
        goodTriangleL1 (q.1 0) (exp (-q.1 3)) (exp (-q.1 1)) (exp (-q.1 2)) q.2)
      (by unfold goodTriangleL0; fun_prop) (by unfold goodTriangleL1; fun_prop)
      (a := (θ₀, goodTriangleInvGamma θ₀)) (by simp only; rw [hLv]; norm_num)) hcG
  have hcX₂ : ContinuousAt (fun θ => goodTriangleInvX₂ (θ 0) (exp (-θ 3)) (exp (-θ 1))
      (exp (-θ 2)) (goodTriangleInvGamma θ) (goodTriangleInvT θ)) θ₀ := by
    unfold goodTriangleInvX₂
    exact continuousAt_comp_triple (continuousAt_ratio
      (n := fun q : (Fin 6 → ℝ) × ℝ × ℝ =>
        goodTriangleInvNum (q.1 0) (exp (-q.1 3)) (exp (-q.1 1)) (exp (-q.1 2)) q.2.1 q.2.2)
      (d := fun q : (Fin 6 → ℝ) × ℝ × ℝ =>
        (q.1 0 + (1 - q.1 0) * exp (-q.1 1)) * (1 - q.2.2) * (1 - q.2.1) ^ 2)
      (by unfold goodTriangleInvNum; fun_prop) (by fun_prop)
      (a := (θ₀, goodTriangleInvGamma θ₀, goodTriangleInvT θ₀))
      (by simp only; rw [hGv, hTv, p0, p1]; norm_num)) hcG hcT
  have hcX₀ : ContinuousAt (fun θ => goodTriangleInvX₀ (θ 0) (exp (-θ 3)) (exp (-θ 1))
      (exp (-θ 2)) (goodTriangleInvGamma θ) (goodTriangleInvT θ)) θ₀ := by
    unfold goodTriangleInvX₀
    exact continuousAt_comp_triple (continuousAt_ratio
      (n := fun q : (Fin 6 → ℝ) × ℝ × ℝ =>
        ((q.1 0) ^ 2 * exp (-q.1 3) + (1 - q.1 0) ^ 2 * exp (-q.1 2) +
            q.1 0 * (1 - q.1 0) * (3 - exp (-q.1 1)) - q.2.1 * (1 - q.2.1) * (3 - q.2.2)) *
          (q.1 0 + (1 - q.1 0) * exp (-q.1 1)) * (1 - q.2.2) -
          goodTriangleInvNum (q.1 0) (exp (-q.1 3)) (exp (-q.1 1)) (exp (-q.1 2)) q.2.1 q.2.2)
      (d := fun q : (Fin 6 → ℝ) × ℝ × ℝ =>
        (q.1 0 + (1 - q.1 0) * exp (-q.1 1)) * (1 - q.2.2) * q.2.1 ^ 2)
      (by unfold goodTriangleInvNum; fun_prop) (by fun_prop)
      (a := (θ₀, goodTriangleInvGamma θ₀, goodTriangleInvT θ₀))
      (by simp only; rw [hGv, hTv, p0, p1]; norm_num)) hcG hcT
  have hcP₁ : ContinuousAt (fun θ => goodTriangleInvP₁ (θ 0) (exp (-θ 1)) (exp (-θ 4))
      (goodTriangleInvGamma θ) (goodTriangleInvT θ)) θ₀ := by
    unfold goodTriangleInvP₁
    exact continuousAt_comp_triple (continuousAt_ratio
      (n := fun q : (Fin 6 → ℝ) × ℝ × ℝ =>
        exp (-q.1 4) * (q.1 0 + (1 - q.1 0) * exp (-q.1 1)))
      (d := fun q : (Fin 6 → ℝ) × ℝ × ℝ => q.2.1 + (1 - q.2.1) * q.2.2)
      (by fun_prop) (by fun_prop) (a := (θ₀, goodTriangleInvGamma θ₀, goodTriangleInvT θ₀))
      hAv) hcG hcT
  have hcP₂ : ContinuousAt (fun θ => goodTriangleInvP₂ (θ 0) (exp (-θ 1)) (exp (-θ 5))
      (goodTriangleInvGamma θ) (goodTriangleInvT θ)) θ₀ := by
    unfold goodTriangleInvP₂
    exact continuousAt_comp_triple (continuousAt_ratio
      (n := fun q : (Fin 6 → ℝ) × ℝ × ℝ =>
        exp (-q.1 5) * ((1 - q.1 0) + q.1 0 * exp (-q.1 1)))
      (d := fun q : (Fin 6 → ℝ) × ℝ × ℝ => (1 - q.2.1) + q.2.1 * q.2.2)
      (by fun_prop) (by fun_prop) (a := (θ₀, goodTriangleInvGamma θ₀, goodTriangleInvT θ₀))
      hBv) hcG hcT
  -- the conditions hold near the point
  have hIoo : ∀ {f : (Fin 6 → ℝ) → ℝ} {v : ℝ}, ContinuousAt f θ₀ → f θ₀ = v → 0 < v → v < 1 →
      ∀ᶠ θ in nhds θ₀, f θ ∈ Set.Ioo 0 1 := fun hf hv h0 h1 =>
    hf.eventually_mem (Ioo_mem_nhds (hv ▸ h0) (hv ▸ h1))
  have ev0 : ∀ᶠ θ in nhds θ₀, θ 0 < 1 :=
    (continuous_apply 0).continuousAt.eventually_mem (Iio_mem_nhds (by rw [p0]; norm_num))
  have evi : ∀ᶠ θ in nhds θ₀, ∀ i, 0 < θ i :=
    Filter.eventually_all.2 fun i =>
      (continuous_apply i).continuousAt.eventually_mem (Ioi_mem_nhds (hpos i))
  have evD := hcD.continuousAt.eventually_ne (by rw [hDv]; norm_num : goodTriangleDen (θ₀ 0)
    (exp (-θ₀ 3)) (exp (-θ₀ 1)) (exp (-θ₀ 2)) ≠ 0)
  have evL := hcL.eventually_ne (by rw [hLv]; norm_num : goodTriangleL1 (θ₀ 0) (exp (-θ₀ 3))
    (exp (-θ₀ 1)) (exp (-θ₀ 2)) (goodTriangleInvGamma θ₀) ≠ 0)
  have evne := (hcG.sub (continuous_apply 0).continuousAt).eventually_ne
    (by rw [hGv, p0]; norm_num : goodTriangleInvGamma θ₀ - θ₀ 0 ≠ 0)
  filter_upwards [ev0, evi, evD, evL, evne, hIoo hcG hGv (by norm_num) (by norm_num),
    hIoo hcT hTv (by norm_num) (by norm_num), hIoo hcX₂ hX₂v (by norm_num) (by norm_num),
    hIoo hcX₀ hX₀v (by norm_num) (by norm_num), hIoo hcP₁ hP₁v (by norm_num) (by norm_num),
    hIoo hcP₂ hP₂v (by norm_num) (by norm_num)] with θ h0 hi hD hL hne hG hT hX₂ hX₀ hP₁ hP₂
  have hθ : GoodTriangleParam θ := ⟨h0, hi⟩
  obtain ⟨hθ', hs⟩ := goodTriangle_inv_spec hθ hD hL hG hT hX₂ hX₀ hP₁ hP₂
  refine ⟨hθ, fun h => hne ?_, hθ', hs⟩
  have := congrFun h 0
  simp only [goodTriangleInv, Matrix.cons_val_zero] at this
  rw [Pi.sub_apply, this, sub_self]


/-! ### Not identifiable, and at most 2-to-1 -/

/-- **E6: with `t₁₂ = 0` the six other parameters of a good triangle are not identifiable**
(`snaq:practical`; refutes the main text's "we enforced `t₁₂ = 0` to make the other 6 parameters
identifiable" and the caption of Fig. 5, in the main text's sense of generic identifiability,
uniqueness off a set of measure zero, l. 612-615): on a nonempty open set of parameters, another
parameter vector gives the same quartet CFs. S1 Text, §3.1, takes finitely many solutions to mean
generic identifiability (E14); in that sense its "6 of them are identifiable if the remaining
parameter is known" (§3.2) holds, the map being at most 2-to-1 (`Snaq.goodTriangle_two_to_one`). The paper
gives no argument for its claim, and the proof is this formalization's own: near
`Snaq.goodTrianglePoint`, `Snaq.goodTriangleInv θ` is another parameter vector with the quartet CFs
of `θ` (`Snaq.goodTriangle_eventually_inv`). -/
theorem goodTriangle_not_identifiable :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ θ ∈ U, GoodTriangleParam θ ∧
      ∃ θ', θ' ≠ θ ∧ GoodTriangleParam θ' ∧ SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0) := by
  refine ⟨interior {θ | GoodTriangleParam θ ∧ ∃ θ', θ' ≠ θ ∧ GoodTriangleParam θ' ∧
      SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0)}, isOpen_interior, ⟨goodTrianglePoint, ?_⟩,
    fun θ hθ => interior_subset hθ⟩
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [goodTriangle_eventually_inv] with θ ⟨hθ, hne, hθ', hs⟩
  exact ⟨hθ, goodTriangleInv θ, hne, hθ', hs⟩

/-- **The good triangle with `t₁₂ = 0` is at most 2-to-1** (`snaq:practical`, the corrected statement;
Allman, Baños, Garrote-López and Rhodes 2024, §6, "our computations (not shown) indicate that this
parameterization of CFs is 2-to-1"): if two parameter vectors give the same quartet CFs, their
inheritance probabilities are equal or related by `goodTriangleGamma` (where its denominator does
not vanish). They do not show the computation; the proof here is this formalization's own, by
elimination (`Snaq.goodTriangle_resultant`). -/
theorem goodTriangle_two_to_one (θ θ' : Fin 6 → ℝ) (hθ : GoodTriangleParam θ)
    (hθ' : GoodTriangleParam θ')
    (hD : goodTriangleDen (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) ≠ 0)
    (h : SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0)) :
    θ' 0 = θ 0 ∨ θ' 0 = goodTriangleGamma (θ 0) (exp (-θ 3)) (exp (-θ 1)) (exp (-θ 2)) := by
  obtain ⟨h1, h2⟩ := goodTriangle_R_of_E (exp_pos _).ne' (exp_pos _).ne'
    ((goodTriangle_sameCFs_iff θ θ').1 h)
  have hx1 : exp (-θ 1) < 1 := exp_lt_one_iff.2 (by linarith [hθ.2 1])
  rcases mul_eq_zero.1 (goodTriangle_resultant (hθ.2 0) hθ.1 (exp_pos _) hx1 h1 h2) with h | h
  · left
    linarith
  · right
    unfold goodTriangleLin at h
    unfold goodTriangleGamma
    rw [eq_div_iff hD]
    linear_combination h

/-- **In the good triangle with `t₁₂ = 0` the inheritance probability determines the other
parameters** (`snaq:practical`, the corrected statement): two parameter vectors with the same
quartet CFs and the same `γ` are equal. The proof is this formalization's own: with `γ` fixed,
`Snaq.goodTriangleR1` leaves one value of `e^{-t₀}` in `(0, 1)`, and the other parameters follow
linearly from `E1, E2, E4, E5`. -/
theorem goodTriangle_eq_of_gamma (θ θ' : Fin 6 → ℝ) (hθ : GoodTriangleParam θ)
    (hθ' : GoodTriangleParam θ') (hγ : θ' 0 = θ 0)
    (h : SameCFs (goodTriangle6 θ 0) (goodTriangle6 θ' 0)) : θ' = θ := by
  have hE := (goodTriangle_sameCFs_iff θ θ').1 h
  obtain ⟨hR1, -⟩ := goodTriangle_R_of_E (exp_pos _).ne' (exp_pos _).ne' hE
  obtain ⟨h0, h1, -, h3, h4, -⟩ := threeCycleE_eq_iff.1 hE
  rw [hγ] at hR1 h0 h1 h3 h4
  have hg := hθ.2 0
  have hg1 := hθ.1
  have hc : θ 0 * (1 - θ 0) ≠ 0 := mul_ne_zero hg.ne' (by linarith)
  have hx1 : exp (-θ 1) < 1 := exp_lt_one_iff.2 (by linarith [hθ.2 1])
  have hX1 : exp (-θ' 1) < 1 := exp_lt_one_iff.2 (by linarith [hθ'.2 1])
  have hx : 0 < exp (-θ 1) := exp_pos _
  have hX : 0 < exp (-θ' 1) := exp_pos _
  -- `R₁` at `G = g` factors
  have e1 : exp (-θ' 1) = exp (-θ 1) := by
    have hf : θ 0 * (1 - θ 0) * ((exp (-θ 1) - exp (-θ' 1)) *
        (1 - exp (-θ 1) * exp (-θ' 1))) = 0 := by
      unfold goodTriangleR1 at hR1
      linear_combination hR1
    have hp : 0 < 1 - exp (-θ 1) * exp (-θ' 1) := by nlinarith
    rcases mul_eq_zero.1 ((mul_eq_zero.1 hf).resolve_left hc) with h' | h'
    · linarith
    · exact absurd h' hp.ne'
  rw [e1] at h0 h1 h3 h4
  have hA : 0 < θ 0 + (1 - θ 0) * exp (-θ 1) := by nlinarith
  have hB : 0 < (1 - θ 0) + θ 0 * exp (-θ 1) := by nlinarith
  have e4 : exp (-θ' 4) = exp (-θ 4) := mul_right_cancel₀ hA.ne' h0
  have e5 : exp (-θ' 5) = exp (-θ 5) := mul_right_cancel₀ hB.ne' h1
  rw [e4] at h4
  have h4' := mul_left_cancel₀ (exp_pos (-θ 4)).ne' h4
  have e2 : exp (-θ' 2) = exp (-θ 2) := by
    have hf : (1 - θ 0) ^ 2 * (1 - exp (-θ 1)) * (exp (-θ' 2) - exp (-θ 2)) = 0 := by
      linear_combination h3 - h4'
    have hne : (1 - θ 0) ^ 2 * (1 - exp (-θ 1)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (by linarith)) (by linarith)
    linarith [(mul_eq_zero.1 hf).resolve_left hne]
  have e3 : exp (-θ' 3) = exp (-θ 3) := by
    rw [e2] at h3
    have hf : θ 0 ^ 2 * (exp (-θ' 3) - exp (-θ 3)) = 0 := by linear_combination h3
    linarith [(mul_eq_zero.1 hf).resolve_left (pow_ne_zero 2 hg.ne')]
  funext i
  fin_cases i
  · exact hγ
  all_goals simp only [exp_eq_exp, neg_inj] at e1 e2 e3 e4 e5
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5

end Snaq
