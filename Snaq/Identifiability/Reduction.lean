module

public import Snaq.Identifiability.Defs
public import Snaq.Components.Pairs

/-! # Reductions to fewer hybridizations (main text; S1 Text, §1.3, §2.2, §3.3)

* The main text: "With more than 1 hybridization (`h > 1`) ... we can still calculate the quartet CFs
  if we assume that the cycles created by different reticulations do not share edges. We do so
  recursively on `h`, by reducing each network to an equivalent network with `h = 0` or `1` and
  transformed branch lengths" (`snaq:reduce4`); S1 Text, §1.3 and Fig. S1, two examples equivalent
  to a 4-taxon tree (`snaq:morehyb`).
* S1 Text, §2.2: "If only one tip is taken for subnetwork `i`, then hybridizations in this
  subnetwork do not affect the quartet CFs. If the 4-taxon set has `nᵢ = 2` tips from subnetwork
  `i`, then there could be a hybridization involving them ... this hybridization has to be of type 1
  and can be removed without affecting the CFs, using a transformed branch length leading to
  subnetwork `i`" (`snaq:idnReduce`); §3.3 extends the parameter results to level-1 networks with
  the transformed length `t̃₁ᵢ` (`snaq:parLevel1`).

The CFs of the quartets with at most two taxa per component depend on a component only through the
separations of its pairs (`Snaq.quartetCF_eq_pairCycleCF`). For a subnetwork attached to the cycle,
the separation is a probability at most `e^{-t₁ᵢ}`, so that the transformed length `-log π` is at
least `t₁ᵢ` (`Snaq.pairSep_pos`, `Snaq.pairSep_le_exp`). For the component that contains the root,
the separation can exceed `1`: no transformed length `≥ 0` gives its CFs (E12;
`Snaq.rootPairSep_gt_one`), as for Subnetwork 1 on four taxa (E3). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real

universe u

local notation "PNet" => Phylogenetics.Net

variable {X : Type u} [DecidableEq X]

/-! ### Two taxa of an attached subnetwork -/

/-- **The transformed length of an attached subnetwork is at least its edge, I** (`snaq:idnReduce`):
the separation of two taxa of a subnetwork under A1, at the top of an edge of length `b ≥ 0`, is
positive. -/
theorem pairSep_pos (M : PNet X) (hM : A1 M) (b : ℝ) (hb : 0 ≤ b) {a a' : X} (ha : a ∈ M.taxa)
    (ha' : a' ∈ M.taxa) (hne : a ≠ a') : 0 < pairSep M b a a' := by
  sorry

/-- **The transformed length of an attached subnetwork is at least its edge, II**
(`snaq:idnReduce`; S1 Text, §2.2, "removed without affecting the CFs, using a transformed branch
length leading to subnetwork `i`"): the separation is at most `e^{-b}`, so `t̃ = -log π ≥ b`. -/
theorem pairSep_le_exp (M : PNet X) (hM : A1 M) (b : ℝ) (hb : 0 ≤ b) {a a' : X}
    (ha : a ∈ M.taxa) (ha' : a' ∈ M.taxa) (hne : a ≠ a') : pairSep M b a a' ≤ exp (-b) := by
  sorry

/-- **E12: the component of the root can need a negative transformed length**
(`snaq:idnReduce`, `snaq:parLevel1`): there is a network under A1 with a cycle `Ω` and two taxa of
the component of the root whose separation exceeds `1`. The part of the network above `Ω` has a
3-cycle whose hybrid node is above `Ω` (Subnetwork 1 of S1 Text, with the anomalous parameters of
E3), and the quartets of the two taxa with two taxa below `Ω` have the CFs of no network in which
the component of the root is replaced by a cherry with an edge of length `≥ 0`. -/
theorem rootPairSep_gt_one :
    ∃ (N : PNet (Fin 6)) (Ω : N.Cycle) (w w' : Fin 6), A1 N ∧ Ω.top ≠ N ∧
      w ∈ Ω.component (Ω.side₁.nodes.length + 1) ∧ w' ∈ Ω.component (Ω.side₁.nodes.length + 1) ∧
      w ≠ w' ∧ 1 < cyclePairSep Ω (Ω.side₁.nodes.length + 1) w w' := by
  sorry

/-! ### Four taxa with several hybridizations -/

/-- The quartet CFs of `a, b, c, e` are those of a quartet tree with internal edge of length `t`
(any real number) and the split `ab|ce`: `1 - (2/3)e^{-t}` for `ab|ce`, `(1/3)e^{-t}` for the two
others. -/
def TreeCFs (N : PNet X) (a b c e : X) (t : ℝ) : Prop :=
  N.quartetCF a b c e = 1 - 2 / 3 * exp (-t) ∧ N.quartetCF a c b e = 1 / 3 * exp (-t) ∧
    N.quartetCF a e b c = 1 / 3 * exp (-t)

/-- **A 4-taxon network reduces to one hybridization or none** (`snaq:reduce4`; main text, "by
reducing each network to an equivalent network with `h = 0` or `1` and transformed branch lengths").
For four taxa of a level-1 network under A1, either a cycle has them in four distinct components
(their CFs are then those of a 4-cycle with the cycle's parameters, `Phylogenetics.nmsc_quartetCF`),
or their CFs are those of a quartet tree with a transformed internal length `t ∈ ℝ`, for one of the
three splits. -/
theorem reduce4 (N : PNet X) (hA : A1 N) (x : Fin 4 → X) (hx : Function.Injective x)
    (hxN : ∀ l, x l ∈ N.taxa) :
    (∃ (Ω : N.Cycle) (pos : Fin 4 → ℕ), Function.Injective pos ∧ (∀ l, pos l < Ω.size) ∧
      ∀ l, x l ∈ Ω.component (pos l)) ∨
    ∃ t : ℝ, TreeCFs N (x 0) (x 1) (x 2) (x 3) t ∨ TreeCFs N (x 0) (x 2) (x 1) (x 3) t ∨
      TreeCFs N (x 0) (x 3) (x 1) (x 2) t := by
  sorry

/-! ### Fig. S1 -/

/-- **Fig. S1, left**: a 4-taxon network with four hybridizations "of type 1", rooted on the pendant
edge of `D` (at distance `s` from `D`). The cherry `AB` hangs below the internal edge; on the
pendant edge of `A` is the hybrid node of a 3-cycle whose other parent is on the pendant edge of `B`
(inheritance `γ₀`); the internal edge carries two 2-cycles (`γ₁`, `γ₂`) and the hybrid node of a
3-cycle whose other parent is on the pendant edge of `C` (`γ₃`); `D` and `C` meet at the node at
the other end of the internal edge. The parameters are `γ i` and the edge lengths `ℓ i`. -/
def figureS1Left (γ : Fin 4 → ℝ) (ℓ : Fin 17 → ℝ) (s : ℝ) : PNet (Fin 4) :=
  let J1 : PNet (Fin 4) :=
    .cycle (γ 0) (.node (ℓ 0) (ℓ 1) (.leaf 1) (.hyb (ℓ 2))) (.hyb (ℓ 3)) (ℓ 4) (.leaf 0)
  let L1 : PNet (Fin 4) := .cycle (γ 1) (.hyb (ℓ 5)) (.hyb (ℓ 6)) (ℓ 7) J1
  let L2 : PNet (Fin 4) := .cycle (γ 2) (.hyb (ℓ 8)) (.hyb (ℓ 9)) (ℓ 10) L1
  .tree s (.leaf 3) (ℓ 11 - s)
    (.cycle (γ 3) (.node (ℓ 12) (ℓ 13) (.leaf 2) (.hyb (ℓ 14))) (.hyb (ℓ 15)) (ℓ 16) L2)

/-- **Fig. S1, right**: the 4-taxon network extracted from the network of Fig. S5(d) on the taxa `1`,
`2`, `4`, `10` (here `0, 1, 2, 3`), rooted on the pendant edge of `1` (taxon `0`, at distance `s`).
The taxa `1` and `10` meet at a node from which a 3-cycle's tree edge leads to the node of the
cherry side; the hybrid node of that 3-cycle is on the internal edge, its other parent on the
pendant edge of `10`, and below it the cherry `{2, 4}` carries a 3-cycle whose hybrid node is on the
pendant edge of `2`, with its other parent on the pendant edge of `4`. -/
def figureS1Right (γ : Fin 2 → ℝ) (ℓ : Fin 11 → ℝ) (s : ℝ) : PNet (Fin 4) :=
  let R : PNet (Fin 4) :=
    .cycle (γ 1) (.node (ℓ 0) (ℓ 1) (.leaf 2) (.hyb (ℓ 2))) (.hyb (ℓ 3)) (ℓ 4) (.leaf 1)
  .tree s (.leaf 0) (ℓ 5 - s)
    (.cycle (γ 0) (.node (ℓ 6) (ℓ 7) (.leaf 3) (.hyb (ℓ 8))) (.hyb (ℓ 9)) (ℓ 10) R)

/-- **Fig. S1, left: equivalent to a tree with a transformed length** (`snaq:morehyb`): for all
parameters under A1, the CFs are those of a quartet tree with a real internal length. -/
theorem figureS1Left_treelike (γ : Fin 4 → ℝ) (ℓ : Fin 17 → ℝ) (s : ℝ)
    (hA : A1 (figureS1Left γ ℓ s)) :
    ∃ t : ℝ, TreeCFs (figureS1Left γ ℓ s) 0 1 2 3 t ∨ TreeCFs (figureS1Left γ ℓ s) 0 2 1 3 t ∨
      TreeCFs (figureS1Left γ ℓ s) 0 3 1 2 t := by
  sorry

/-- **Fig. S1, left: not always equivalent to a tree with lengths `≥ 0`** (`snaq:morehyb`, E3): for
some parameters under A1 its CFs are those of no quartet tree with an internal edge of length
`≥ 0`; the 3-cycle above the cherry `AB` is Subnetwork 1 of S1 Text. -/
theorem figureS1Left_not_treelike :
    ∃ (γ : Fin 4 → ℝ) (ℓ : Fin 17 → ℝ) (s : ℝ), A1 (figureS1Left γ ℓ s) ∧ ∀ t : ℝ, 0 ≤ t →
      ¬ (TreeCFs (figureS1Left γ ℓ s) 0 1 2 3 t ∨ TreeCFs (figureS1Left γ ℓ s) 0 2 1 3 t ∨
        TreeCFs (figureS1Left γ ℓ s) 0 3 1 2 t) := by
  sorry

/-- **Fig. S1, right: equivalent to a tree with a transformed length** (`snaq:morehyb`). -/
theorem figureS1Right_treelike (γ : Fin 2 → ℝ) (ℓ : Fin 11 → ℝ) (s : ℝ)
    (hA : A1 (figureS1Right γ ℓ s)) :
    ∃ t : ℝ, TreeCFs (figureS1Right γ ℓ s) 0 1 2 3 t ∨ TreeCFs (figureS1Right γ ℓ s) 0 2 1 3 t ∨
      TreeCFs (figureS1Right γ ℓ s) 0 3 1 2 t := by
  sorry

/-- **Fig. S1, right: not always equivalent to a tree with lengths `≥ 0`** (`snaq:morehyb`, E3):
the 3-cycle whose hybrid node is above the cherry `{2, 4}` is Subnetwork 1 of S1 Text. -/
theorem figureS1Right_not_treelike :
    ∃ (γ : Fin 2 → ℝ) (ℓ : Fin 11 → ℝ) (s : ℝ), A1 (figureS1Right γ ℓ s) ∧ ∀ t : ℝ, 0 ≤ t →
      ¬ (TreeCFs (figureS1Right γ ℓ s) 0 1 2 3 t ∨ TreeCFs (figureS1Right γ ℓ s) 0 2 1 3 t ∨
        TreeCFs (figureS1Right γ ℓ s) 0 3 1 2 t) := by
  sorry

end Snaq
