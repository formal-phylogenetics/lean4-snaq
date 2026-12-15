module

public import Snaq.Identifiability.Defs
public import Snaq.Identifiability.Positivity
public import Snaq.Components.Pairs
public import Snaq.Components.Cover
public import Snaq.Components.Swap
public import Snaq.Components.Transformed
public import Snaq.Components.TypeOne
public import Snaq.Defs
import Phylogenetics.NMSC.Level1.Context
import Phylogenetics.ForMathlib.Data.Fin.VecNotation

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
`Snaq.rootPairSep_gt_one`, with the network `Snaq.rootSepNet`), as for Subnetwork 1 on four taxa
(E3).

Four taxa of a level-1 network under A1 reduce to a network with one hybridization or none
(`Snaq.reduce4`, `Snaq.cycle_or_typeOne`). Let `C` be the lowest subnetwork with three of the taxa
(`Snaq.exists_lowest_three`). The cycles above `C` have its three or four taxa in one component
and do not affect the CFs; the cycles inside the subnetworks attached to `C` are replaced by the
transformed lengths of their pairs; the cycle at `C`, if it does not separate the four taxa into
four components, is of type 1 relative to them and is replaced by an edge of transformed length
(`Snaq.cycle_typeOne`, through Subnetworks 1, 2 and 4 of S1 Text on a cycle of any size); a tree
node at `C` gives the quartet tree (`Snaq.tree_typeZero`). The same result follows from the
exchangeability of two taxa alone in a subnetwork (`Snaq.reduce4_direct`), a simpler argument than
the paper's. The networks of Fig. S1 have the CFs of Network 1 whose cherry is at the top of an edge
of the transformed length of S1 Text, §1.3 (`Snaq.figureS1Left_quartetCF`,
`Snaq.figureS1Right_quartetCF`, by the subnetwork equivalence `Snaq.quartetCF_replace_cherry`),
hence those of a quartet tree (Subnetwork 1, `Snaq.net1_treeCFs`; `Snaq.figureS1Left_treelike`,
`Snaq.figureS1Right_treelike`). With inheritance probabilities
`1/2`, hybrid edges of length `0`, short tree edges between the cherry and the top hybrid node, and
a long edge between the two parents of that hybrid node, the CF of the cherry's split is below
`1/3`, and no quartet tree with an edge of length `≥ 0` has these CFs
(`Snaq.figureS1Left_not_treelike`, `Snaq.figureS1Right_not_treelike`). -/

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
  -- the bound holds for every `b`
  have _ := hb
  rw [pairSep_eq_mul_exp M hM.1 ha ha' hne b]
  exact mul_pos (hM.pairApart_pos_le ha ha').1 (exp_pos _)

/-- **The transformed length of an attached subnetwork is at least its edge, II**
(`snaq:idnReduce`; S1 Text, §2.2, "removed without affecting the CFs, using a transformed branch
length leading to subnetwork `i`"): the separation is at most `e^{-b}`, so `t̃ = -log π ≥ b`. -/
theorem pairSep_le_exp (M : PNet X) (hM : A1 M) (b : ℝ) (hb : 0 ≤ b) {a a' : X}
    (ha : a ∈ M.taxa) (ha' : a' ∈ M.taxa) (hne : a ≠ a') : pairSep M b a a' ≤ exp (-b) := by
  -- the bound holds for every `b`
  have _ := hb
  rw [pairSep_eq_mul_exp M hM.1 ha ha' hne b]
  calc M.forestDist ![a, a'] pairApart * exp (-b) ≤ 1 * exp (-b) :=
        mul_le_mul_of_nonneg_right (hM.pairApart_pos_le ha ha').2 (exp_pos _).le
    _ = exp (-b) := one_mul _

/-! ### Network 1 with a cherry below its hybrid node

The networks of Fig. S1 and of E12 reduce, by the subnetwork equivalence of S1 Text, §1.2
(`Snaq.quartetCF_replace_cherry`), to Network 1 with a cherry below its hybrid node, whose quartet
CFs are computed directly (`External.AllmanDegnanRhodes2011.cf_prove`). -/

/-- Network 1 with the cherry `{A, B}` below its hybrid node (child edge `t`, pendant edges `p`,
`p'`) and the node of `C` on the side of `γ` (edge `e` to the top node, pendant edge `b`, hybrid
edge `h₁`; the other hybrid edge `h₂`), the top node joined to `D` through the root (edges `r₁` to
`D`, `r₂` to the top node): a network of Fig. S1 with its subnetwork of two taxa replaced by a
cherry (S1 Text, §1.3). -/
def cherryNet (A B C D : Fin 4) (r₁ r₂ p p' γ e b h₁ h₂ t : ℝ) : PNet (Fin 4) :=
  .tree r₁ (.leaf D) r₂ (.cycle γ (.node e b (.leaf C) (.hyb h₁)) (.hyb h₂) t
    (.tree p (.leaf A) p' (.leaf B)))

/-- The major quartet CF of Network 1 in the parametrization of `Snaq.cherryNet`
(`Snaq.network1_quartetCF` with `γ` and `1 - γ` exchanged). -/
def net1Major (γ e h₁ h₂ t : ℝ) : ℝ :=
  γ ^ 2 * (1 - 2 / 3 * exp (-t - h₁)) + 2 * γ * (1 - γ) * (1 - exp (-t) + 1 / 3 * exp (-t - e)) +
    (1 - γ) ^ 2 * (1 - 2 / 3 * exp (-t - h₂))

/-- The two minor quartet CFs of Network 1 in the parametrization of `Snaq.cherryNet`. -/
def net1Minor (γ e h₁ h₂ t : ℝ) : ℝ :=
  γ ^ 2 * (1 / 3 * exp (-t - h₁)) + γ * (1 - γ) * exp (-t) * (1 - 1 / 3 * exp (-e)) +
    (1 - γ) ^ 2 * (1 / 3 * exp (-t - h₂))

private theorem cherryNet_0123_a (r₁ r₂ p p' γ e b h₁ h₂ t : ℝ) :
    (cherryNet 0 1 2 3 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 1 2 3 = net1Major γ e h₁ h₂ t := by
  unfold cherryNet net1Major
  cf_prove

private theorem cherryNet_0123_b (r₁ r₂ p p' γ e b h₁ h₂ t : ℝ) :
    (cherryNet 0 1 2 3 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 2 1 3 = net1Minor γ e h₁ h₂ t := by
  unfold cherryNet net1Minor
  cf_prove

private theorem cherryNet_0123_c (r₁ r₂ p p' γ e b h₁ h₂ t : ℝ) :
    (cherryNet 0 1 2 3 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 3 1 2 = net1Minor γ e h₁ h₂ t := by
  unfold cherryNet net1Minor
  cf_prove

/-- **Subnetwork 1 with a cherry** (`snaq:sub1`; S1 Text, §1.2, Subnetwork 1 used inside a larger
network): the CFs of Network 1 whose cherry is at the top of an edge of length `t` are those of the
quartet tree whose internal edge has `e^{-T} = e^{-t} e^{-t̃₁}`, with `e^{-t̃₁}` the transformed
length `Snaq.network1Transform` of S1 Text. In the parametrization of `Snaq.cherryNet` the side of
the node of `C` has the inheritance probability `γ`, the other one `1 - γ`. -/
theorem net1_treeCFs (γ e h₁ h₂ t : ℝ) :
    net1Major γ e h₁ h₂ t = 1 - 2 / 3 * (exp (-t) * network1Transform (1 - γ) h₁ e h₂) ∧
    net1Minor γ e h₁ h₂ t = 1 / 3 * (exp (-t) * network1Transform (1 - γ) h₁ e h₂) := by
  unfold net1Major net1Minor network1Transform
  have hs : ∀ u : ℝ, exp (-t - u) = exp (-t) * exp (-u) := fun u => by
    rw [← exp_add]
    ring_nf
  rw [hs e, hs h₁, hs h₂]
  constructor <;> ring

/-- The quartet CFs of `cherryNet` with the cherry `{0, 1}`, `C = 2`, `D = 3`. -/
theorem cherryNet_0123 (r₁ r₂ p p' γ e b h₁ h₂ t : ℝ) :
    (cherryNet 0 1 2 3 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 1 2 3 = net1Major γ e h₁ h₂ t ∧
    (cherryNet 0 1 2 3 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 2 1 3 = net1Minor γ e h₁ h₂ t ∧
    (cherryNet 0 1 2 3 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 3 1 2 = net1Minor γ e h₁ h₂ t :=
  ⟨cherryNet_0123_a .., cherryNet_0123_b .., cherryNet_0123_c ..⟩

private theorem cherryNet_1230_a (r₁ r₂ p p' γ e b h₁ h₂ t : ℝ) :
    (cherryNet 1 2 3 0 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 3 1 2 = net1Major γ e h₁ h₂ t := by
  unfold cherryNet net1Major
  cf_prove

private theorem cherryNet_1230_b (r₁ r₂ p p' γ e b h₁ h₂ t : ℝ) :
    (cherryNet 1 2 3 0 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 1 2 3 = net1Minor γ e h₁ h₂ t := by
  unfold cherryNet net1Minor
  cf_prove

private theorem cherryNet_1230_c (r₁ r₂ p p' γ e b h₁ h₂ t : ℝ) :
    (cherryNet 1 2 3 0 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 2 1 3 = net1Minor γ e h₁ h₂ t := by
  unfold cherryNet net1Minor
  cf_prove

/-- The quartet CFs of `cherryNet` with the cherry `{1, 2}`, `C = 3`, `D = 0`. -/
theorem cherryNet_1230 (r₁ r₂ p p' γ e b h₁ h₂ t : ℝ) :
    (cherryNet 1 2 3 0 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 3 1 2 = net1Major γ e h₁ h₂ t ∧
    (cherryNet 1 2 3 0 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 1 2 3 = net1Minor γ e h₁ h₂ t ∧
    (cherryNet 1 2 3 0 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 2 1 3 = net1Minor γ e h₁ h₂ t :=
  ⟨cherryNet_1230_a .., cherryNet_1230_b .., cherryNet_1230_c ..⟩

/-- The major quartet CF of `cherryNet` with the cherry `{2, 3}`, `C = 1`, `D = 0`. -/
theorem cherryNet_2310 (r₁ r₂ p p' γ e b h₁ h₂ t : ℝ) :
    (cherryNet 2 3 1 0 r₁ r₂ p p' γ e b h₁ h₂ t).quartetCF 0 1 2 3 = net1Major γ e h₁ h₂ t := by
  unfold cherryNet net1Major
  cf_prove

/-! ### E12 -/

/-- The top node of the cycle `Ω` of E12: a 4-cycle with the cherry of the taxa `0, 1` below its
hybrid node and the taxa `2`, `3` on its sides. -/
def rootSepTop : PNet (Fin 6) :=
  .cycle (1 / 2) (.node 1 1 (.leaf 2) (.hyb 0)) (.node 1 1 (.leaf 3) (.hyb 0)) 1
    (.tree 1 (.leaf 0) 1 (.leaf 1))

/-- The network of E12: the cycle `rootSepTop` below the hybrid node of a 3-cycle of the shape of
Network 1 (inheritance `1/2`, hybrid edges of length `0`, child edge of the hybrid node of length
`log (100/99)`), whose other parent is the node of the taxon `5` (edge `log 100` to the top node),
rooted on the edge from its top node to the taxon `4`. -/
def rootSepNet : PNet (Fin 6) :=
  .tree 1 (.leaf 4) 1 (.cycle (1 / 2) (.node (log 100) 1 (.leaf 5) (.hyb 0)) (.hyb 0)
    (log (100 / 99)) rootSepTop)

/-- **E12: the component of the root can need a negative transformed length**
(`snaq:idnReduce`, `snaq:parLevel1`): there is a network under A1 with a cycle `Ω` and two taxa of
the component of the root whose separation exceeds `1`. The part of the network above `Ω` has a
3-cycle whose hybrid node is above `Ω` (Subnetwork 1 of S1 Text, with the anomalous parameters of
E3), and the quartets of the two taxa with two taxa below `Ω` have the CFs of no network in which
the component of the root is replaced by a cherry with an edge of length `≥ 0`.

The network is `Snaq.rootSepNet`, with the taxa `w = 4`, `w' = 5`: the separation is
`3/2 (1 - CF)`, with `CF` the major CF of Network 1 whose cherry is the pair of lineages arriving
apart at the top node of `Ω` (`Snaq.cherryNet_2310`), about `0.177`, so it is about `1.235`. -/
theorem rootPairSep_gt_one :
    ∃ (N : PNet (Fin 6)) (Ω : N.Cycle) (w w' : Fin 6), A1 N ∧ Ω.top ≠ N ∧
      w ∈ Ω.component (Ω.side₁.nodes.length + 1) ∧ w' ∈ Ω.component (Ω.side₁.nodes.length + 1) ∧
      w ≠ w' ∧ 1 < cyclePairSep Ω (Ω.side₁.nodes.length + 1) w w' := by
  have hq : 0 < log (100 / 99 : ℝ) := log_pos (by norm_num)
  have hL : 0 < log (100 : ℝ) := log_pos (by norm_num)
  have hmem : rootSepTop ∈ rootSepNet.subnets := by
    simp [rootSepNet, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets, Net.self_mem_subnets]
  let Ω : rootSepNet.Cycle := ⟨1 / 2, .node 1 1 (.leaf 2) (.hyb 0), .node 1 1 (.leaf 3) (.hyb 0), 1,
    .tree 1 (.leaf 0) 1 (.leaf 1), hmem⟩
  have htop : Ω.top = rootSepTop := rfl
  have hne : Ω.top ≠ rootSepNet := by
    rw [htop]
    simp [rootSepNet, rootSepTop]
  have hcomp : Ω.component (Ω.side₁.nodes.length + 1) = rootSepNet.taxa \ rootSepTop.taxa :=
    Net.Cycle.component_root Ω hne
  refine ⟨rootSepNet, Ω, 4, 5, ?_, hne, ?_, ?_, by decide, ?_⟩
  · refine ⟨by simp [rootSepNet, rootSepTop, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves],
      fun γ a b ℓ B h => by simp [rootSepNet] at h, ?_, ?_⟩
    · simp [rootSepNet, rootSepTop, Net.EdgesA1, Side.EdgesA1, hq, hL]
    · intro γ S₁ S₂ ℓ B h
      simp [rootSepNet, rootSepTop, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  · rw [hcomp]
    simp [rootSepNet, rootSepTop, Phylogenetics.Net.taxa, Phylogenetics.Net.leaves,
      Phylogenetics.Side.leaves]
  · rw [hcomp]
    simp [rootSepNet, rootSepTop, Phylogenetics.Net.taxa, Phylogenetics.Net.leaves,
      Phylogenetics.Side.leaves]
  -- the separation of `4` and `5` in the context of `Ω.top`
  unfold cyclePairSep
  rw [cyclePendants_root Ω hne, htop]
  dsimp only
  -- the context
  have hpunch : Net.punch rootSepTop rootSepNet =
      .tree 1 (.leaf (some 4)) 1 (.cycle (1 / 2) (.node (log 100) 1 (.leaf (some 5)) (.hyb 0))
        (.hyb 0) (log (100 / 99)) (.leaf none)) := by
    simp [Net.punch, Side.punch, rootSepNet, rootSepTop]
  set K : PNet (Option (Fin 6)) := .tree 1 (.leaf (some 4)) 1 (.cycle (1 / 2)
    (.node (log 100) 1 (.leaf (some 5)) (.hyb 0)) (.hyb 0) (log (100 / 99)) (.leaf none)) with hK
  set f : Option (Fin 6) → PNet (Fin 4) := fun o =>
    o.elim (.tree 0 (.leaf 2) 0 (.leaf 3)) fun z => if z = 4 then .leaf 0 else .leaf 1 with hf
  have hbind : K.bind f = cherryNet 2 3 1 0 1 1 0 0 (1 / 2) (log 100) 1 0 0 (log (100 / 99)) := by
    simp [hK, hf, cherryNet, Phylogenetics.Net.bind, Phylogenetics.Side.bind]
  have hctx : K.forestDistOf (rootInput 4 5) =
      (cherryNet 2 3 1 0 1 1 0 0 (1 / 2) (log 100) 1 0 0 (log (100 / 99))).forestDist
        ![0, 1, 2, 3] := by
    rw [← hbind, Phylogenetics.Net.forestDist_eq, Phylogenetics.Net.forestDistOf_bind]
    refine Net.forestDistOf_congr K fun o ho => ?_
    simp [hK, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves] at ho
    rcases ho with rfl | rfl | rfl
    · rw [rootInput_eq]
      simp only [hf, Option.elim, ite_true, Phylogenetics.Net.forestDistOf, sampledInput]
      congr 1
    · rw [rootInput_eq]
      simp only [hf, Option.elim, show ((5 : Fin 6) = 4) = False by decide, ite_false,
        Phylogenetics.Net.forestDistOf, sampledInput]
      congr 1
    · rw [rootInput_eq]
      simp only [hf, Option.elim, Phylogenetics.Net.forestDistOf, sampledInput,
        kingmanTransition_zero, Matrix.vecMul_one, Phylogenetics.forestUnion_single_single]
      congr 1
  have hrps : rootPairSep rootSepNet rootSepTop 4 5 =
      3 / 2 * (1 - (cherryNet 2 3 1 0 1 1 0 0 (1 / 2) (log 100) 1 0 0 (log (100 / 99))).quartetCF
        0 1 2 3) := by
    unfold rootPairSep
    rw [hpunch, hctx]
    rfl
  rw [hrps, cherryNet_2310, net1Major, sub_zero, exp_sub, exp_neg, exp_log (by norm_num),
    exp_log (by norm_num)]
  norm_num

/-! ### Four taxa with several hybridizations -/

/-- The quartet CFs of `a, b, c, e` are those of a quartet tree with internal edge of length `t`
(any real number) and the split `ab|ce`: `1 - (2/3)e^{-t}` for `ab|ce`, `(1/3)e^{-t}` for the two
others. -/
def TreeCFs (N : PNet X) (a b c e : X) (t : ℝ) : Prop :=
  N.quartetCF a b c e = 1 - 2 / 3 * exp (-t) ∧ N.quartetCF a c b e = 1 / 3 * exp (-t) ∧
    N.quartetCF a e b c = 1 / 3 * exp (-t)

/-- **Four taxa of a network: a subnetwork holds exactly two of them, or a cycle separates them.**
Take a subnetwork `C` of `N` with at least three of the four taxa and with as few subnetworks as
possible. If no subnetwork holds exactly two of the taxa, the subnetworks attached to `C` hold at
most one each, so `C` is the top node of a cycle whose components hold one taxon each: the
attached subnetworks, and the component of the root, which holds the taxa outside `C`. -/
theorem pair_or_cycle (N : PNet X) (x : Fin 4 → X)
    (hx : Function.Injective x) (hxN : ∀ l, x l ∈ N.taxa) :
    (∃ M ∈ N.subnets, ∃ l l' : Fin 4, l ≠ l' ∧ (univ.filter fun i => x i ∈ M.taxa) = {l, l'}) ∨
    ∃ (Ω : N.Cycle) (pos : Fin 4 → ℕ), Function.Injective pos ∧ (∀ l, pos l < Ω.size) ∧
      ∀ l, x l ∈ Ω.component (pos l) := by
  classical
  by_cases hpair : ∃ M ∈ N.subnets, ∃ l l' : Fin 4, l ≠ l' ∧
      (univ.filter fun i => x i ∈ M.taxa) = {l, l'}
  · exact Or.inl hpair
  right
  have hne2 : ∀ M ∈ N.subnets, #(univ.filter fun i => x i ∈ M.taxa) ≠ 2 := by
    intro M hM h2
    obtain ⟨l, l', hll, he⟩ := card_eq_two.1 h2
    exact hpair ⟨M, hM, l, l', hll, he⟩
  -- a subnetwork with at least three of the taxa and as few subnetworks as possible
  have hex : ∃ n, ∃ C ∈ N.subnets, 3 ≤ #(univ.filter fun i => x i ∈ C.taxa) ∧
      C.subnets.length = n :=
    ⟨_, N, Net.self_mem_subnets N, by rw [filter_true_of_mem fun l _ => hxN l]; simp, rfl⟩
  obtain ⟨C, hC, h3, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ C' ∈ N.subnets, C'.subnets.length < C.subnets.length →
      #(univ.filter fun i => x i ∈ C'.taxa) ≤ 1 := by
    intro C' hC' hlt
    have h1 : ¬ 3 ≤ #(univ.filter fun i => x i ∈ C'.taxa) := fun h =>
      Nat.find_min hex (hlen ▸ hlt) ⟨C', hC', h, rfl⟩
    have h2 := hne2 C' hC'
    omega
  match C, hC, h3, hmin with
  | .leaf y, _, h3, _ =>
      exfalso
      have : #(univ.filter fun i => x i ∈ (Phylogenetics.Net.leaf y).taxa) ≤ 1 :=
        card_le_one.2 fun a ha b hb => hx (by
          simp only [mem_filter, mem_univ, true_and, Phylogenetics.Net.taxa,
            Phylogenetics.Net.leaves, List.toFinset_cons, List.toFinset_nil, insert_empty,
            mem_singleton] at ha hb
          rw [ha, hb])
      omega
  | .tree ℓ₁ C₁ ℓ₂ C₂, hC, h3, hmin =>
      exfalso
      have hlen' := length_subnets_cycle (X := X)
      have h1 := hmin C₁ (Net.mem_subnets_trans hC (by
          simp [Phylogenetics.Net.subnets, Net.self_mem_subnets]))
        (by simp [Phylogenetics.Net.subnets])
      have h2 := hmin C₂ (Net.mem_subnets_trans hC (by
          simp [Phylogenetics.Net.subnets, Net.self_mem_subnets]))
        (by simp only [Phylogenetics.Net.subnets, List.length_cons, List.length_append]; omega)
      have hsub : (univ.filter fun i => x i ∈ (Phylogenetics.Net.tree ℓ₁ C₁ ℓ₂ C₂).taxa) ⊆
          (univ.filter fun i => x i ∈ C₁.taxa) ∪ (univ.filter fun i => x i ∈ C₂.taxa) := by
        intro i hi
        simpa [Phylogenetics.Net.taxa, Phylogenetics.Net.leaves, List.toFinset_append] using hi
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
  | .cycle γ S₁ S₂ ℓ B, hC, h3, hmin =>
      set Ω : N.Cycle := ⟨γ, S₁, S₂, ℓ, B, hC⟩ with hΩ
      have htop : Ω.top = Phylogenetics.Net.cycle γ S₁ S₂ ℓ B := rfl
      choose pos hpos hmem using fun l => exists_mem_component Ω (hxN l)
      refine ⟨Ω, pos, fun l l' heq => ?_, hpos, hmem⟩
      by_contra hll
      have hl' : x l' ∈ Ω.component (pos l) := heq ▸ hmem l'
      by_cases hr : Ω.top = N ∨ pos l ≠ Ω.side₁.nodes.length + 1
      · obtain ⟨b, M, hM⟩ := exists_cyclePendants Ω (hpos l) hr
        have hcomp := component_eq_of_cyclePendants Ω (hpos l) hM
        obtain ⟨hMt, hMlt⟩ := cyclePendants_mem_subnets Ω hM
        have h1 := hmin M (Net.mem_subnets_trans hC hMt) hMlt
        have h2 : ({l, l'} : Finset (Fin 4)) ⊆ univ.filter fun i => x i ∈ M.taxa := by
          intro i hi
          rcases mem_insert.1 hi with rfl | h
          · exact mem_filter.2 ⟨mem_univ _, hcomp ▸ hmem i⟩
          · rw [mem_singleton.1 h]
            exact mem_filter.2 ⟨mem_univ _, hcomp ▸ hl'⟩
        have := card_le_card h2
        rw [card_pair hll] at this
        omega
      · push Not at hr
        have hroot := Net.Cycle.component_root Ω hr.1
        rw [← hr.2] at hroot
        have hout : ∀ i, x i ∈ Ω.component (pos l) → x i ∉ Ω.top.taxa := fun i hi => by
          rw [hroot] at hi
          exact (mem_sdiff.1 hi).2
        have hsub : (univ.filter fun i => x i ∈ Ω.top.taxa) ⊆ ({l, l'} : Finset (Fin 4))ᶜ := by
          intro i hi
          simp only [mem_compl, mem_insert, mem_singleton, not_or]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · subst h
            exact hout i (hmem i) (mem_filter.1 hi).2
          · subst h
            exact hout i hl' (mem_filter.1 hi).2
        have := card_le_card hsub
        rw [card_compl, card_pair hll, Fintype.card_fin] at this
        rw [htop] at this
        omega

/-- The quartet CFs are those of a quartet tree when the two minor CFs are equal and positive and
the three CFs sum to `1`. -/
theorem treeCFs_of (N : PNet X) (a b c e : X)
    (h1 : N.quartetCF a c b e = N.quartetCF a e b c) (hpos : 0 < N.quartetCF a c b e)
    (hsum : N.quartetCF a b c e + N.quartetCF a c b e + N.quartetCF a e b c = 1) :
    ∃ t : ℝ, TreeCFs N a b c e t := by
  refine ⟨-log (3 * N.quartetCF a c b e), ?_, ?_, ?_⟩ <;>
    rw [neg_neg, exp_log (by positivity)] <;> linarith

/-- The quartet CF of a reordering of four taxa, as the probability of a split of the gene trees
of the four taxa in their order. -/
theorem quartetCF_eq_of_perm (N : PNet X) (x : Fin 4 → X) (τ : Equiv.Perm (Fin 4))
    {a b c e : Fin 4} (ha : τ 0 = a) (hb : τ 1 = b) (hc : τ 2 = c) (he : τ 3 = e)
    {S : Finset (Fin 4)} (hS : ({0, 1} : Finset (Fin 4)).map τ.toEmbedding = S) :
    N.quartetCF (x a) (x b) (x c) (x e) = splitProb S (N.forestDist x) := by
  subst ha hb hc he hS
  exact quartetCF_perm N x τ

/-- A split of four lineages and its complement: the one that contains the lineage `0`. -/
def splitRep (T : Finset (Fin 4)) : Finset (Fin 4) := if 0 ∈ T then T else Tᶜ

theorem splitProb_splitRep (T : Finset (Fin 4)) (μ : Finset (Finset (Fin 4)) → ℝ) :
    splitProb T μ = splitProb (splitRep T) μ := by
  unfold splitRep
  split_ifs
  · rfl
  · exact (splitProb_compl T μ).symm

/-- **The lowest subnetwork with three of the four taxa**: a subnetwork `C` of `N` with at least
three of the taxa, whose subnetworks with fewer subnetworks (those below it, among others) hold at
most two. -/
theorem exists_lowest_three (N : PNet X) (x : Fin 4 → X) (hxN : ∀ l, x l ∈ N.taxa) :
    ∃ C ∈ N.subnets, 3 ≤ #(univ.filter fun i => x i ∈ C.taxa) ∧
      ∀ C' ∈ N.subnets, C'.subnets.length < C.subnets.length →
        #(univ.filter fun i => x i ∈ C'.taxa) ≤ 2 := by
  classical
  have hex : ∃ n, ∃ C ∈ N.subnets, 3 ≤ #(univ.filter fun i => x i ∈ C.taxa) ∧
      C.subnets.length = n :=
    ⟨_, N, Net.self_mem_subnets N, by rw [filter_true_of_mem fun l _ => hxN l]; simp, rfl⟩
  obtain ⟨C, hC, h3, hlen⟩ := Nat.find_spec hex
  refine ⟨C, hC, h3, fun C' hC' hlt => ?_⟩
  by_contra h
  exact Nat.find_min hex (hlen ▸ hlt) ⟨C', hC', by omega, rfl⟩

/-- The quartet CF of four distinct lineages `a, b, c, e` of `x`, as the probability of the split
`{a, b} | {c, e}` of the gene trees of `x`. -/
theorem quartetCF_eq_splitProb_distinct (N : PNet X) (x : Fin 4 → X) {a b c e : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    N.quartetCF (x a) (x b) (x c) (x e) = splitProb {a, b} (N.forestDist x) := by
  set τ : Equiv.Perm (Fin 4) := Equiv.ofBijective _
    (Finite.injective_iff_bijective.1 (Matrix.injective_vecFour hab hac hae hbc hbe hce)) with hτ
  have h := quartetCF_perm N x τ
  have hm : ({0, 1} : Finset (Fin 4)).map τ.toEmbedding = {a, b} := by
    simp [hτ]
  rw [hm] at h
  exact h

/-- The two splits other than `{a, b} | {c, e}`, as two of `{0, 1}`, `{0, 2}`, `{0, 3}`. -/
theorem split_cases : ∀ a b c e : Fin 4, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
    (splitRep {a, c} = {0, 2} ∧ splitRep {a, e} = {0, 3}) ∨
    (splitRep {a, c} = {0, 3} ∧ splitRep {a, e} = {0, 2}) ∨
    (splitRep {a, c} = {0, 1} ∧ splitRep {a, e} = {0, 3}) ∨
    (splitRep {a, c} = {0, 3} ∧ splitRep {a, e} = {0, 1}) ∨
    (splitRep {a, c} = {0, 1} ∧ splitRep {a, e} = {0, 2}) ∨
    (splitRep {a, c} = {0, 2} ∧ splitRep {a, e} = {0, 1}) := by
  decide

/-- **Two equal minor CFs make a quartet tree** under A1: if the two splits that separate the taxa
`x a` and `x b` have the same CF, the CFs of the four taxa are those of a quartet tree, since the
CFs are positive (`Snaq.splitProb_pos_of_A1`) and sum to `1` (`Snaq.splitProb_three`). -/
theorem exists_treeCFs_of_eq (N : PNet X) (hA : A1 N) (x : Fin 4 → X) (hxN : ∀ l, x l ∈ N.taxa)
    {a b c e : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e)
    (hce : c ≠ e)
    (heq : N.quartetCF (x a) (x c) (x b) (x e) = N.quartetCF (x a) (x e) (x b) (x c)) :
    ∃ t : ℝ, TreeCFs N (x 0) (x 1) (x 2) (x 3) t ∨ TreeCFs N (x 0) (x 2) (x 1) (x 3) t ∨
      TreeCFs N (x 0) (x 3) (x 1) (x 2) t := by
  set μ := N.forestDist x with hμ
  obtain ⟨hsupp, hsum⟩ := forestDist_supp_four hA.1 x hxN
  have h3 := splitProb_three hsupp hsum
  have p01 := splitProb_pos_of_A1 hA x hxN (S := {0, 1}) (Or.inl rfl)
  have p02 := splitProb_pos_of_A1 hA x hxN (S := {0, 2}) (Or.inr (Or.inl rfl))
  have c0123 : N.quartetCF (x 0) (x 1) (x 2) (x 3) = splitProb {0, 1} μ :=
    quartetCF_eq_splitProb N x
  have c0213 : N.quartetCF (x 0) (x 2) (x 1) (x 3) = splitProb {0, 2} μ :=
    quartetCF_eq_splitProb_distinct N x (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have c0312 : N.quartetCF (x 0) (x 3) (x 1) (x 2) = splitProb {0, 3} μ :=
    quartetCF_eq_splitProb_distinct N x (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have c0321 : N.quartetCF (x 0) (x 3) (x 2) (x 1) = splitProb {0, 3} μ :=
    quartetCF_eq_splitProb_distinct N x (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have c0132 : N.quartetCF (x 0) (x 1) (x 3) (x 2) = splitProb {0, 1} μ :=
    quartetCF_eq_splitProb_distinct N x (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have c0231 : N.quartetCF (x 0) (x 2) (x 3) (x 1) = splitProb {0, 2} μ :=
    quartetCF_eq_splitProb_distinct N x (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have m01 : splitProb {0, 2} μ = splitProb {0, 3} μ → ∃ t : ℝ,
      TreeCFs N (x 0) (x 1) (x 2) (x 3) t ∨ TreeCFs N (x 0) (x 2) (x 1) (x 3) t ∨
        TreeCFs N (x 0) (x 3) (x 1) (x 2) t := fun h => by
    obtain ⟨t, ht⟩ := treeCFs_of N (x 0) (x 1) (x 2) (x 3) (by rw [c0213, c0312, h])
      (by rw [c0213]; exact p02) (by rw [c0123, c0213, c0312]; exact h3)
    exact ⟨t, Or.inl ht⟩
  have m02 : splitProb {0, 1} μ = splitProb {0, 3} μ → ∃ t : ℝ,
      TreeCFs N (x 0) (x 1) (x 2) (x 3) t ∨ TreeCFs N (x 0) (x 2) (x 1) (x 3) t ∨
        TreeCFs N (x 0) (x 3) (x 1) (x 2) t := fun h => by
    obtain ⟨t, ht⟩ := treeCFs_of N (x 0) (x 2) (x 1) (x 3) (by rw [c0123, c0321, h])
      (by rw [c0123]; exact p01) (by rw [c0123, c0213, c0321]; linarith)
    exact ⟨t, Or.inr (Or.inl ht)⟩
  have m03 : splitProb {0, 1} μ = splitProb {0, 2} μ → ∃ t : ℝ,
      TreeCFs N (x 0) (x 1) (x 2) (x 3) t ∨ TreeCFs N (x 0) (x 2) (x 1) (x 3) t ∨
        TreeCFs N (x 0) (x 3) (x 1) (x 2) t := fun h => by
    obtain ⟨t, ht⟩ := treeCFs_of N (x 0) (x 3) (x 1) (x 2) (by rw [c0132, c0231, h])
      (by rw [c0132]; exact p01) (by rw [c0312, c0132, c0231]; linarith)
    exact ⟨t, Or.inr (Or.inr ht)⟩
  rw [quartetCF_eq_splitProb_distinct N x hac hab hae (Ne.symm hbc) hce hbe,
    quartetCF_eq_splitProb_distinct N x hae hab hac (Ne.symm hbe) (Ne.symm hce) hbc,
    splitProb_splitRep {a, c}, splitProb_splitRep {a, e}] at heq
  rcases split_cases a b c e hab hac hae hbc hbe hce with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at heq
  · exact m01 heq
  · exact m01 heq.symm
  · exact m02 heq
  · exact m02 heq.symm
  · exact m03 heq
  · exact m03 heq.symm

open Matrix in
/-- **The reduction to one hybridization or none** (main text; S1 Text, §1.2-1.3). Let `C` be the
lowest subnetwork of `N` with three of the four taxa (`Snaq.exists_lowest_three`). The cycles above
`C`, or outside it, have the three or four taxa of `C` in one component: they do not affect the CFs
(S1 Text, §2.2, `Snaq.quartetCF_eq_sum_subnet`). The cycles inside the subnetworks attached to `C`,
which hold at most two of the taxa each, are replaced by the transformed lengths of their pairs
(the subnetwork equivalence, `Snaq.forestDist_vecMul_pair`). What remains is a network with
`h = 0` or `1`:

* `C` is a tree node: the quartet tree (`Snaq.tree_typeZero`);
* `C` is the top node of a cycle with the four taxa in four components: the 4-cycle (the first
  case);
* `C` is the top node of a cycle of type 1 relative to the four taxa: its CFs are those of the
  network with the cycle replaced by an edge of transformed length (`Snaq.cycle_typeOne`, through
  Subnetworks 1, 2 and 4 of S1 Text on a cycle of any size).

In the last two cases with a pair `{x a, x b}`, the two splits that separate it have the same CF. -/
theorem cycle_or_typeOne (N : PNet X) (hN : N.leaves.Nodup) (x : Fin 4 → X)
    (hx : Function.Injective x) (hxN : ∀ l, x l ∈ N.taxa) :
    (∃ (Ω : N.Cycle) (pos : Fin 4 → ℕ), Function.Injective pos ∧ (∀ l, pos l < Ω.size) ∧
      ∀ l, x l ∈ Ω.component (pos l)) ∨
    ∃ a b c e : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
      N.quartetCF (x a) (x c) (x b) (x e) = N.quartetCF (x a) (x e) (x b) (x c) := by
  classical
  obtain ⟨C, hC, h3, hmin⟩ := exists_lowest_three N x hxN
  have hfourth : ∀ l l' k : Fin 4, ∃ k' : Fin 4, k' ≠ l ∧ k' ≠ l' ∧ k' ≠ k := by decide
  have hcompl : ∀ l l' : Fin 4, l ≠ l' → ∃ k k' : Fin 4, k ≠ k' ∧ k ≠ l ∧ k ≠ l' ∧ k' ≠ l ∧
      k' ≠ l' := by decide
  have hinj4 : ∀ (a b c e : Fin 4), a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
      Function.Injective ![x a, x b, x c, x e] := fun a b c e hab hac hae hbc hbe hce => by
    have : ![x a, x b, x c, x e] = x ∘ ![a, b, c, e] := by
      funext l
      fin_cases l <;> rfl
    rw [this]
    exact hx.comp (Matrix.injective_vecFour hab hac hae hbc hbe hce)
  match C, hC, h3, hmin with
  | .leaf z, _, h3, _ =>
      exfalso
      have : #(univ.filter fun i => x i ∈ (Phylogenetics.Net.leaf z).taxa) ≤ 1 :=
        card_le_one.2 fun a ha b hb => hx (by
          simp only [mem_filter, mem_univ, true_and, Phylogenetics.Net.taxa,
            Phylogenetics.Net.leaves, List.toFinset_cons, List.toFinset_nil, insert_empty,
            mem_singleton] at ha hb
          rw [ha, hb])
      omega
  | .tree ℓ₁ C₁ ℓ₂ C₂, hC, h3, hmin =>
      right
      have hsub₁ : C₁ ∈ N.subnets := Net.mem_subnets_trans hC (by
        simp [Phylogenetics.Net.subnets, Net.self_mem_subnets])
      have hsub₂ : C₂ ∈ N.subnets := Net.mem_subnets_trans hC (by
        simp [Phylogenetics.Net.subnets, Net.self_mem_subnets])
      have hc₁ := hmin C₁ hsub₁ (by simp [Phylogenetics.Net.subnets])
      have hc₂ := hmin C₂ hsub₂
        (by simp only [Phylogenetics.Net.subnets, List.length_cons, List.length_append]; omega)
      have hnd : (C₁.leaves ++ C₂.leaves).Nodup :=
        (Net.leaves_sublist_of_mem_subnets hC).nodup hN
      have hdisj : ∀ z, z ∈ C₁.taxa → z ∉ C₂.taxa := fun z h1 h2 => by
        simp only [Phylogenetics.Net.taxa, List.mem_toFinset] at h1 h2
        exact (List.nodup_append.1 hnd).2.2 z h1 z h2 rfl
      have htaxa : ∀ z, z ∈ (Phylogenetics.Net.tree ℓ₁ C₁ ℓ₂ C₂).taxa ↔
          z ∈ C₁.taxa ∨ z ∈ C₂.taxa := fun z => by
        simp [Phylogenetics.Net.taxa, Phylogenetics.Net.leaves]
      have hcount : #(univ.filter fun i => x i ∈ (Phylogenetics.Net.tree ℓ₁ C₁ ℓ₂ C₂).taxa) ≤
          #(univ.filter fun i => x i ∈ C₁.taxa) + #(univ.filter fun i => x i ∈ C₂.taxa) := by
        refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
        rw [mem_filter, htaxa] at hi
        rcases hi.2 with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
      -- the child `M` with a pair, the other child `M'` with at least one taxon
      have key : ∀ (M M' : PNet X) (b b' : ℝ), M ∈ N.subnets → M' ∈ N.subnets →
          (∀ s : Fin 4 → X, (Phylogenetics.Net.tree ℓ₁ C₁ ℓ₂ C₂).forestDist s =
            forestUnion (M.forestDist s ᵥ* kingmanTransition b)
              (M'.forestDist s ᵥ* kingmanTransition b')) →
          (∀ z, z ∈ M.taxa ∨ z ∈ M'.taxa → z ∈ (Phylogenetics.Net.tree ℓ₁ C₁ ℓ₂ C₂).taxa) →
          (∀ z, z ∈ M.taxa → z ∉ M'.taxa) → #(univ.filter fun i => x i ∈ M.taxa) = 2 →
          1 ≤ #(univ.filter fun i => x i ∈ M'.taxa) →
          ∃ a b c e : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
            N.quartetCF (x a) (x c) (x b) (x e) = N.quartetCF (x a) (x e) (x b) (x c) := by
        intro M M' b b' hM hM' hfd ht hd h2 h1
        obtain ⟨l, l', hll, hT⟩ := card_eq_two.1 h2
        have hinM : ∀ i, x i ∈ M.taxa ↔ i = l ∨ i = l' := fun i => by
          have := congrArg (i ∈ ·) hT
          simpa using this
        obtain ⟨k, hk⟩ := card_pos.1 h1
        have hkM' : x k ∈ M'.taxa := (mem_filter.1 hk).2
        have hkl : k ≠ l := fun h => hd _ ((hinM k).2 (Or.inl h)) hkM'
        have hkl' : k ≠ l' := fun h => hd _ ((hinM k).2 (Or.inr h)) hkM'
        obtain ⟨k', hk'l, hk'l', hk'k⟩ := hfourth l l' k
        have hkM : x k ∉ M.taxa := fun h => hd _ h hkM'
        have hk'M : x k' ∉ M.taxa := fun h => by
          rcases (hinM k').1 h with h | h
          · exact hk'l h
          · exact hk'l' h
        have hres := tree_typeZero N hN hC hM hM' hfd ht ![x l, x l', x k, x k']
          (fun i => by fin_cases i <;> exact hxN _)
          (by
            ext i
            fin_cases i
            · simp [(hinM l).2 (Or.inl rfl)]
            · simp [(hinM l').2 (Or.inr rfl)]
            · simp [hkM]
            · simp [hk'M])
          (by
            by_cases h3 : x k' ∈ M'.taxa
            · right
              ext i
              fin_cases i
              · simp [hd _ ((hinM l).2 (Or.inl rfl))]
              · simp [hd _ ((hinM l').2 (Or.inr rfl))]
              · simp [hkM']
              · simp [h3]
            · left
              ext i
              fin_cases i
              · simp [hd _ ((hinM l).2 (Or.inl rfl))]
              · simp [hd _ ((hinM l').2 (Or.inr rfl))]
              · simp [hkM']
              · simp [h3])
        exact ⟨l, l', k, k', hll, Ne.symm hkl, Ne.symm hk'l, Ne.symm hkl', Ne.symm hk'l',
          Ne.symm hk'k, hres⟩
      by_cases h2 : #(univ.filter fun i => x i ∈ C₁.taxa) = 2
      · exact key C₁ C₂ ℓ₁ ℓ₂ hsub₁ hsub₂ (fun s => rfl)
          (fun z hz => (htaxa z).2 hz) hdisj h2 (by omega)
      · exact key C₂ C₁ ℓ₂ ℓ₁ hsub₂ hsub₁
          (fun s => by
            simp only [Phylogenetics.Net.forestDist]
            exact forestUnion_comm _ _)
          (fun z hz => (htaxa z).2 hz.symm) (fun z h2 h1 => hdisj z h1 h2) (by omega) (by omega)
  | .cycle γ S₁ S₂ ℓ B, hC, h3, hmin =>
      set Ω : N.Cycle := ⟨γ, S₁, S₂, ℓ, B, hC⟩ with hΩ
      have htop : Ω.top = Phylogenetics.Net.cycle γ S₁ S₂ ℓ B := rfl
      choose pos hpos hmem using fun l => exists_mem_component Ω (hxN l)
      -- at most two taxa at a position, at most one at the position of the root
      have hbound : ∀ p, (Ω.top = N ∨ p ≠ Ω.side₁.nodes.length + 1) →
          #(univ.filter fun l => pos l = p) ≤ 2 := by
        intro p hp
        by_cases hps : p < Ω.size
        · obtain ⟨b, M, hM⟩ := exists_cyclePendants Ω hps hp
          have hc := component_eq_of_cyclePendants Ω hps hM
          obtain ⟨hMt, hMlt⟩ := cyclePendants_mem_subnets Ω hM
          refine (card_le_card fun l hl => ?_).trans
            (hmin M (Net.mem_subnets_trans hC hMt) hMlt)
          have hl' := (mem_filter.1 hl).2
          exact mem_filter.2 ⟨mem_univ _, hc ▸ hl' ▸ hmem l⟩
        · rw [filter_false_of_mem fun l _ (h : pos l = p) => hps (h ▸ hpos l)]
          simp
      have hroot : Ω.top ≠ N → #(univ.filter fun l => pos l = Ω.side₁.nodes.length + 1) ≤ 1 := by
        intro hne
        have hc := Net.Cycle.component_root Ω hne
        have hout : (univ.filter fun l => pos l = Ω.side₁.nodes.length + 1) ⊆
            univ.filter fun l => ¬ x l ∈ Ω.top.taxa := fun l hl => by
          have hl' := (mem_filter.1 hl).2
          have := hmem l
          rw [hl', hc] at this
          exact mem_filter.2 ⟨mem_univ _, (mem_sdiff.1 this).2⟩
        have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4)))
          (fun l => x l ∈ Ω.top.taxa)
        rw [card_univ, Fintype.card_fin] at hsplit
        rw [htop] at hsplit hout
        have := card_le_card hout
        omega
      have htwo : ∀ p, #(univ.filter fun l => pos l = p) ≤ 2 := fun p => by
        by_cases hp : Ω.top = N ∨ p ≠ Ω.side₁.nodes.length + 1
        · exact hbound p hp
        · push Not at hp
          rw [hp.2]
          exact (hroot hp.1).trans (by norm_num)
      by_cases hinj : Function.Injective pos
      · exact Or.inl ⟨Ω, pos, hinj, hpos, hmem⟩
      right
      obtain ⟨l, l', hpp, hll⟩ : ∃ l l', pos l = pos l' ∧ l ≠ l' := by
        unfold Function.Injective at hinj
        push Not at hinj
        exact hinj
      obtain ⟨k, k', hkk, hkl, hkl', hk'l, hk'l'⟩ := hcompl l l' hll
      have hthree : ∀ k, k ≠ l → k ≠ l' → pos k ≠ pos l := fun k h1 h2 h => by
        have hsub : ({l, l', k} : Finset (Fin 4)) ⊆ univ.filter fun i => pos i = pos l := by
          intro i hi
          simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · simp
          · simp [hpp]
          · simp [h]
        have := (card_le_card hsub).trans (htwo (pos l))
        rw [card_insert_of_notMem (by simp [hll, Ne.symm h1]),
          card_pair (Ne.symm h2)] at this
        omega
      have hpend : pos k = pos k' → Ω.top = N ∨ pos k ≠ Ω.side₁.nodes.length + 1 := by
        intro h
        by_contra hc
        push Not at hc
        have hsub : ({k, k'} : Finset (Fin 4)) ⊆
            univ.filter fun i => pos i = Ω.side₁.nodes.length + 1 := by
          intro i hi
          simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl
          · simp [hc.2]
          · simp [← h, hc.2]
        have := (card_le_card hsub).trans (hroot hc.1)
        rw [card_pair hkk] at this
        omega
      have hres := cycle_typeOne N hN Ω ![x l, x l', x k, x k']
        (hinj4 _ _ _ _ hll (Ne.symm hkl) (Ne.symm hk'l) (Ne.symm hkl') (Ne.symm hk'l') hkk)
        ![pos l, pos l', pos k, pos k'] (fun i => by fin_cases i <;> exact hpos _)
        (fun i => by fin_cases i <;> exact hmem _) hpp.symm (hthree k hkl hkl')
        (hthree k' hk'l hk'l') hpend
      exact ⟨l, l', k, k', hll, Ne.symm hkl, Ne.symm hk'l, Ne.symm hkl', Ne.symm hk'l', hkk, hres⟩

/-- **A 4-taxon network reduces to one hybridization or none** (`snaq:reduce4`; main text, "by
reducing each network to an equivalent network with `h = 0` or `1` and transformed branch lengths").
For four taxa of a level-1 network under A1, either a cycle has them in four distinct components
(their CFs are then those of a 4-cycle with the cycle's parameters, `Phylogenetics.nmsc_quartetCF`),
or their CFs are those of a quartet tree with a transformed internal length `t ∈ ℝ`, for one of the
three splits.

The reduction is `Snaq.cycle_or_typeOne`: every cycle that does not separate the four taxa into four
components is of type 1 relative to them and is replaced by an edge of transformed length, which
leaves a network with no hybridization (a quartet tree) or with the one cycle that separates them.
The quartet tree has two equal minor CFs, positive under A1 (`Snaq.splitProb_pos_of_A1`), and the
CFs sum to `1` (`Snaq.exists_treeCFs_of_eq`). -/
theorem reduce4 (N : PNet X) (hA : A1 N) (x : Fin 4 → X) (hx : Function.Injective x)
    (hxN : ∀ l, x l ∈ N.taxa) :
    (∃ (Ω : N.Cycle) (pos : Fin 4 → ℕ), Function.Injective pos ∧ (∀ l, pos l < Ω.size) ∧
      ∀ l, x l ∈ Ω.component (pos l)) ∨
    ∃ t : ℝ, TreeCFs N (x 0) (x 1) (x 2) (x 3) t ∨ TreeCFs N (x 0) (x 2) (x 1) (x 3) t ∨
      TreeCFs N (x 0) (x 3) (x 1) (x 2) t := by
  rcases cycle_or_typeOne N hA.1 x hx hxN with h | ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, heq⟩
  · exact Or.inl h
  · exact Or.inr (exists_treeCFs_of_eq N hA x hxN hab hac hae hbc hbe hce heq)

/-- **A 4-taxon network reduces to one hybridization or none, by exchangeability**: the same result
as `Snaq.reduce4`, by a simpler argument than the paper's, recorded among the simpler proofs and not
used in place of the paper's. A subnetwork that holds exactly two of the four taxa sends them to its
root apart or coalesced, and the rest of the network does not tell them apart
(`Snaq.forestDist_swap_of_pair`), so the two splits that separate them have equal CFs, positive
under A1 (`Snaq.splitProb_pos_of_A1`), and the CFs are those of a quartet tree. If no subnetwork
holds exactly two of the taxa, a cycle has them in four distinct components
(`Snaq.pair_or_cycle`). -/
theorem reduce4_direct (N : PNet X) (hA : A1 N) (x : Fin 4 → X) (hx : Function.Injective x)
    (hxN : ∀ l, x l ∈ N.taxa) :
    (∃ (Ω : N.Cycle) (pos : Fin 4 → ℕ), Function.Injective pos ∧ (∀ l, pos l < Ω.size) ∧
      ∀ l, x l ∈ Ω.component (pos l)) ∨
    ∃ t : ℝ, TreeCFs N (x 0) (x 1) (x 2) (x 3) t ∨ TreeCFs N (x 0) (x 2) (x 1) (x 3) t ∨
      TreeCFs N (x 0) (x 3) (x 1) (x 2) t := by
  rcases pair_or_cycle N x hx hxN with ⟨M, hM, l, l', hll, hT⟩ | h
  · right
    set μ := N.forestDist x with hμ
    obtain ⟨hsupp, hsum⟩ := forestDist_supp_four hA.1 x hxN
    have h3 := splitProb_three hsupp hsum
    have p01 := splitProb_pos_of_A1 hA x hxN (S := {0, 1}) (Or.inl rfl)
    have p02 := splitProb_pos_of_A1 hA x hxN (S := {0, 2}) (Or.inr (Or.inl rfl))
    have c0123 : N.quartetCF (x 0) (x 1) (x 2) (x 3) = splitProb {0, 1} μ :=
      quartetCF_eq_splitProb N x
    have c0213 : N.quartetCF (x 0) (x 2) (x 1) (x 3) = splitProb {0, 2} μ :=
      quartetCF_eq_of_perm N x (Equiv.swap 1 2) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have c0312 : N.quartetCF (x 0) (x 3) (x 1) (x 2) = splitProb {0, 3} μ :=
      quartetCF_eq_of_perm N x (Equiv.swap 1 3 * Equiv.swap 2 3) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have c0321 : N.quartetCF (x 0) (x 3) (x 2) (x 1) = splitProb {0, 3} μ :=
      quartetCF_eq_of_perm N x (Equiv.swap 1 3) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have c0132 : N.quartetCF (x 0) (x 1) (x 3) (x 2) = splitProb {0, 1} μ :=
      quartetCF_eq_of_perm N x (Equiv.swap 2 3) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have c0231 : N.quartetCF (x 0) (x 2) (x 3) (x 1) = splitProb {0, 2} μ :=
      quartetCF_eq_of_perm N x (Equiv.swap 2 3 * Equiv.swap 1 3) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have m01 : splitProb {0, 2} μ = splitProb {0, 3} μ → ∃ t : ℝ,
        TreeCFs N (x 0) (x 1) (x 2) (x 3) t ∨ TreeCFs N (x 0) (x 2) (x 1) (x 3) t ∨
          TreeCFs N (x 0) (x 3) (x 1) (x 2) t := fun h => by
      obtain ⟨t, ht⟩ := treeCFs_of N (x 0) (x 1) (x 2) (x 3) (by rw [c0213, c0312, h])
        (by rw [c0213]; exact p02) (by rw [c0123, c0213, c0312]; exact h3)
      exact ⟨t, Or.inl ht⟩
    have m02 : splitProb {0, 1} μ = splitProb {0, 3} μ → ∃ t : ℝ,
        TreeCFs N (x 0) (x 1) (x 2) (x 3) t ∨ TreeCFs N (x 0) (x 2) (x 1) (x 3) t ∨
          TreeCFs N (x 0) (x 3) (x 1) (x 2) t := fun h => by
      obtain ⟨t, ht⟩ := treeCFs_of N (x 0) (x 2) (x 1) (x 3) (by rw [c0123, c0321, h])
        (by rw [c0123]; exact p01) (by rw [c0123, c0213, c0321]; linarith)
      exact ⟨t, Or.inr (Or.inl ht)⟩
    have m03 : splitProb {0, 1} μ = splitProb {0, 2} μ → ∃ t : ℝ,
        TreeCFs N (x 0) (x 1) (x 2) (x 3) t ∨ TreeCFs N (x 0) (x 2) (x 1) (x 3) t ∨
          TreeCFs N (x 0) (x 3) (x 1) (x 2) t := fun h => by
      obtain ⟨t, ht⟩ := treeCFs_of N (x 0) (x 3) (x 1) (x 2) (by rw [c0132, c0231, h])
        (by rw [c0132]; exact p01) (by rw [c0312, c0132, c0231]; linarith)
      exact ⟨t, Or.inr (Or.inr ht)⟩
    have hsw : ∀ S, splitProb S μ =
        splitProb (splitRep (S.map (Equiv.swap l l').toEmbedding)) μ := fun S => by
      rw [← splitProb_splitRep]
      exact splitProb_swap_of_pair N hA.1 hM x hll hT S
    fin_cases l <;> fin_cases l' <;> simp only [ne_eq, not_true_eq_false] at hll
    all_goals first
      | (apply m01; rw [hsw {0, 2}]; refine congrArg (fun S => splitProb S μ) ?_; decide)
      | (apply m02; rw [hsw {0, 1}]; refine congrArg (fun S => splitProb S μ) ?_; decide)
      | (apply m03; rw [hsw {0, 1}]; refine congrArg (fun S => splitProb S μ) ?_; decide)
  · exact Or.inl h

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

/-- The subnetwork of `figureS1Left` below the hybrid node of its top cycle, which holds `A` and
`B`: the 2-cycles `L₂`, `L₁` above the 3-cycle `J₁` on the pendant edges of `A` and `B`. -/
def figureS1LeftBelow (γ : Fin 4 → ℝ) (ℓ : Fin 17 → ℝ) : PNet (Fin 4) :=
  .cycle (γ 2) (.hyb (ℓ 8)) (.hyb (ℓ 9)) (ℓ 10)
    (.cycle (γ 1) (.hyb (ℓ 5)) (.hyb (ℓ 6)) (ℓ 7)
      (.cycle (γ 0) (.node (ℓ 0) (ℓ 1) (.leaf 1) (.hyb (ℓ 2))) (.hyb (ℓ 3)) (ℓ 4) (.leaf 0)))

theorem figureS1Left_eq (γ : Fin 4 → ℝ) (ℓ : Fin 17 → ℝ) (s : ℝ) :
    figureS1Left γ ℓ s = .tree s (.leaf 3) (ℓ 11 - s) (.cycle (γ 3)
      (.node (ℓ 12) (ℓ 13) (.leaf 2) (.hyb (ℓ 14))) (.hyb (ℓ 15)) (ℓ 16) (figureS1LeftBelow γ ℓ)) :=
  rfl

/-- **The transformed length of Fig. S1, left** (S1 Text, §1.3, with Subnetworks 2 and 4): the
separation of `A` and `B` at the hybrid node of the top cycle, through the 3-cycle `J₁`, the
2-cycles `L₁`, `L₂` and the edges between them. -/
theorem pairSep_figureS1LeftBelow (γ : Fin 4 → ℝ) (ℓ : Fin 17 → ℝ) :
    pairSep (figureS1LeftBelow γ ℓ) (ℓ 16) 0 1 =
      ((1 - γ 0) + γ 0 * exp (-ℓ 0)) * exp (-ℓ 7) *
        (γ 1 ^ 2 * exp (-ℓ 5) + 2 * γ 1 * (1 - γ 1) + (1 - γ 1) ^ 2 * exp (-ℓ 6)) * exp (-ℓ 10) *
        (γ 2 ^ 2 * exp (-ℓ 8) + 2 * γ 2 * (1 - γ 2) + (1 - γ 2) ^ 2 * exp (-ℓ 9)) *
          exp (-ℓ 16) := by
  unfold figureS1LeftBelow
  set J : PNet (Fin 4) :=
    .cycle (γ 0) (.node (ℓ 0) (ℓ 1) (.leaf 1) (.hyb (ℓ 2))) (.hyb (ℓ 3)) (ℓ 4) (.leaf 0) with hJ
  set L₁ : PNet (Fin 4) := .cycle (γ 1) (.hyb (ℓ 5)) (.hyb (ℓ 6)) (ℓ 7) J with hL₁
  set L₂ : PNet (Fin 4) := .cycle (γ 2) (.hyb (ℓ 8)) (.hyb (ℓ 9)) (ℓ 10) L₁ with hL₂
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have hJn : J.leaves.Nodup := by simp [hJ, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves]
  have hL₁n : L₁.leaves.Nodup := by
    simp [hL₁, hJ, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves]
  have hL₂n : L₂.leaves.Nodup := by
    simp [hL₂, hL₁, hJ, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves]
  have hmem : ∀ M ∈ [J, L₁, L₂], (0 : Fin 4) ∈ M.taxa ∧ (1 : Fin 4) ∈ M.taxa := by
    simp [hL₂, hL₁, hJ, Phylogenetics.Net.taxa, Phylogenetics.Net.leaves,
      Phylogenetics.Side.leaves]
  obtain ⟨hJ0, hJ1⟩ := hmem J (by simp)
  obtain ⟨hL₁0, hL₁1⟩ := hmem L₁ (by simp)
  obtain ⟨hL₂0, hL₂1⟩ := hmem L₂ (by simp)
  rw [pairSep_eq_mul_exp' L₂ hL₂n hL₂0 hL₂1 h01, hL₂,
    pairSep_twoCycle _ _ _ _ L₁ hL₁n hL₁0 hL₁1 h01, pairSep_eq_mul_exp' L₁ hL₁n hL₁0 hL₁1 h01,
    hL₁, pairSep_twoCycle _ _ _ _ J hJn hJ0 hJ1 h01, pairSep_eq_mul_exp' J hJn hJ0 hJ1 h01, hJ,
    pairSep_hybridLeaf _ _ _ _ _ _ h01]

/-- **The quartet CFs of Fig. S1, left** (S1 Text, §1.3): those of Network 1 whose cherry `AB` is
at the top of an edge of the transformed length `t`, `e^{-t}` the separation of `A` and `B` at the
hybrid node of the top cycle (`Snaq.pairSep_figureS1LeftBelow`). -/
theorem figureS1Left_quartetCF (γ : Fin 4 → ℝ) (ℓ : Fin 17 → ℝ) (s t : ℝ)
    (ht : pairSep (figureS1LeftBelow γ ℓ) (ℓ 16) 0 1 = exp (-t)) :
    (figureS1Left γ ℓ s).quartetCF 0 1 2 3 = net1Major (γ 3) (ℓ 12) (ℓ 14) (ℓ 15) t ∧
    (figureS1Left γ ℓ s).quartetCF 0 2 1 3 = net1Minor (γ 3) (ℓ 12) (ℓ 14) (ℓ 15) t ∧
    (figureS1Left γ ℓ s).quartetCF 0 3 1 2 = net1Minor (γ 3) (ℓ 12) (ℓ 14) (ℓ 15) t := by
  have hB : (figureS1LeftBelow γ ℓ).leaves.Nodup := by
    simp [figureS1LeftBelow, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves]
  have hTB : ∀ i : Fin 4, i ∈ (figureS1LeftBelow γ ℓ).taxa ↔ i = 0 ∨ i = 1 := by
    intro i
    simp only [figureS1LeftBelow, Phylogenetics.Net.taxa, Phylogenetics.Net.leaves,
      Phylogenetics.Side.leaves, List.nil_append, List.append_nil, List.cons_append,
      List.toFinset_cons, List.toFinset_nil, insert_empty, mem_insert, mem_singleton]
    tauto
  obtain ⟨c1, c2, c3⟩ := cherryNet_0123 s (ℓ 11 - s) 1 1 (γ 3) (ℓ 12) (ℓ 13) (ℓ 14) (ℓ 15) t
  rw [figureS1Left_eq]
  refine ⟨?_, ?_, ?_⟩
  · refine (quartetCF_replace_cherry s (ℓ 11 - s) (γ 3) (.leaf 3) _ _ _ hB (ℓ 16) t 1 1
      ![0, 1, 2, 3] (by decide) (l := 0) (l' := 1) (by decide)
      (by ext i; fin_cases i <;> simp [hTB]) ht).trans ?_
    exact c1
  · refine (quartetCF_replace_cherry s (ℓ 11 - s) (γ 3) (.leaf 3) _ _ _ hB (ℓ 16) t 1 1
      ![0, 2, 1, 3] (by decide) (l := 0) (l' := 2) (by decide)
      (by ext i; fin_cases i <;> simp [hTB]) ht).trans ?_
    exact c2
  · refine (quartetCF_replace_cherry s (ℓ 11 - s) (γ 3) (.leaf 3) _ _ _ hB (ℓ 16) t 1 1
      ![0, 3, 1, 2] (by decide) (l := 0) (l' := 2) (by decide)
      (by ext i; fin_cases i <;> simp [hTB]) ht).trans ?_
    exact c3

/-- The subnetwork of `figureS1Right` below the hybrid node of its top cycle, which holds the taxa
`1` and `2`: the 3-cycle on their pendant edges. -/
def figureS1RightBelow (γ : Fin 2 → ℝ) (ℓ : Fin 11 → ℝ) : PNet (Fin 4) :=
  .cycle (γ 1) (.node (ℓ 0) (ℓ 1) (.leaf 2) (.hyb (ℓ 2))) (.hyb (ℓ 3)) (ℓ 4) (.leaf 1)

theorem figureS1Right_eq (γ : Fin 2 → ℝ) (ℓ : Fin 11 → ℝ) (s : ℝ) :
    figureS1Right γ ℓ s = .tree s (.leaf 0) (ℓ 5 - s) (.cycle (γ 0)
      (.node (ℓ 6) (ℓ 7) (.leaf 3) (.hyb (ℓ 8))) (.hyb (ℓ 9)) (ℓ 10) (figureS1RightBelow γ ℓ)) :=
  rfl

/-- **The transformed length of Fig. S1, right** (Subnetwork 2 of S1 Text): the separation of the
taxa `1` and `2` at the hybrid node of the top cycle. -/
theorem pairSep_figureS1RightBelow (γ : Fin 2 → ℝ) (ℓ : Fin 11 → ℝ) :
    pairSep (figureS1RightBelow γ ℓ) (ℓ 10) 1 2 = ((1 - γ 1) + γ 1 * exp (-ℓ 0)) * exp (-ℓ 10) := by
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  rw [pairSep_eq_mul_exp' _ (by simp [figureS1RightBelow, Phylogenetics.Net.leaves,
      Phylogenetics.Side.leaves])
    (by simp [figureS1RightBelow, Phylogenetics.Net.taxa, Phylogenetics.Net.leaves,
      Phylogenetics.Side.leaves])
    (by simp [figureS1RightBelow, Phylogenetics.Net.taxa, Phylogenetics.Net.leaves,
      Phylogenetics.Side.leaves]) h12, figureS1RightBelow, pairSep_hybridLeaf _ _ _ _ _ _ h12]

/-- **The quartet CFs of Fig. S1, right** (S1 Text, §1.3): those of Network 1 whose cherry is
`{2, 4}` (taxa `1`, `2`) at the top of an edge of the transformed length `t`. -/
theorem figureS1Right_quartetCF (γ : Fin 2 → ℝ) (ℓ : Fin 11 → ℝ) (s t : ℝ)
    (ht : pairSep (figureS1RightBelow γ ℓ) (ℓ 10) 1 2 = exp (-t)) :
    (figureS1Right γ ℓ s).quartetCF 0 3 1 2 = net1Major (γ 0) (ℓ 6) (ℓ 8) (ℓ 9) t ∧
    (figureS1Right γ ℓ s).quartetCF 0 1 2 3 = net1Minor (γ 0) (ℓ 6) (ℓ 8) (ℓ 9) t ∧
    (figureS1Right γ ℓ s).quartetCF 0 2 1 3 = net1Minor (γ 0) (ℓ 6) (ℓ 8) (ℓ 9) t := by
  have hB : (figureS1RightBelow γ ℓ).leaves.Nodup := by
    simp [figureS1RightBelow, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves]
  have hTB : ∀ i : Fin 4, i ∈ (figureS1RightBelow γ ℓ).taxa ↔ i = 1 ∨ i = 2 := by
    intro i
    simp only [figureS1RightBelow, Phylogenetics.Net.taxa, Phylogenetics.Net.leaves,
      Phylogenetics.Side.leaves, List.nil_append, List.append_nil, List.cons_append,
      List.toFinset_cons, List.toFinset_nil, insert_empty, mem_insert, mem_singleton]
    tauto
  obtain ⟨c1, c2, c3⟩ := cherryNet_1230 s (ℓ 5 - s) 1 1 (γ 0) (ℓ 6) (ℓ 7) (ℓ 8) (ℓ 9) t
  rw [figureS1Right_eq]
  refine ⟨?_, ?_, ?_⟩
  · refine (quartetCF_replace_cherry s (ℓ 5 - s) (γ 0) (.leaf 0) _ _ _ hB (ℓ 10) t 1 1
      ![0, 3, 1, 2] (by decide) (l := 2) (l' := 3) (by decide)
      (by ext i; fin_cases i <;> simp [hTB]) ht).trans ?_
    exact c1
  · refine (quartetCF_replace_cherry s (ℓ 5 - s) (γ 0) (.leaf 0) _ _ _ hB (ℓ 10) t 1 1
      ![0, 1, 2, 3] (by decide) (l := 1) (l' := 2) (by decide)
      (by ext i; fin_cases i <;> simp [hTB]) ht).trans ?_
    exact c2
  · refine (quartetCF_replace_cherry s (ℓ 5 - s) (γ 0) (.leaf 0) _ _ _ hB (ℓ 10) t 1 1
      ![0, 2, 1, 3] (by decide) (l := 2) (l' := 1) (by decide)
      (by ext i; fin_cases i <;> simp [hTB]) ht).trans ?_
    exact c3

/-- **Fig. S1, left: equivalent to a tree with a transformed length** (`snaq:morehyb`): for all
parameters under A1, the CFs are those of a quartet tree with a real internal length.

S1 Text, §1.3, "the subnetwork equivalence just described": the 3-cycle `J₁` (Subnetwork 2) and
the 2-cycles `L₁`, `L₂` (Subnetwork 4) give the cherry `AB` a transformed length
(`Snaq.pairSep_figureS1LeftBelow`), positive under A1, and the CFs are those of Network 1 with that
cherry (`Snaq.figureS1Left_quartetCF`), which are those of a quartet tree (Subnetwork 1,
`Snaq.net1_treeCFs`). -/
theorem figureS1Left_treelike (γ : Fin 4 → ℝ) (ℓ : Fin 17 → ℝ) (s : ℝ)
    (hA : A1 (figureS1Left γ ℓ s)) :
    ∃ t : ℝ, TreeCFs (figureS1Left γ ℓ s) 0 1 2 3 t ∨ TreeCFs (figureS1Left γ ℓ s) 0 2 1 3 t ∨
      TreeCFs (figureS1Left γ ℓ s) 0 3 1 2 t := by
  -- the inheritance probabilities of `J₁`, `L₁`, `L₂`
  have hJ := hA.2.2.2 (γ 0) (.node (ℓ 0) (ℓ 1) (.leaf 1) (.hyb (ℓ 2))) (.hyb (ℓ 3)) (ℓ 4)
    (.leaf 0) (by simp [figureS1Left, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets])
  have hL₁ := hA.2.2.2 (γ 1) (.hyb (ℓ 5)) (.hyb (ℓ 6)) (ℓ 7)
    (.cycle (γ 0) (.node (ℓ 0) (ℓ 1) (.leaf 1) (.hyb (ℓ 2))) (.hyb (ℓ 3)) (ℓ 4) (.leaf 0))
    (by simp [figureS1Left, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets])
  have hL₂ := hA.2.2.2 (γ 2) (.hyb (ℓ 8)) (.hyb (ℓ 9)) (ℓ 10)
    (.cycle (γ 1) (.hyb (ℓ 5)) (.hyb (ℓ 6)) (ℓ 7)
      (.cycle (γ 0) (.node (ℓ 0) (ℓ 1) (.leaf 1) (.hyb (ℓ 2))) (.hyb (ℓ 3)) (ℓ 4) (.leaf 0)))
    (by simp [figureS1Left, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets])
  have hc : ∀ g a b : ℝ, 0 < g → g < 1 →
      0 < g ^ 2 * exp a + 2 * g * (1 - g) + (1 - g) ^ 2 * exp b := fun g a b h0 h1 => by
    have := mul_pos (pow_pos h0 2) (exp_pos a)
    have := mul_pos (pow_pos (sub_pos.2 h1) 2) (exp_pos b)
    nlinarith [mul_pos h0 (sub_pos.2 h1)]
  -- the transformed length of the subnetwork of `A` and `B`
  set p := pairSep (figureS1LeftBelow γ ℓ) (ℓ 16) 0 1 with hp
  have hp0 : 0 < p := by
    rw [hp, pairSep_figureS1LeftBelow]
    have h0 : 0 < (1 - γ 0) + γ 0 * exp (-ℓ 0) := by
      nlinarith [hJ.1, hJ.2, mul_pos hJ.1 (exp_pos (-ℓ 0))]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h0 (exp_pos _))
      (hc _ _ _ hL₁.1 hL₁.2)) (exp_pos _)) (hc _ _ _ hL₂.1 hL₂.2)) (exp_pos _)
  obtain ⟨c1, c2, c3⟩ :=
    figureS1Left_quartetCF γ ℓ s (-log p) (by rw [neg_neg, exp_log hp0])
  -- two equal minor CFs, positive under A1, and the three CFs sum to `1`
  have hxN : ∀ l : Fin 4, (fun l => l) l ∈ (figureS1Left γ ℓ s).taxa := by
    intro l
    fin_cases l <;> simp [figureS1Left, Phylogenetics.Net.taxa, Phylogenetics.Net.leaves,
      Phylogenetics.Side.leaves]
  have hpos : 0 < (figureS1Left γ ℓ s).quartetCF 0 2 1 3 := by
    have h := splitProb_pos_of_A1 hA (fun l => l) hxN (S := {0, 2}) (Or.inr (Or.inl rfl))
    rwa [← quartetCF_eq_splitProb_distinct _ (fun l => l) (a := 0) (b := 2) (c := 1) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h
  -- Subnetwork 1: the quartet tree with the transformed internal length
  obtain ⟨m1, m2⟩ := net1_treeCFs (γ 3) (ℓ 12) (ℓ 14) (ℓ 15) (-log p)
  set E := exp (-(-log p)) * network1Transform (1 - γ 3) (ℓ 14) (ℓ 12) (ℓ 15) with hE
  have hE0 : 0 < E := by
    rw [c2, m2] at hpos
    linarith
  refine ⟨-log E, Or.inl ⟨?_, ?_, ?_⟩⟩ <;> rw [neg_neg, exp_log hE0]
  · rw [c1, m1]
  · rw [c2, m2]
  · rw [c3, m2]

/-- **Fig. S1, left: not always equivalent to a tree with lengths `≥ 0`** (`snaq:morehyb`, E3): for
some parameters under A1 its CFs are those of no quartet tree with an internal edge of length
`≥ 0`; the 3-cycle above the cherry `AB` is Subnetwork 1 of S1 Text.

The parameters: inheritance probabilities `1/2`, hybrid edges of length `0`, the edges `ℓ 0`,
`ℓ 7`, `ℓ 10`, `ℓ 16` between the cherry and the top hybrid node of length `log (100/99)`, the edge
`ℓ 12` from the node of `C` to the top node of length `log 100`, the other edges of length `1`,
`s = 1/2`. With `p = (199/200)(99/100)³` the separation of `A` and `B` at the top hybrid node
(`Snaq.pairSep_figureS1LeftBelow`), `CF_{AB|CD} = 1 - 499p/600 < 1/3` and
`CF_{AC|BD} = CF_{AD|BC} = 499p/1200`. -/
theorem figureS1Left_not_treelike :
    ∃ (γ : Fin 4 → ℝ) (ℓ : Fin 17 → ℝ) (s : ℝ), A1 (figureS1Left γ ℓ s) ∧ ∀ t : ℝ, 0 ≤ t →
      ¬ (TreeCFs (figureS1Left γ ℓ s) 0 1 2 3 t ∨ TreeCFs (figureS1Left γ ℓ s) 0 2 1 3 t ∨
        TreeCFs (figureS1Left γ ℓ s) 0 3 1 2 t) := by
  have hq : 0 < log (100 / 99 : ℝ) := log_pos (by norm_num)
  have hL : 0 < log (100 : ℝ) := log_pos (by norm_num)
  have hqe : exp (-log (100 / 99 : ℝ)) = 99 / 100 := by
    rw [exp_neg, exp_log (by norm_num)]
    norm_num
  set ℓ : Fin 17 → ℝ := ![log (100 / 99), 1, 0, 0, 1, 0, 0, log (100 / 99), 0, 0, log (100 / 99), 1,
    log 100, 1, 0, 0, log (100 / 99)] with hℓ
  refine ⟨fun _ => 1 / 2, ℓ, 1 / 2, ?_, ?_⟩
  · refine ⟨by simp [figureS1Left, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves],
      fun γ a b ℓ B h => by simp [figureS1Left] at h, ?_, ?_⟩
    · simp [hℓ, figureS1Left, Net.EdgesA1, Side.EdgesA1, hq, hL]
      norm_num
    · intro γ S₁ S₂ ℓ B h
      simp [figureS1Left, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  intro t ht hT
  set N := figureS1Left (fun _ => 1 / 2) ℓ (1 / 2) with hN
  set p : ℝ := (1 / 2 + 1 / 2 * (99 / 100)) * (99 / 100) ^ 3 with hp
  have hp0 : 0 < p := by norm_num [hp]
  have hsep : pairSep (figureS1LeftBelow (fun _ => 1 / 2) ℓ) (ℓ 16) 0 1 = exp (-(-log p)) := by
    rw [neg_neg, exp_log hp0, pairSep_figureS1LeftBelow]
    have h0 : ℓ 0 = log (100 / 99) := rfl
    have h5 : ℓ 5 = 0 := rfl
    have h6 : ℓ 6 = 0 := rfl
    have h7 : ℓ 7 = log (100 / 99) := rfl
    have h8 : ℓ 8 = 0 := rfl
    have h9 : ℓ 9 = 0 := rfl
    have h10 : ℓ 10 = log (100 / 99) := rfl
    have h16 : ℓ 16 = log (100 / 99) := rfl
    rw [h0, h5, h6, h7, h8, h9, h10, h16, hqe, neg_zero, exp_zero, hp]
    ring
  obtain ⟨c1, c2, c3⟩ := figureS1Left_quartetCF (fun _ => 1 / 2) ℓ (1 / 2) (-log p) hsep
  have hmaj : net1Major (1 / 2) (ℓ 12) (ℓ 14) (ℓ 15) (-log p) = 1 - 499 / 600 * p := by
    have h12 : ℓ 12 = log 100 := rfl
    have h14 : ℓ 14 = 0 := rfl
    have h15 : ℓ 15 = 0 := rfl
    rw [h12, h14, h15, net1Major, sub_zero, exp_sub, neg_neg, exp_log hp0, exp_log (by norm_num)]
    ring
  have hmin : net1Minor (1 / 2) (ℓ 12) (ℓ 14) (ℓ 15) (-log p) = 499 / 1200 * p := by
    have h12 : ℓ 12 = log 100 := rfl
    have h14 : ℓ 14 = 0 := rfl
    have h15 : ℓ 15 = 0 := rfl
    rw [h12, h14, h15, net1Minor, sub_zero, neg_neg, exp_log hp0, exp_neg, exp_log (by norm_num)]
    ring
  rw [hmaj] at c1
  rw [hmin] at c2 c3
  have het : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hpv : p = 193089501 / 200000000 := by norm_num [hp]
  rcases hT with h | h | h
  · linarith [h.1]
  · have e : N.quartetCF 0 3 2 1 = N.quartetCF 0 3 1 2 := (quartetCF_swap_last N 0 3 1 2).symm
    linarith [h.2.1, h.2.2]
  · have e1 : N.quartetCF 0 1 3 2 = N.quartetCF 0 1 2 3 := (quartetCF_swap_last N 0 1 2 3).symm
    have e2 : N.quartetCF 0 2 3 1 = N.quartetCF 0 2 1 3 := (quartetCF_swap_last N 0 2 1 3).symm
    linarith [h.2.1, h.2.2]

/-- **Fig. S1, right: equivalent to a tree with a transformed length** (`snaq:morehyb`).

S1 Text, §1.3: the 3-cycle above `2` (Subnetwork 2) gives the cherry `{2, 4}` a transformed length
(`Snaq.pairSep_figureS1RightBelow`), positive under A1, and the CFs are those of Network 1 with that
cherry (`Snaq.figureS1Right_quartetCF`), which are those of a quartet tree (Subnetwork 1,
`Snaq.net1_treeCFs`). -/
theorem figureS1Right_treelike (γ : Fin 2 → ℝ) (ℓ : Fin 11 → ℝ) (s : ℝ)
    (hA : A1 (figureS1Right γ ℓ s)) :
    ∃ t : ℝ, TreeCFs (figureS1Right γ ℓ s) 0 1 2 3 t ∨ TreeCFs (figureS1Right γ ℓ s) 0 2 1 3 t ∨
      TreeCFs (figureS1Right γ ℓ s) 0 3 1 2 t := by
  -- the inheritance probability of the 3-cycle above `2` and `4`
  have hγ := hA.2.2.2 (γ 1) (.node (ℓ 0) (ℓ 1) (.leaf 2) (.hyb (ℓ 2))) (.hyb (ℓ 3)) (ℓ 4)
    (.leaf 1) (by simp [figureS1Right, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets])
  -- the transformed length of the subnetwork of `2` and `4`
  set p := pairSep (figureS1RightBelow γ ℓ) (ℓ 10) 1 2 with hp
  have hp0 : 0 < p := by
    rw [hp, pairSep_figureS1RightBelow]
    have h0 : 0 < (1 - γ 1) + γ 1 * exp (-ℓ 0) := by
      nlinarith [hγ.1, hγ.2, mul_pos hγ.1 (exp_pos (-ℓ 0))]
    exact mul_pos h0 (exp_pos _)
  obtain ⟨c1, c2, c3⟩ :=
    figureS1Right_quartetCF γ ℓ s (-log p) (by rw [neg_neg, exp_log hp0])
  -- two equal minor CFs, positive under A1, and the three CFs sum to `1`
  have hxN : ∀ l : Fin 4, (fun l => l) l ∈ (figureS1Right γ ℓ s).taxa := by
    intro l
    fin_cases l <;> simp [figureS1Right, Phylogenetics.Net.taxa, Phylogenetics.Net.leaves,
      Phylogenetics.Side.leaves]
  have e1 := quartetCF_swap_last (figureS1Right γ ℓ s) 0 1 2 3
  have e2 := quartetCF_swap_last (figureS1Right γ ℓ s) 0 2 1 3
  have hpos : 0 < (figureS1Right γ ℓ s).quartetCF 0 1 3 2 := by
    have h := splitProb_pos_of_A1 hA (fun l => l) hxN (S := {0, 1}) (Or.inl rfl)
    rw [← quartetCF_eq_splitProb (figureS1Right γ ℓ s) (fun l => l)] at h
    rw [← e1]
    exact h
  -- Subnetwork 1: the quartet tree with the transformed internal length
  obtain ⟨m1, m2⟩ := net1_treeCFs (γ 0) (ℓ 6) (ℓ 8) (ℓ 9) (-log p)
  set E := exp (-(-log p)) * network1Transform (1 - γ 0) (ℓ 8) (ℓ 6) (ℓ 9) with hE
  have hE0 : 0 < E := by
    rw [← e1, c2, m2] at hpos
    linarith
  refine ⟨-log E, Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩ <;> rw [neg_neg, exp_log hE0]
  · rw [c1, m1]
  · rw [← e1, c2, m2]
  · rw [← e2, c3, m2]

/-- **Fig. S1, right: not always equivalent to a tree with lengths `≥ 0`** (`snaq:morehyb`, E3):
the 3-cycle whose hybrid node is above the cherry `{2, 4}` is Subnetwork 1 of S1 Text.

The parameters: inheritance probabilities `1/2`, hybrid edges of length `0`, the edges `ℓ 0` and
`ℓ 10` of length `log (100/99)`, the edge `ℓ 6` from the node of `10` to the top node of length
`log 100`, the other edges of length `1`, `s = 1/2`. With `p = (199/200)(99/100)` the separation of
`2` and `4` at the top hybrid node (`Snaq.pairSep_figureS1RightBelow`), the CF of the split
`{1, 10} | {2, 4}` is `1 - 499p/600 < 1/3` and the two others are `499p/1200`. -/
theorem figureS1Right_not_treelike :
    ∃ (γ : Fin 2 → ℝ) (ℓ : Fin 11 → ℝ) (s : ℝ), A1 (figureS1Right γ ℓ s) ∧ ∀ t : ℝ, 0 ≤ t →
      ¬ (TreeCFs (figureS1Right γ ℓ s) 0 1 2 3 t ∨ TreeCFs (figureS1Right γ ℓ s) 0 2 1 3 t ∨
        TreeCFs (figureS1Right γ ℓ s) 0 3 1 2 t) := by
  have hq : 0 < log (100 / 99 : ℝ) := log_pos (by norm_num)
  have hL : 0 < log (100 : ℝ) := log_pos (by norm_num)
  have hqe : exp (-log (100 / 99 : ℝ)) = 99 / 100 := by
    rw [exp_neg, exp_log (by norm_num)]
    norm_num
  set ℓ : Fin 11 → ℝ := ![log (100 / 99), 1, 0, 0, 1, 1, log 100, 1, 0, 0, log (100 / 99)] with hℓ
  refine ⟨fun _ => 1 / 2, ℓ, 1 / 2, ?_, ?_⟩
  · refine ⟨by simp [figureS1Right, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves],
      fun γ a b ℓ B h => by simp [figureS1Right] at h, ?_, ?_⟩
    · simp [hℓ, figureS1Right, Net.EdgesA1, Side.EdgesA1, hq, hL]
      norm_num
    · intro γ S₁ S₂ ℓ B h
      simp [figureS1Right, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  intro t ht hT
  set N := figureS1Right (fun _ => 1 / 2) ℓ (1 / 2) with hN
  set p : ℝ := (1 / 2 + 1 / 2 * (99 / 100)) * (99 / 100) with hp
  have hp0 : 0 < p := by norm_num [hp]
  have hsep : pairSep (figureS1RightBelow (fun _ => 1 / 2) ℓ) (ℓ 10) 1 2 = exp (-(-log p)) := by
    rw [neg_neg, exp_log hp0, pairSep_figureS1RightBelow]
    have h0 : ℓ 0 = log (100 / 99) := rfl
    have h10 : ℓ 10 = log (100 / 99) := rfl
    rw [h0, h10, hqe, hp]
    ring
  obtain ⟨c1, c2, c3⟩ := figureS1Right_quartetCF (fun _ => 1 / 2) ℓ (1 / 2) (-log p) hsep
  have h6 : ℓ 6 = log 100 := rfl
  have h8 : ℓ 8 = 0 := rfl
  have h9 : ℓ 9 = 0 := rfl
  have hmaj : net1Major (1 / 2) (ℓ 6) (ℓ 8) (ℓ 9) (-log p) = 1 - 499 / 600 * p := by
    rw [h6, h8, h9, net1Major, sub_zero, exp_sub, neg_neg, exp_log hp0, exp_log (by norm_num)]
    ring
  have hmin : net1Minor (1 / 2) (ℓ 6) (ℓ 8) (ℓ 9) (-log p) = 499 / 1200 * p := by
    rw [h6, h8, h9, net1Minor, sub_zero, neg_neg, exp_log hp0, exp_neg, exp_log (by norm_num)]
    ring
  rw [hmaj] at c1
  rw [hmin] at c2 c3
  have het : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hpv : p = 19701 / 20000 := by norm_num [hp]
  rcases hT with h | h | h
  · linarith [h.2.1, h.2.2]
  · have e : N.quartetCF 0 3 2 1 = N.quartetCF 0 3 1 2 := (quartetCF_swap_last N 0 3 1 2).symm
    linarith [h.2.1, h.2.2]
  · linarith [h.1]

end Snaq
