module

public import Snaq.Components.Pendants
public import Snaq.Components.Context
public import Phylogenetics.NMSC.Level1.Consistency
import all Phylogenetics.NMSC.Level1.Basic
import all Phylogenetics.NMSC.Level1.Process
import all Phylogenetics.NMSC.Level1.Symmetry
import all Phylogenetics.NMSC.Level1.Context
import all Phylogenetics.NMSC.Level1.Arms

/-! # Two taxa in the component of the root

If two of the four taxa, `w = x u` and `w' = x u'`, lie outside a subnetwork `C` of `N` (in the
component of the root of a cycle whose top is `C`), the forest at the root of `C` has the other two
lineages, apart or coalesced. Coalesced, they decide the split; apart, the CF is read from the
context of `C` with two lineages arriving apart at the leaf `none`, which defines
`Snaq.rootPairSep`: it is `1 - (2/3) rootPairSep` if `{u, u'}` is `{0, 1}` or `{2, 3}`, and
`(1/3) rootPairSep` otherwise (`Snaq.splitProb_of_swap`: the context treats the two lineages
arriving at `none` alike). So the CF is `(1 - ρ) s + ρ E`, where `ρ = rootPairSep N C w w'`, `s` is
the score of the cherry `{u, u'}` and `E` is the expected score of the forest at the root of `C`
with the singletons of `u` and `u'` added (`Snaq.quartetCF_eq_root_pair`). `Snaq.pairCycleCF_update`
splits `pairCycleCF` in the same way at the position of a pair. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

universe u

local notation "PNet" => Phylogenetics.Net
local notation "Forest" => Finset (Finset (Fin 4))

/-! ### The probability of a split -/

/-- The probability that the unrooted gene tree has the split `S | Sᶜ`, when the forest with
distribution `μ` enters the population above the root. -/
def splitProb (S : Finset (Fin 4)) (μ : Forest → ℝ) : ℝ :=
  ∑ G, if S ∈ unroot G then (μ ᵥ* kingmanAbsorption) G else 0

/-- The quartet CF is the probability of the split `{0, 1} | {2, 3}`. -/
theorem quartetCF_eq_splitProb {X : Type u} [DecidableEq X] (N : PNet X) (x : Fin 4 → X) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = splitProb {0, 1} (N.forestDist x) := by
  unfold Phylogenetics.Net.quartetCF Phylogenetics.Net.geneTreeDist splitProb
  rw [vec_four_eq]

/-- `splitProb` is linear. -/
theorem splitProb_vecMul (S : Finset (Fin 4)) (μ : Forest → ℝ)
    (M : Matrix Forest Forest ℝ) : splitProb S (μ ᵥ* M) = ∑ F, μ F * splitProb S (M F) := by
  simp only [splitProb, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ => ?_
  split_ifs
  · rw [vecMul_vecMul]
    simp only [vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum]
  · simp

/-- A split and its complement are the same split. -/
theorem splitProb_compl (S : Finset (Fin 4)) (μ : Forest → ℝ) : splitProb Sᶜ μ = splitProb S μ := by
  unfold splitProb
  refine Finset.sum_congr rfl fun G _ => ?_
  have h : Sᶜ ∈ unroot G ↔ S ∈ unroot G := by
    rw [mem_unroot, mem_unroot, compl_compl]
    tauto
  simp only [h]

/-- **Relabelling the lineages** relabels the split. -/
theorem splitProb_relabel (τ : Equiv.Perm (Fin 4)) (S : Finset (Fin 4)) {μ μ' : Forest → ℝ}
    (h : ∀ H, μ' (relabelFamily τ H) = μ H) :
    splitProb S μ' = splitProb (S.map τ.symm.toEmbedding) μ := by
  unfold splitProb
  rw [← Equiv.sum_comp (relabelFamilyEquiv τ)]
  refine Finset.sum_congr rfl fun G _ => ?_
  simp only [relabelFamilyEquiv_apply, unroot_relabelFamily, mem_relabelFamily]
  rw [np_vecMul_relabel τ h (kingmanAbsorption_relabelFamily τ) G]

/-- On a complete good tree, the three splits of the four lineages have total score `1`. -/
private theorem unroot_three {G : Forest} (hG : IsGoodForest G)
    (huniv : (univ : Finset (Fin 4)) ∈ G) :
    (if ({0, 1} : Finset (Fin 4)) ∈ unroot G then (1 : ℝ) else 0) +
      (if ({0, 2} : Finset (Fin 4)) ∈ unroot G then 1 else 0) +
        (if ({0, 3} : Finset (Fin 4)) ∈ unroot G then 1 else 0) = 1 := by
  obtain ⟨C, hC, hC2⟩ := np_exists_card_two hG huniv
  have key : ∀ A : Finset (Fin 4), #A = 2 →
      (if A ∈ unroot G then (1 : ℝ) else 0) = ns_splitScore A G := by
    intro A hA
    have hAu : A ≠ univ := fun h => by rw [h] at hA; simp at hA
    have hAcu : Aᶜ ≠ univ := fun h => by
      have h0 : A = ∅ := by rw [← compl_compl A, h, compl_univ]
      rw [h0] at hA
      simp at hA
    rw [ns_splitScore_of_two hG.1 hC hC2 hA]
    have hmem : A ∈ unroot G ↔ A ∈ G ∨ Aᶜ ∈ G := by
      rw [mem_unroot]
      simp only [hAu, hAcu, ne_eq, not_false_eq_true, and_true]
    by_cases h : A ∈ G ∨ Aᶜ ∈ G
    · rw [ite_eq_left (hmem.2 h)]
      rcases h with h | h
      · rcases ns_laminar_two A C hA hC2 (hG.1.2 A h C hC) with e | e
        · rw [ite_eq_left (Or.inl e)]
        · rw [ite_eq_left (Or.inr e)]
      · rcases ns_laminar_two Aᶜ C (ns_card_compl_two hA) hC2 (hG.1.2 _ h C hC) with e | e
        · rw [ite_eq_left (Or.inr (by rw [← e, compl_compl]))]
        · rw [ite_eq_left (Or.inl (compl_injective e))]
    · rw [ite_eq_right (mt hmem.1 h)]
      refine (ite_eq_right fun e => h ?_).symm
      rcases e with rfl | rfl
      · exact Or.inl hC
      · exact Or.inr (by rwa [compl_compl])
  rw [key _ (by decide), key _ (by decide), key _ (by decide)]
  exact ns_splitScore_sum hG.1

/-- For a probability distribution on good forests of the four lineages, the three splits have
total probability `1`. -/
theorem splitProb_three {μ : Forest → ℝ}
    (hsupp : ∀ G, μ G ≠ 0 → IsGoodForest G ∧ lineages G = univ) (hsum : ∑ G, μ G = 1) :
    splitProb {0, 1} μ + splitProb {0, 2} μ + splitProb {0, 3} μ = 1 := by
  have hfinal : ∀ G G', μ G ≠ 0 → kingmanAbsorption G G' ≠ 0 →
      IsGoodForest G' ∧ (univ : Finset (Fin 4)) ∈ G' := by
    intro G G' hG hG'
    obtain ⟨g1, g2⟩ := hsupp G hG
    obtain ⟨h1, -, h3, h4⟩ := kingmanAbsorption_support_good g1 hG'
    have hne : G.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      rw [lineages_empty] at g2
      exact univ_nonempty.ne_empty g2.symm
    refine ⟨h1, ?_⟩
    have := lineages_mem_of_card_roots_eq_one (h4 hne)
    rwa [h3, g2] at this
  unfold splitProb
  simp only [← Finset.sum_add_distrib]
  have hterm : ∀ G', ((if ({0, 1} : Finset (Fin 4)) ∈ unroot G' then
      (μ ᵥ* kingmanAbsorption) G' else 0) +
      (if ({0, 2} : Finset (Fin 4)) ∈ unroot G' then (μ ᵥ* kingmanAbsorption) G' else 0) +
      (if ({0, 3} : Finset (Fin 4)) ∈ unroot G' then (μ ᵥ* kingmanAbsorption) G' else 0)) =
      ∑ G, μ G * kingmanAbsorption G G' := by
    intro G'
    have h : ∀ G, μ G * kingmanAbsorption G G' *
        ((if ({0, 1} : Finset (Fin 4)) ∈ unroot G' then (1 : ℝ) else 0) +
          (if ({0, 2} : Finset (Fin 4)) ∈ unroot G' then 1 else 0) +
            (if ({0, 3} : Finset (Fin 4)) ∈ unroot G' then 1 else 0)) =
        μ G * kingmanAbsorption G G' := by
      intro G
      by_cases h0 : μ G * kingmanAbsorption G G' = 0
      · rw [h0, zero_mul]
      obtain ⟨g1, g2⟩ := hfinal G G' (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
      rw [unroot_three g1 g2, mul_one]
    rw [← Finset.sum_congr rfl fun G _ => h G, ← Finset.sum_mul]
    simp only [vecMul, dotProduct]
    split_ifs <;> ring
  simp only [hterm]
  rw [Finset.sum_comm, ← hsum]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [← Finset.mul_sum]
  by_cases hG : μ G = 0
  · rw [hG, zero_mul]
  · rw [kingmanAbsorption_sum (hsupp G hG).1.1, mul_one]

/-- **A coalesced pair decides the split.** For a probability distribution on good forests of the
four lineages that contain the cluster `C` of two lineages, the probability of the split
`{0, 1} | {2, 3}` is `1` if `C` is `{0, 1}` or `{2, 3}`, and `0` otherwise. -/
theorem splitProb_coalesced {μ : Forest → ℝ} {C : Finset (Fin 4)} (hC : #C = 2)
    (hsupp : ∀ G, μ G ≠ 0 → IsGoodForest G ∧ C ∈ G ∧ lineages G = univ)
    (hsum : ∑ G, μ G = 1) :
    splitProb {0, 1} μ = if C = {0, 1} ∨ C = {2, 3} then 1 else 0 := by
  set v : ℝ := if C = {0, 1} ∨ C = {2, 3} then 1 else 0 with hv
  have hrow : ∀ G, μ G ≠ 0 → ∑ G', (if ({0, 1} : Finset (Fin 4)) ∈ unroot G' then
      kingmanAbsorption G G' else 0) = v := by
    intro G hG
    obtain ⟨hGg, hCG, hGl⟩ := hsupp G hG
    calc ∑ G', (if ({0, 1} : Finset (Fin 4)) ∈ unroot G' then kingmanAbsorption G G' else 0) =
          ∑ G', kingmanAbsorption G G' * v := by
          refine Finset.sum_congr rfl fun G' _ => ?_
          by_cases hG' : kingmanAbsorption G G' = 0
          · simp [hG']
          obtain ⟨hG'g, hGG', hG'l, hroot⟩ := kingmanAbsorption_support_good hGg hG'
          have huniv : (univ : Finset (Fin 4)) ∈ G' := by
            have := lineages_mem_of_card_roots_eq_one (hroot ⟨C, hCG⟩)
            rwa [hG'l, hGl] at this
          have hs := quartetScore_of_clusters hG'g.1 (M := {0}) (singleton_nonempty 0)
            (C := fun _ => C) fun i _ => ⟨hGG' hCG, hC⟩
          simp only [mem_singleton, exists_eq_left] at hs
          rw [quartetScore_eq_of_univ_mem hG'g huniv] at hs
          rw [hv, ← hs]
          split_ifs <;> simp
      _ = v := by rw [← Finset.sum_mul, kingmanAbsorption_sum hGg.1, one_mul]
  have hswap : ∀ G', (if ({0, 1} : Finset (Fin 4)) ∈ unroot G' then
      (μ ᵥ* kingmanAbsorption) G' else 0) =
        ∑ G, μ G * (if ({0, 1} : Finset (Fin 4)) ∈ unroot G' then
          kingmanAbsorption G G' else 0) := by
    intro G'
    split_ifs <;> simp [vecMul, dotProduct]
  unfold splitProb
  rw [Finset.sum_congr rfl fun G' _ => hswap G', Finset.sum_comm]
  calc ∑ G, ∑ G', μ G * (if ({0, 1} : Finset (Fin 4)) ∈ unroot G' then
        kingmanAbsorption G G' else 0) = ∑ G, μ G * v := by
        refine Finset.sum_congr rfl fun G _ => ?_
        by_cases hG : μ G = 0
        · simp [hG]
        · rw [← Finset.mul_sum, hrow G hG]
    _ = v := by rw [← Finset.sum_mul, hsum, one_mul]

/-! ### The context of a subnetwork with two lineages apart at `none` -/

/-- The expected value of a function of a forest that is one of two given forests. -/
theorem sum_two_point (a b : ℝ) (A B : Forest) (φ : Forest → ℝ) :
    ∑ F, (a • Pi.single A 1 + b • Pi.single B 1 : Forest → ℝ) F * φ F = a * φ A + b * φ B := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, add_mul,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    mem_univ, ite_true]

/-- The six clusters of two of the lineages `0, 1, 2, 3`. -/
theorem card_two_cases : ∀ B : Finset (Fin 4), #B = 2 → B = {0, 1} ∨ B = {2, 3} ∨ B = {0, 2} ∨
    B = {1, 3} ∨ B = {0, 3} ∨ B = {1, 2} := by
  decide

/-- **The splits of a context with two lineages apart at `none`.** If the distribution `μ` of the
gene trees' forests is a probability distribution on good forests of the four lineages, symmetric
under the exchange of the lineages `2` and `3`, then a split other than `{0, 1} | {2, 3}` has
probability `(1 - splitProb {0, 1} μ) / 2`. -/
theorem splitProb_of_swap {μ : Forest → ℝ}
    (hsupp : ∀ G, μ G ≠ 0 → IsGoodForest G ∧ lineages G = univ) (hsum : ∑ G, μ G = 1)
    (hswap : ∀ H, μ (relabelFamily (Equiv.swap 2 3) H) = μ H) {B : Finset (Fin 4)}
    (hB : #B = 2) :
    splitProb B μ = if B = {0, 1} ∨ B = {2, 3} then splitProb {0, 1} μ else
      (1 - splitProb {0, 1} μ) / 2 := by
  have h3 := splitProb_three hsupp hsum
  have hs : splitProb {0, 2} μ = splitProb {0, 3} μ := by
    rw [splitProb_relabel (Equiv.swap 2 3) {0, 2} hswap]
    congr 1
  have hc : ∀ S : Finset (Fin 4), splitProb Sᶜ μ = splitProb S μ := fun S => splitProb_compl S μ
  rcases card_two_cases B hB with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · rw [ite_eq_left (Or.inr rfl), show ({2, 3} : Finset (Fin 4)) = {0, 1}ᶜ by decide, hc]
  · rw [ite_eq_right (by decide)]
    linarith
  · rw [ite_eq_right (by decide), show ({1, 3} : Finset (Fin 4)) = {0, 2}ᶜ by decide, hc]
    linarith
  · rw [ite_eq_right (by decide)]
    linarith
  · rw [ite_eq_right (by decide), show ({1, 2} : Finset (Fin 4)) = {0, 3}ᶜ by decide, hc]
    linarith

/-- Relabelling a set of lineages back and forth. -/
theorem map_eq_iff_eq_map_symm (τ : Equiv.Perm (Fin 4)) (S T : Finset (Fin 4)) :
    S = T.map τ.symm.toEmbedding ↔ S.map τ.toEmbedding = T := by
  constructor
  · rintro rfl
    rw [Finset.map_map]
    simp
  · rintro rfl
    rw [Finset.map_map]
    simp

/-- Four distinct lineages, as a function of `Fin 4`. -/
theorem injective_four {a b c e : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c)
    (hbe : b ≠ e) (hce : c ≠ e) : Function.Injective ![a, b, c, e] := by
  have := hab.symm
  have := hac.symm
  have := hae.symm
  have := hbc.symm
  have := hbe.symm
  have := hce.symm
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

section RootInput

variable {X : Type u} [DecidableEq X]

/-- The forests at the leaves of the context in `Snaq.rootInput`. -/
def rootForest (w w' : X) : Option X → Forest
  | none => {{2}, {3}}
  | some z => ((if z = w then {0} else ∅) ∪ (if z = w' then {1} else ∅) : Finset (Fin 4)).image
      fun l => {l}

/-- `Snaq.rootInput` holds the deterministic forests `rootForest`. -/
theorem rootInput_eq (w w' : X) : rootInput w w' = fun o => Pi.single (rootForest w w' o) 1 := by
  funext o
  cases o with
  | none => rfl
  | some z =>
    simp only [rootInput, rootForest]
    congr 1
    split_ifs <;> simp

/-- The forests of `rootForest` are good. -/
theorem rootForest_good (w w' : X) (o : Option X) : IsGoodForest (rootForest w w' o) := by
  cases o with
  | none =>
    have : ({{2}, {3}} : Forest) = ({2, 3} : Finset (Fin 4)).image fun l => {l} := by decide
    show IsGoodForest {{2}, {3}}
    rw [this]
    exact isGoodForest_singletons _
  | some z => exact isGoodForest_singletons _

/-- The leaves `some z` of the context hold lineages among `0` and `1`. -/
theorem lineages_rootForest_some (w w' z : X) : lineages (rootForest w w' (some z)) ⊆ {0, 1} := by
  simp only [rootForest, lineages_image_singleton]
  split_ifs <;> decide

/-- Distinct leaves of the context hold disjoint lineages. -/
theorem rootForest_disjoint (w w' : X) {a b : Option X} (hab : a ≠ b) :
    Disjoint (lineages (rootForest w w' a)) (lineages (rootForest w w' b)) := by
  have h23 : lineages ({{2}, {3}} : Forest) = {2, 3} := by decide
  have hn : ∀ z, Disjoint (lineages ({{2}, {3}} : Forest)) (lineages (rootForest w w' (some z))) :=
    fun z => by
      rw [h23]
      exact disjoint_of_subset_right (lineages_rootForest_some w w' z) (by decide)
  cases a with
  | none =>
    cases b with
    | none => exact absurd rfl hab
    | some z' => exact hn z'
  | some z =>
    cases b with
    | none => exact (hn z).symm
    | some z' =>
      have hzz : z ≠ z' := fun h => hab (by rw [h])
      simp only [rootForest, lineages_image_singleton]
      refine disjoint_left.2 fun l hl hl' => ?_
      simp only [mem_union] at hl hl'
      split_ifs at hl hl' <;> simp_all

/-- Exchanging the lineages `2` and `3` fixes the forests of `rootForest`. -/
theorem rootForest_swap (w w' : X) (o : Option X) :
    relabelFamily (Equiv.swap 2 3) (rootForest w w' o) = rootForest w w' o := by
  cases o with
  | none =>
    show relabelFamily (Equiv.swap 2 3) ({{2}, {3}} : Forest) = {{2}, {3}}
    decide
  | some z =>
    refine relabel_eq_self fun l hl => ?_
    have := lineages_rootForest_some w w' z hl
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> decide

/-- The forests of the leaves `some z` of the context, relabelled by `τ` (`τ 0 = u`, `τ 1 = u'`):
the singletons of `u` at `w` and of `u'` at `w'`. -/
theorem relabel_rootForest_some {w w' : X} (hww : w ≠ w') (τ : Equiv.Perm (Fin 4)) {u u' : Fin 4}
    (hτ0 : τ 0 = u) (hτ1 : τ 1 = u') (z : X) :
    relabelFamily τ (rootForest w w' (some z)) =
      ((if z = w then {u} else ∅) ∪ (if z = w' then {u'} else ∅) : Finset (Fin 4)).image
        fun l => {l} := by
  simp only [rootForest]
  unfold relabelFamily
  split_ifs with h1 h2 h2
  · exact absurd (h1.symm.trans h2) hww
  · simp [hτ0]
  · simp [hτ1]
  · simp

/-- Each of the four lineages is held by a leaf of the context. -/
theorem mem_lineages_rootForest (w w' : X) (hww : w ≠ w') :
    0 ∈ lineages (rootForest w w' (some w)) ∧ 1 ∈ lineages (rootForest w w' (some w')) ∧
      2 ∈ lineages (rootForest w w' none) ∧ 3 ∈ lineages (rootForest w w' none) := by
  have h23 : lineages ({{2}, {3}} : Forest) = {2, 3} := by decide
  refine ⟨by simp [rootForest], by simp [rootForest, hww.symm], ?_, ?_⟩
  · show 2 ∈ lineages ({{2}, {3}} : Forest)
    rw [h23]
    decide
  · show 3 ∈ lineages ({{2}, {3}} : Forest)
    rw [h23]
    decide

end RootInput

/-- **Two taxa outside a subnetwork `C`**, in the component of the root above it. If exactly the
lineages `u ≠ u'` of the four are sampled outside `C`, the quartet CF is
`(1 - ρ) s + ρ E`: `ρ = rootPairSep N C (x u) (x u')`, `s` is `1` if `{u, u'}` is `{0, 1}` or
`{2, 3}` and `0` otherwise, and `E` is the expected score of the forest at the root of `C` with the
singletons of `u` and `u'` added. -/
theorem quartetCF_eq_root_pair {X : Type u} [DecidableEq X] (N : PNet X) (hN : N.leaves.Nodup)
    (C : PNet X) (hC : C ∈ N.subnets) (x : Fin 4 → X) (hx : Function.Injective x)
    (hxN : ∀ l, x l ∈ N.taxa) {u u' : Fin 4} (huu : u ≠ u')
    (hout : ∀ l, x l ∉ C.taxa ↔ (l = u ∨ l = u')) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) =
      (1 - rootPairSep N C (x u) (x u')) *
          (if ({u, u'} : Finset (Fin 4)) = {0, 1} ∨ ({u, u'} : Finset (Fin 4)) = {2, 3} then 1
            else 0) +
        rootPairSep N C (x u) (x u') *
          ∑ F, forestUnion (C.forestDist x) (Pi.single (apartF u u') 1) F * quartetScore F := by
  -- the other two lineages, sampled from `C`
  obtain ⟨v, v', hvv, hvc⟩ := exists_lt_of_card_eq_two
    (show #(({u, u'} : Finset (Fin 4))ᶜ) = 2 by rw [card_compl, card_pair huu]; rfl)
  have hvu : v ≠ u ∧ v ≠ u' ∧ v' ≠ u ∧ v' ≠ u' := by
    have h1 : v ∈ ({u, u'} : Finset (Fin 4))ᶜ := hvc ▸ mem_insert_self _ _
    have h2 : v' ∈ ({u, u'} : Finset (Fin 4))ᶜ := hvc ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at h1 h2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hin : (univ.filter fun l => x l ∈ C.taxa) = {v, v'} := by
    rw [← hvc]
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_compl, mem_insert, mem_singleton]
    rw [← hout l, not_not]
  have hxv : x v ∈ C.taxa ∧ x v' ∈ C.taxa := by
    have h1 : v ∈ univ.filter fun l => x l ∈ C.taxa := hin ▸ mem_insert_self _ _
    have h2 : v' ∈ univ.filter fun l => x l ∈ C.taxa :=
      hin ▸ mem_insert_of_mem (mem_singleton_self _)
    exact ⟨(mem_filter.1 h1).2, (mem_filter.1 h2).2⟩
  -- the context of `C` and its kernel
  set K := Net.punch C N with hKdef
  have hK : none ∈ K.leaves := Net.none_mem_leaves_punch C N hC
  have hNK : N = K.bind fun o => o.elim C Phylogenetics.Net.leaf := (Net.bind_punch C N).symm
  obtain ⟨hKnd, hCnd, hKC⟩ := ns_context_nodup hN hK hNK
  obtain ⟨Mat, hMat⟩ := ns_net_linear (sampledInput x) K (List.count_eq_one_of_mem hKnd hK)
  have hMF : ∀ F, Mat F = K.forestDistOf fun o => Pi.single (o.elim F (sampledAt x)) 1 := by
    intro F
    funext G
    have hin' : (fun o : Option X => Pi.single (o.elim F (sampledAt x)) (1 : ℝ)) =
        fun o => o.elim (Pi.single F 1) (sampledInput x) := by
      funext o
      cases o <;> rfl
    rw [hin', hMat]
    simp
  have hzC : ∀ z, some z ∈ K.leaves → x v ≠ z ∧ x v' ≠ z := fun z hz =>
    ⟨fun h => hKC z hz (by simpa [Net.taxa, h] using hxv.1),
      fun h => hKC z hz (by simpa [Net.taxa, h] using hxv.2)⟩
  have hdisjK : ∀ E₀ : Forest, lineages E₀ ⊆ {v, v'} → ∀ a ∈ K.leaves, ∀ b ∈ K.leaves, a ≠ b →
      Disjoint (lineages (a.elim E₀ (sampledAt x))) (lineages (b.elim E₀ (sampledAt x))) := by
    intro E₀ hE a ha b hb hab
    have hnone : ∀ z, some z ∈ K.leaves → Disjoint (lineages E₀) (lineages (sampledAt x z)) :=
      fun z hz => disjoint_left.2 fun l hl hl' => by
        have hl1 := hE hl
        simp only [sampledAt, lineages_image_singleton, mem_filter, mem_univ, true_and] at hl'
        rcases mem_insert.1 hl1 with rfl | h
        · exact (hzC z hz).1 hl'
        · rw [mem_singleton] at h
          subst h
          exact (hzC z hz).2 hl'
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some z => exact hnone z hb
    | some z =>
      cases b with
      | none => exact (hnone z ha).symm
      | some z' => exact disjoint_lineages_sampledAt x fun h => hab (by rw [h])
  have hcover : ∀ E₀ : Forest, lineages E₀ = {v, v'} →
      (K.leaves.toFinset.biUnion fun a => lineages (a.elim E₀ (sampledAt x))) = univ := by
    intro E₀ hE
    refine eq_univ_of_forall fun l => mem_biUnion.2 ?_
    by_cases hl : x l ∈ C.taxa
    · refine ⟨none, List.mem_toFinset.2 hK, ?_⟩
      show l ∈ lineages E₀
      rw [hE, ← hin]
      exact mem_filter.2 ⟨mem_univ _, hl⟩
    · have hxl : x l ∈ N.leaves := by simpa [Net.taxa] using hxN l
      rcases ns_context_cover hNK hxl with h | h
      · exact absurd (by simpa [Net.taxa] using h) hl
      · refine ⟨some (x l), List.mem_toFinset.2 h, ?_⟩
        show l ∈ lineages (sampledAt x (x l))
        rw [sampledAt, lineages_image_singleton]
        exact mem_filter.2 ⟨mem_univ _, rfl⟩
  -- the forest at the root of `C`: the two lineages apart or coalesced
  set T := C.forestDist x with hT
  have hT0 : T = C.forestDist x ᵥ* kingmanTransition 0 := by
    rw [kingmanTransition_zero, vecMul_one]
  have hTsupp : ∀ G, T G ≠ 0 → IsGoodForest G ∧ apartF v v' ⊆ G ∧ lineages G = {v, v'} := by
    intro G hG
    rw [hT0] at hG
    have := forestDist_vecMul_supp C hCnd x 0 hG
    rw [hin] at this
    exact this
  have hTsum : ∑ G, T G = 1 := by
    rw [hT0]
    exact forestDist_vecMul_sum C hCnd x 0
  have hTpair := dist_pair hvv.ne hTsupp hTsum
  set σ := T (apartF v v') with hσ
  -- coalesced at the root of `C`: the cluster `{v, v'}` decides the split
  have hφm : splitProb {0, 1} (Mat (mergedF v v')) =
      if ({v, v'} : Finset (Fin 4)) = {0, 1} ∨ ({v, v'} : Finset (Fin 4)) = {2, 3} then 1
        else 0 := by
    have hlinm : lineages (mergedF v v') = {v, v'} := (na_merged_good hvv.ne).2
    have hgood : ∀ a ∈ K.leaves, IsGoodForest (a.elim (mergedF v v') (sampledAt x)) := by
      intro a _
      cases a with
      | none => exact (na_merged_good hvv.ne).1
      | some z => exact isGoodForest_singletons _
    rw [hMF]
    refine splitProb_coalesced (card_pair hvv.ne) (fun G hG => ?_)
      (Net.forestDistOf_single_sum K hKnd _ hgood (hdisjK _ hlinm.le))
    obtain ⟨g1, g2, g3⟩ := Net.forestDistOf_single_support K hKnd _ hgood
      (hdisjK _ hlinm.le) hG
    exact ⟨g1, g2 none hK (mem_insert_self _ _), g3.trans (hcover _ hlinm)⟩
  -- apart at the root of `C`: relabel to the input of `rootPairSep`
  have hinj : Function.Injective (![u, u', v, v'] : Fin 4 → Fin 4) :=
    injective_four huu hvu.1.symm hvu.2.2.1.symm hvu.2.1.symm hvu.2.2.2.symm hvv.ne
  set τ : Equiv.Perm (Fin 4) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
    with hτdef
  have hτ0 : τ 0 = u := rfl
  have hτ1 : τ 1 = u' := rfl
  have hτ2 : τ 2 = v := rfl
  have hτ3 : τ 3 = v' := rfl
  have hxuu : x u ≠ x u' := hx.ne huu
  have hι := rootInput_eq (x u) (x u')
  have hEcover : (K.leaves.toFinset.biUnion fun a => lineages (rootForest (x u) (x u') a)) =
      univ := by
    have hxu : some (x u) ∈ K.leaves := by
      have h1 : x u ∈ N.leaves := by simpa [Net.taxa] using hxN u
      rcases ns_context_cover hNK h1 with h | h
      · exact absurd (by simpa [Net.taxa] using h) ((hout u).2 (Or.inl rfl))
      · exact h
    have hxu' : some (x u') ∈ K.leaves := by
      have h1 : x u' ∈ N.leaves := by simpa [Net.taxa] using hxN u'
      rcases ns_context_cover hNK h1 with h | h
      · exact absurd (by simpa [Net.taxa] using h) ((hout u').2 (Or.inr rfl))
      · exact h
    obtain ⟨m0, m1, m2, m3⟩ := mem_lineages_rootForest (x u) (x u') hxuu
    refine eq_univ_of_forall fun l => mem_biUnion.2 ?_
    fin_cases l
    · exact ⟨some (x u), List.mem_toFinset.2 hxu, m0⟩
    · exact ⟨some (x u'), List.mem_toFinset.2 hxu', m1⟩
    · exact ⟨none, List.mem_toFinset.2 hK, m2⟩
    · exact ⟨none, List.mem_toFinset.2 hK, m3⟩
  set std := K.forestDistOf (rootInput (x u) (x u')) with hstd
  have hstdsupp : ∀ G, std G ≠ 0 → IsGoodForest G ∧ lineages G = univ := by
    intro G hG
    rw [hstd, hι] at hG
    obtain ⟨g1, -, g3⟩ := Net.forestDistOf_single_support K hKnd _
      (fun a _ => rootForest_good _ _ a) (fun a _ b _ hab => rootForest_disjoint _ _ hab) hG
    exact ⟨g1, g3.trans hEcover⟩
  have hstdsum : ∑ G, std G = 1 := by
    rw [hstd, hι]
    exact Net.forestDistOf_single_sum K hKnd _ (fun a _ => rootForest_good _ _ a)
      fun a _ b _ hab => rootForest_disjoint _ _ hab
  have hstdswap : ∀ H, std (relabelFamily (Equiv.swap 2 3) H) = std H := by
    intro H
    have hfix : (fun a H => rootInput (x u) (x u') a (relabelFamily (Equiv.swap 2 3).symm H)) =
        rootInput (x u) (x u') := by
      funext a H
      rw [hι]
      simp only
      rw [ns_single_relabel, rootForest_swap]
    rw [hstd, ← Net.forestDistOf_relabel (Equiv.swap 2 3) (rootInput (x u) (x u')) K H, hfix]
  have hrel : K.forestDistOf (fun o => Pi.single (o.elim (apartF v v') (sampledAt x)) 1) =
      K.forestDistOf fun a H => rootInput (x u) (x u') a (relabelFamily τ.symm H) := by
    refine ns_net_congr K fun a ha => ?_
    funext H
    rw [hι]
    simp only
    rw [ns_single_relabel]
    congr 2
    cases a with
    | none =>
      simp only [Option.elim, rootForest, apartF, relabelFamily, image_insert, image_singleton,
        map_singleton, Equiv.toEmbedding_apply, hτ2, hτ3]
    | some z =>
      obtain ⟨hzv, hzv'⟩ := hzC z ha
      have hS : (univ.filter fun l => x l = z) =
          (if z = x u then {u} else ∅) ∪ (if z = x u' then {u'} else ∅) := by
        ext l
        simp only [mem_filter, mem_univ, true_and, mem_union]
        constructor
        · intro hl
          have : x l ∉ C.taxa := fun h => by
            rcases mem_insert.1 (show l ∈ ({v, v'} : Finset (Fin 4)) by
              rw [← hin]; exact mem_filter.2 ⟨mem_univ _, h⟩) with rfl | h'
            · exact hzv hl
            · rw [mem_singleton] at h'
              subst h'
              exact hzv' hl
          rcases (hout l).1 this with rfl | rfl
          · left
            rw [ite_eq_left hl.symm]
            exact mem_singleton_self _
          · right
            rw [ite_eq_left hl.symm]
            exact mem_singleton_self _
        · rintro (h | h)
          · split_ifs at h with h1
            · rw [mem_singleton.1 h, h1]
            · exact absurd h (notMem_empty _)
          · split_ifs at h with h1
            · rw [mem_singleton.1 h, h1]
            · exact absurd h (notMem_empty _)
      show sampledAt x z = _
      rw [sampledAt, hS, relabel_rootForest_some hxuu τ hτ0 hτ1 z]
  have hφa : splitProb {0, 1} (Mat (apartF v v')) =
      splitProb (({0, 1} : Finset (Fin 4)).map τ.symm.toEmbedding) std := by
    rw [hMF, hrel]
    exact splitProb_relabel τ {0, 1} fun H =>
      Net.forestDistOf_relabel τ (rootInput (x u) (x u')) K H
  have hB : #(({0, 1} : Finset (Fin 4)).map τ.symm.toEmbedding) = 2 := by
    rw [card_map]
    rfl
  have hmaj : (({0, 1} : Finset (Fin 4)).map τ.symm.toEmbedding = {0, 1} ∨
      ({0, 1} : Finset (Fin 4)).map τ.symm.toEmbedding = {2, 3}) ↔
      (({u, u'} : Finset (Fin 4)) = {0, 1} ∨ ({u, u'} : Finset (Fin 4)) = {2, 3}) := by
    have hm01 : ({0, 1} : Finset (Fin 4)).map τ.toEmbedding = {u, u'} := by
      simp [hτ0, hτ1]
    have hm23 : ({2, 3} : Finset (Fin 4)).map τ.toEmbedding = {v, v'} := by
      simp [hτ2, hτ3]
    have e1 : ({0, 1} : Finset (Fin 4)).map τ.symm.toEmbedding = {0, 1} ↔
        ({u, u'} : Finset (Fin 4)) = {0, 1} := by
      rw [eq_comm, map_eq_iff_eq_map_symm, hm01]
    have e2 : ({0, 1} : Finset (Fin 4)).map τ.symm.toEmbedding = {2, 3} ↔
        ({u, u'} : Finset (Fin 4)) = {2, 3} := by
      rw [eq_comm, map_eq_iff_eq_map_symm, hm23, ← hvc, compl_eq_comm,
        show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} by decide, eq_comm]
    exact or_congr e1 e2
  have hrps : rootPairSep N C (x u) (x u') = 3 / 2 * (1 - splitProb {0, 1} std) := rfl
  -- the expected score with `u` and `u'` added at the root of `C`
  have hE' : ∑ F, forestUnion T (Pi.single (apartF u u') 1) F * quartetScore F =
      σ * (1 / 3) + (1 - σ) * (if ({v, v'} : Finset (Fin 4)) = {0, 1} ∨
        ({v, v'} : Finset (Fin 4)) = {2, 3} then 1 else 0) := by
    rw [sum_forestUnion_single, hTpair, sum_two_point, na_score_sing fun D hD => ?_,
      na_score_merged hvv.ne {u, u'}]
    · rfl
    · rcases mem_union.1 hD with hD | hD <;> exact na_card_mem_sing hD
  have hps : (if ({v, v'} : Finset (Fin 4)) = {0, 1} ∨ ({v, v'} : Finset (Fin 4)) = {2, 3}
      then (1 : ℝ) else 0) =
      if ({u, u'} : Finset (Fin 4)) = {0, 1} ∨ ({u, u'} : Finset (Fin 4)) = {2, 3} then 1
        else 0 := by
    have := na_pairScore_compl {u, u'}
    rw [hvc] at this
    exact this
  -- the quartet CF
  have hCF : N.quartetCF (x 0) (x 1) (x 2) (x 3) =
      σ * splitProb {0, 1} (Mat (apartF v v')) +
        (1 - σ) * splitProb {0, 1} (Mat (mergedF v v')) := by
    rw [quartetCF_eq_splitProb, forestDist_eq_punch N C x, ← hKdef, hMat, splitProb_vecMul, ← hT]
    conv_lhs => rw [hTpair]
    rw [sum_two_point]
  rw [hCF, hφa, splitProb_of_swap hstdsupp hstdsum hstdswap hB, hφm, hE', hps, hrps]
  by_cases hmj : ({u, u'} : Finset (Fin 4)) = {0, 1} ∨ ({u, u'} : Finset (Fin 4)) = {2, 3}
  · rw [ite_eq_left (hmaj.2 hmj), ite_eq_left hmj]
    ring
  · rw [ite_eq_right (mt hmaj.1 hmj), ite_eq_right hmj]
    ring

/-! ### The position of the component of the root in `pairCycleCF` -/

/-- A cluster of two lineages and its complement are both or neither `{0, 1}` or `{2, 3}`. -/
theorem compl_major_iff : ∀ C : Finset (Fin 4),
    (Cᶜ = {0, 1} ∨ Cᶜ = {2, 3}) ↔ (C = {0, 1} ∨ C = {2, 3}) := by
  decide

/-- Adding a forest of singletons does not change the score of a forest. -/
theorem quartetScore_union_sing {F R : Forest} (hR : ∀ D ∈ R, #D = 1) :
    quartetScore (F ∪ R) = quartetScore F := by
  have h01 : ({0, 1} : Finset (Fin 4)) ∈ F ∪ R ↔ ({0, 1} : Finset (Fin 4)) ∈ F :=
    ⟨fun h => (mem_union.1 h).resolve_right fun h' => absurd (hR _ h') (by decide),
      fun h => mem_union_left _ h⟩
  have h23 : ({2, 3} : Finset (Fin 4)) ∈ F ∪ R ↔ ({2, 3} : Finset (Fin 4)) ∈ F :=
    ⟨fun h => (mem_union.1 h).resolve_right fun h' => absurd (hR _ h') (by decide),
      fun h => mem_union_left _ h⟩
  have h2 : (∃ C ∈ F ∪ R, #C = 2) ↔ ∃ C ∈ F, #C = 2 := by
    constructor
    · rintro ⟨C, hC, h⟩
      rcases mem_union.1 hC with hC | hC
      · exact ⟨C, hC, h⟩
      · exact absurd (hR C hC) (by omega)
    · rintro ⟨C, hC, h⟩
      exact ⟨C, mem_union_left _ hC, h⟩
  unfold quartetScore
  simp only [h01, h23, h2]

/-- Setting `π r = 1` in a sum over the subsets of `insert r Q'` of the shape of `pairCycleCF`,
when the value is `ps` on the subsets containing `r`. -/
theorem sum_powerset_update {Q' : Finset ℕ} {r : ℕ} (hrQ' : r ∉ Q') (π : ℕ → ℝ)
    (val : Finset ℕ → ℝ) (ps : ℝ) (hval : ∀ M ⊆ Q', val (insert r M) = ps) :
    ∑ M ∈ (insert r Q').powerset, (∏ i ∈ M, (1 - π i)) * (∏ i ∈ insert r Q' \ M, π i) * val M =
      (1 - π r) * ps + π r * ∑ M ∈ (insert r Q').powerset,
        (∏ i ∈ M, (1 - Function.update π r 1 i)) *
          (∏ i ∈ insert r Q' \ M, Function.update π r 1 i) * val M := by
  have hupd : ∀ i ∈ Q', Function.update π r 1 i = π i := fun i hi =>
    Function.update_of_ne (ne_of_mem_of_not_mem hi hrQ') _ _
  rw [Finset.sum_powerset_insert hrQ', Finset.sum_powerset_insert hrQ']
  have h1 : ∑ M ∈ Q'.powerset, (∏ i ∈ insert r M, (1 - π i)) *
      (∏ i ∈ insert r Q' \ insert r M, π i) * val (insert r M) = (1 - π r) * ps := by
    have hsum1 : ∑ M ∈ Q'.powerset, (∏ i ∈ M, (1 - π i)) * ∏ i ∈ Q' \ M, π i = 1 := by
      rw [← Finset.prod_add]
      exact Finset.prod_eq_one fun i _ => by ring
    have hterm : ∀ M ∈ Q'.powerset, (∏ i ∈ insert r M, (1 - π i)) *
        (∏ i ∈ insert r Q' \ insert r M, π i) * val (insert r M) =
          (1 - π r) * ps * ((∏ i ∈ M, (1 - π i)) * ∏ i ∈ Q' \ M, π i) := by
      intro M hM
      have hrM : r ∉ M := fun h => hrQ' (mem_powerset.1 hM h)
      rw [hval M (mem_powerset.1 hM), prod_insert hrM, insert_sdiff_insert,
        sdiff_insert_of_notMem hrQ']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum1, mul_one]
  have h2 : ∑ M ∈ Q'.powerset, (∏ i ∈ insert r M, (1 - Function.update π r 1 i)) *
      (∏ i ∈ insert r Q' \ insert r M, Function.update π r 1 i) * val (insert r M) = 0 := by
    refine Finset.sum_eq_zero fun M hM => ?_
    have hrM : r ∉ M := fun h => hrQ' (mem_powerset.1 hM h)
    rw [prod_insert hrM, Function.update_self, sub_self, zero_mul, zero_mul, zero_mul]
  rw [h1, h2, add_zero, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun M hM => ?_
  have hMQ' : M ⊆ Q' := mem_powerset.1 hM
  have hrM : r ∉ M := fun h => hrQ' (hMQ' h)
  have e1 : ∏ i ∈ M, (1 - Function.update π r 1 i) = ∏ i ∈ M, (1 - π i) :=
    Finset.prod_congr rfl fun i hi => by rw [hupd i (hMQ' hi)]
  have e2 : ∏ i ∈ Q' \ M, Function.update π r 1 i = ∏ i ∈ Q' \ M, π i :=
    Finset.prod_congr rfl fun i hi => hupd i (mem_sdiff.1 hi).1
  rw [insert_sdiff_of_notMem _ hrM, prod_insert (fun h => hrQ' (mem_sdiff.1 h).1),
    prod_insert (fun h => hrQ' (mem_sdiff.1 h).1), Function.update_self, e1, e2]
  ring

/-- **The pair at one position of `pairCycleCF`.** If two lineages share the position `r`, then
`pairCycleCF` is `1 - π r` times the score of their cherry, plus `π r` times `pairCycleCF` with
`π r = 1`. -/
theorem pairCycleCF_update (d : ℕ) (γ : ℝ) (w π : ℕ → ℝ) (pos : Fin 4 → ℕ) (r : ℕ)
    (hr : #(univ.filter fun l => pos l = r) = 2) :
    pairCycleCF d γ w π pos =
      (1 - π r) * (if (univ.filter fun l => pos l = r) = {0, 1} ∨
          (univ.filter fun l => pos l = r) = {2, 3} then 1 else 0) +
        π r * pairCycleCF d γ w (Function.update π r 1) pos := by
  have hrQ : r ∈ (univ.image pos).filter fun i => #(univ.filter fun l => pos l = i) = 2 := by
    refine mem_filter.2 ⟨?_, hr⟩
    obtain ⟨l, hl⟩ := card_pos.1 (by rw [hr]; norm_num : 0 < #(univ.filter fun l => pos l = r))
    exact mem_image.2 ⟨l, mem_univ _, (mem_filter.1 hl).2⟩
  have hQeq := (insert_erase hrQ).symm
  rw [pairCycleCF_def, pairCycleCF_def, hQeq]
  refine sum_powerset_update (notMem_erase r _) π _ _ fun M hM => ?_
  rw [ite_eq_left (insert_nonempty r M)]
  congr 1
  apply propext
  constructor
  · rintro ⟨i, hi, h⟩
    rcases mem_insert.1 hi with rfl | hi
    · exact h
    · have hir : i ≠ r := ne_of_mem_erase (hM hi)
      have hi2 : #(univ.filter fun l => pos l = i) = 2 :=
        (mem_filter.1 (mem_of_mem_erase (hM hi))).2
      have hc : (univ.filter fun l => pos l = i) = (univ.filter fun l => pos l = r)ᶜ := by
        refine eq_of_subset_of_card_le (fun l hl => mem_compl.2 fun hl' => hir ?_) ?_
        · exact (mem_filter.1 hl).2.symm.trans (mem_filter.1 hl').2
        · rw [card_compl, hr, hi2]
          rfl
      rw [hc] at h
      exact (compl_major_iff _).1 h
  · intro h
    exact ⟨r, mem_insert_self _ _, h⟩

end Snaq
