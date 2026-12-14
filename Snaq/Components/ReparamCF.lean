module

public import Snaq.Components.Reparam
import all Phylogenetics.NMSC.Level1.Basic
import all Phylogenetics.NMSC.Level1.Process
import all Phylogenetics.NMSC.Level1.Context
import all Phylogenetics.NMSC.Level1.Cycle
import all Phylogenetics.NMSC.Level1.Arms

/-! # The quartet CFs of the network with new parameters

`Snaq.reparamNet Ω P` replaces the cycle `Ω` of `N` by a cycle with the parameters `P`. Its quartet
CFs:

* the separations of the pairs of the component at position `i` are multiplied by `P.lam i`
  (`Snaq.reparam_cyclePairSep`): a pendant edge lengthened by `-log λ` keeps two lineages apart
  with probability multiplied by `λ` (`Snaq.pairSep_sub_log`), and so does the edge above the top
  node for the component of the root (`Snaq.rootPairSep_stretch`);
* the CF of four taxa with three or four in one component is that of `N`: the attached
  subnetworks are unchanged (`Snaq.quartetCF_eq_sum_subnet`), and with at most one taxon below the
  top node the new network sends the forest of `N` (`Snaq.reparam_forestDist_of_le_one`);
* **`Snaq.reparam_sameCFs`**: if `Snaq.pairCycleCF` gives the same values with the old and the new
  parameters, for every placement of four lineages with at most two per component, the two
  networks have the same quartet CFs; `Snaq.reparam_sameCFs_of_pairs` asks the same CFs of the
  quartets with at most two taxa per component instead. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

universe u

local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side

variable {X : Type u} [DecidableEq X]

/-! ### The separation of a pair along an edge -/

/-- The forest at the root of a network with distinct leaf labels is good. -/
theorem forestDist_good {L : Type*} [Fintype L] [DecidableEq L] (M : PNet X)
    (hM : M.leaves.Nodup) (s : L → X) {F : Finset (Finset L)} (hF : M.forestDist s F ≠ 0) :
    IsGoodForest F := by
  rw [Phylogenetics.Net.forestDist_eq] at hF
  exact (Phylogenetics.Net.forestDistOf_single_support M hM (sampledAt s)
    (fun z _ => isGoodForest_singletons _)
    (fun z _ y _ hzy => disjoint_lineages_sampledAt s hzy) hF).1

/-- **The separation of a pair along an edge of length `t`**: `e^{-t}` times the probability that
the two lineages are apart at the root of the network. -/
theorem pairSep_eq_exp_mul (M : PNet X) (hM : M.leaves.Nodup) (t : ℝ) (a b : X) :
    pairSep M t a b = Real.exp (-t) * M.forestDist ![a, b] {{0}, {1}} := by
  set A : Finset (Finset (Fin 2)) := {{0}, {1}} with hAdef
  have hA : IsGoodForest A := by
    have h := isGoodForest_singletons (univ : Finset (Fin 2))
    have e : (univ : Finset (Fin 2)).image (fun l => ({l} : Finset (Fin 2))) = A := by decide
    rwa [e] at h
  have hroots : roots A = {{0}, {1}} := by decide
  have hAA : kingmanTransition t A A = Real.exp (-t) := by
    have h := congrFun (single_vecMul_kingmanTransition_two hA.1 (A := {0}) (B := {1})
      (by decide) hroots t) A
    rw [single_one_vecMul] at h
    have hne : ¬ A = insert {0, 1} A := by decide
    simpa [Pi.single_apply, hne] using h
  have hzero : ∀ F, F ≠ A → M.forestDist ![a, b] F * kingmanTransition t F A = 0 := by
    intro F hF
    by_contra h
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    obtain ⟨-, hFA, hlin⟩ := kingmanTransition_support_good (forestDist_good M hM _ h1) h2
    have key : ∀ G ∈ A.powerset, lineages A = lineages G → G = A := by decide
    exact hF (key F (mem_powerset.2 hFA) hlin)
  unfold pairSep
  rw [vecMul, dotProduct, Finset.sum_eq_single A (fun F _ hF => hzero F hF)
    (fun h => absurd (mem_univ _) h), hAA, mul_comm]

/-- **A pendant edge lengthened by `-log λ`** multiplies the separation by `λ`. -/
theorem pairSep_sub_log (M : PNet X) (hM : M.leaves.Nodup) (t : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (a b : X) : pairSep M (t - Real.log lam) a b = lam * pairSep M t a b := by
  rw [pairSep_eq_exp_mul M hM, pairSep_eq_exp_mul M hM, neg_sub, Real.exp_sub, Real.exp_log hlam,
    Real.exp_neg]
  field_simp

/-! ### The separation of a pair of the component of the root -/

/-- `splitProb` is linear. -/
theorem splitProb_add_smul (S : Finset (Fin 4)) (a b : ℝ) (μ ν : Finset (Finset (Fin 4)) → ℝ) :
    splitProb S (a • μ + b • ν) = a * splitProb S μ + b * splitProb S ν := by
  unfold splitProb
  simp only [add_vecMul, smul_vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun G _ => ?_
  split_ifs <;> ring

/-- **The edge above the top node lengthened by `δ`** multiplies the separation of the pairs of the
component of the root by `e^{-δ}`. -/
theorem rootPairSep_stretch {N C N₂ C₂ : PNet X} (hK : Net.punch C N ≠ .leaf none)
    (hKnd : (Net.punch C N).leaves.Nodup) (hnone : none ∈ (Net.punch C N).leaves) (δ : ℝ)
    (h₂ : Net.punch C₂ N₂ = Net.stretch δ (Net.punch C N)) {w w' : X} (hww : w ≠ w')
    (hw : some w ∈ (Net.punch C N).leaves) (hw' : some w' ∈ (Net.punch C N).leaves) :
    rootPairSep N₂ C₂ w w' = Real.exp (-δ) * rootPairSep N C w w' := by
  set K := Net.punch C N with hKdef
  set ι : X → Finset (Finset (Fin 4)) → ℝ := fun x => rootInput w w' (some x) with hι
  obtain ⟨Mat, hMat⟩ := ns_net_linear ι K (List.count_eq_one_of_mem hKnd hnone)
  set s₁ : Finset (Finset (Fin 4)) → ℝ := Pi.single {{2}, {3}} 1 with hs₁
  set E₂ : Finset (Finset (Fin 4)) := insert {2, 3} {{2}, {3}} with hE₂
  have hroot : rootInput w w' = fun o => o.elim s₁ ι := by
    funext o
    cases o <;> rfl
  have hF : IsForest ({{2}, {3}} : Finset (Finset (Fin 4))) := (rootForest_good w w' none).1
  have hstretch : stretchInput δ (rootInput w w') =
      fun o => o.elim (Real.exp (-δ) • s₁ + (1 - Real.exp (-δ)) • Pi.single E₂ 1) ι := by
    funext o
    cases o with
    | none =>
      simp only [stretchInput, Option.elim, rootInput]
      rw [single_vecMul_kingmanTransition_two hF (A := {2}) (B := {3}) (by decide) (by decide) δ,
        ← Finset.insert_eq]
    | some x => simp only [stretchInput, Option.elim, hι]
  -- the two lineages coalesced at the top node decide the split
  have hmerged : splitProb {0, 1} (Pi.single E₂ 1 ᵥ* Mat) = 1 := by
    set E : Option X → Finset (Finset (Fin 4)) :=
      fun o => o.elim E₂ fun x => rootForest w w' (some x)
      with hE
    have hin : (fun o : Option X => o.elim (Pi.single E₂ 1) ι) = fun o => Pi.single (E o) 1 := by
      funext o
      cases o with
      | none => rfl
      | some x => simp only [Option.elim, hι, hE, rootInput_eq]
    have hm := na_merged_good (i := 2) (j := 3) (by decide)
    have hsing : na_sing ({2, 3} : Finset (Fin 4)) = {{2}, {3}} := by decide
    rw [hsing] at hm
    have hgood : ∀ a ∈ K.leaves, IsGoodForest (E a) := by
      intro a _
      cases a with
      | none => exact hm.1
      | some x => exact rootForest_good w w' (some x)
    have hdisj : ∀ a ∈ K.leaves, ∀ b ∈ K.leaves, a ≠ b →
        Disjoint (lineages (E a)) (lineages (E b)) := by
      have hn : ∀ z, Disjoint (lineages E₂) (lineages (rootForest w w' (some z))) := fun z => by
        rw [hm.2]
        exact disjoint_of_subset_right (lineages_rootForest_some w w' z) (by decide)
      intro a _ b _ hab
      cases a with
      | none =>
        cases b with
        | none => exact absurd rfl hab
        | some z => exact hn z
      | some z =>
        cases b with
        | none => exact (hn z).symm
        | some z' => exact rootForest_disjoint w w' hab
    have hcover : (K.leaves.toFinset.biUnion fun a => lineages (E a)) = univ := by
      obtain ⟨m0, m1, -, -⟩ := mem_lineages_rootForest w w' hww
      refine eq_univ_of_forall fun l => mem_biUnion.2 ?_
      fin_cases l
      · exact ⟨some w, List.mem_toFinset.2 hw, m0⟩
      · exact ⟨some w', List.mem_toFinset.2 hw', m1⟩
      · exact ⟨none, List.mem_toFinset.2 hnone,
          by show (2 : Fin 4) ∈ lineages E₂; rw [hm.2]; decide⟩
      · exact ⟨none, List.mem_toFinset.2 hnone,
          by show (3 : Fin 4) ∈ lineages E₂; rw [hm.2]; decide⟩
    rw [← hMat, hin, splitProb_coalesced (C := {2, 3}) (by decide) (fun G hG => ?_)
      (Phylogenetics.Net.forestDistOf_single_sum K hKnd E hgood hdisj)]
    · exact ite_eq_left (Or.inr rfl)
    · obtain ⟨g1, g2, g3⟩ := Phylogenetics.Net.forestDistOf_single_support K hKnd E hgood hdisj hG
      exact ⟨g1, g2 none hnone (mem_insert_self _ _), g3.trans hcover⟩
  have e₂ : rootPairSep N₂ C₂ w w' =
      3 / 2 * (1 - splitProb {0, 1} ((Net.punch C₂ N₂).forestDistOf (rootInput w w'))) := rfl
  have e₁ : rootPairSep N C w w' =
      3 / 2 * (1 - splitProb {0, 1} (K.forestDistOf (rootInput w w'))) :=
    rfl
  rw [e₂, e₁, h₂, Net.forestDistOf_stretch δ _ K hK, hstretch, hMat, hroot, hMat, add_vecMul,
    smul_vecMul, smul_vecMul, splitProb_add_smul, hmerged]
  ring

/-! ### The components and their subnetworks -/

section Cycle

variable {N : PNet X} (Ω : N.Cycle)

/-- The position without an attached subnetwork is that of the component of the root. -/
theorem cyclePendants_eq_none {i : ℕ} (hi : i < Ω.size)
    (h : (cyclePendants Ω).getD i none = none) :
    Ω.top ≠ N ∧ i = Ω.side₁.nodes.length + 1 := by
  set p := Ω.side₁.nodes.length with hpdef
  set q := Ω.side₂.nodes.length with hqdef
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [cyclePendants_zero] at h
    exact absurd h (by simp)
  by_cases h1 : i ≤ p
  · obtain ⟨j, hj, rfl⟩ : ∃ j < p, i = p - j := ⟨p - i, by omega, by omega⟩
    rw [cyclePendants_side₁_node Ω rfl hj] at h
    exact absurd h (by simp)
  by_cases h2 : Ω.top ≠ N ∧ i = p + 1
  · exact h2
  exfalso
  have hsz : Ω.size = p + q + 1 ∨ (Ω.top ≠ N ∧ Ω.size = p + q + 2) := by
    by_cases ht : Ω.top = N
    · exact Or.inl (Net.Cycle.size_of_top_eq Ω ht)
    · exact Or.inr ⟨ht, Net.Cycle.size_of_top_ne Ω ht⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j < q, i = Ω.size - (q - j) := by
    rcases hsz with hsz | ⟨hne, hsz⟩
    · exact ⟨i + q - Ω.size, by omega, by omega⟩
    · have : i ≠ p + 1 := fun h => h2 ⟨hne, h⟩
      exact ⟨i + q - Ω.size, by omega, by omega⟩
  rw [cyclePendants_side₂_node Ω rfl rfl hj] at h
  exact absurd h (by simp)

omit [DecidableEq X] in
/-- The pendant subnetworks of a side are subnetworks of it. -/
theorem Side.pendant_mem_subnets {Y : Type u} :
    ∀ {S : PSide Y} {n : ℝ × ℝ × PNet Y}, n ∈ S.nodes → n.2.2 ∈ S.subnets
  | .hyb _, n, h => by simp [Phylogenetics.Side.nodes] at h
  | .node ℓ b M S, n, h => by
      simp only [Phylogenetics.Side.nodes, List.mem_cons] at h
      simp only [Phylogenetics.Side.subnets, List.mem_append]
      rcases h with rfl | h
      · exact Or.inl (Net.mem_subnets_self _)
      · exact Or.inr (Side.pendant_mem_subnets h)

omit [DecidableEq X] in
/-- The subnetworks attached to a cycle are subnetworks of the network. -/
theorem cyclePendants_subnet {i : ℕ} {b : ℝ} {M : PNet X}
    (h : (cyclePendants Ω).getD i none = some (b, M)) : M ∈ N.subnets := by
  have hmem : some (b, M) ∈ cyclePendants Ω := by
    rcases lt_or_ge i (cyclePendants Ω).length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi] at h
      exact h ▸ List.getElem_mem hi
    · rw [List.getD_eq_default _ _ hi] at h
      exact absurd h (by simp)
  refine Net.subnets_trans Ω.mem ?_
  unfold cyclePendants at hmem
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse,
    Option.some.injEq, Prod.mk.injEq] at hmem
  simp only [Phylogenetics.Net.subnets, List.mem_cons, List.mem_append]
  rcases hmem with ((⟨-, rfl⟩ | ⟨n, hn, -, rfl⟩) | hr) | ⟨n, hn, -, rfl⟩
  · exact Or.inr (Or.inr (Net.mem_subnets_self _))
  · exact Or.inr (Or.inl (Or.inl (Side.pendant_mem_subnets hn)))
  · split_ifs at hr <;> simp at hr
  · exact Or.inr (Or.inl (Or.inr (Side.pendant_mem_subnets hn)))

/-- **Every taxon of `N` lies in a component of each cycle.** -/
theorem exists_component {y : X} (hy : y ∈ N.taxa) : ∃ i < Ω.size, y ∈ Ω.component i := by
  set p := Ω.side₁.nodes.length with hpdef
  set q := Ω.side₂.nodes.length with hqdef
  have hpend : ∀ {i b M}, (cyclePendants Ω).getD i none = some (b, M) → y ∈ M.taxa →
      ∃ i < Ω.size, y ∈ Ω.component i := by
    intro i b M h hyM
    have hi : i < Ω.size := by
      rw [← cyclePendants_length]
      by_contra hc
      rw [List.getD_eq_default _ _ (by omega)] at h
      exact absurd h (by simp)
    refine ⟨i, hi, ?_⟩
    rw [component_eq_cyclePendants Ω hi, h]
    exact hyM
  by_cases ht : y ∈ Ω.top.taxa
  · have hy' : y ∈ ((ncT Ω).map Phylogenetics.Net.leaves).flatten :=
      (ncT_perm Ω).symm.subset (by simpa [Phylogenetics.Net.taxa] using ht)
    obtain ⟨l, hl, hyl⟩ := List.mem_flatten.1 hy'
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hl
    have hyM : y ∈ M.taxa := by simpa [Phylogenetics.Net.taxa] using hyl
    simp only [ncT, List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hM
    rcases hM with (rfl | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩
    · exact hpend (cyclePendants_zero Ω) hyM
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      exact hpend (cyclePendants_side₁_node Ω rfl hj) hyM
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      exact hpend (cyclePendants_side₂_node Ω rfl rfl hj) hyM
  · have hne : Ω.top ≠ N := fun h => ht (by rw [h]; exact hy)
    refine ⟨p + 1, by rw [Net.Cycle.size_of_top_ne Ω hne]; omega, ?_⟩
    rw [Net.Cycle.component_root Ω hne]
    exact mem_sdiff.2 ⟨hy, ht⟩

/-! ### The separations of the new cycle -/

variable (P : CycleParams)

/-- **The separations of the new cycle** are those of `Ω`, multiplied by `P.lam`. -/
theorem reparam_cyclePairSep (hN : N.leaves.Nodup) {i : ℕ} (hi : i < Ω.size)
    (hlam : 0 < P.lam i) {a b : X} (hab : a ≠ b) (ha : a ∈ Ω.component i)
    (hb : b ∈ Ω.component i) :
    cyclePairSep (reparamCycle Ω P) i a b = P.lam i * cyclePairSep Ω i a b := by
  unfold cyclePairSep
  rw [reparam_cyclePendants Ω P hN]
  rcases hc : (cyclePendants Ω).getD i none with _ | ⟨b₀, M⟩
  · -- the component of the root
    obtain ⟨hne, rfl⟩ := cyclePendants_eq_none Ω hi hc
    simp only [Option.map_none]
    set K := Net.punch Ω.top N with hKdef
    have hK : none ∈ K.leaves := Net.none_mem_leaves_punch Ω.top N Ω.mem
    have hNK : N = K.bind fun o => o.elim Ω.top .leaf := (Net.bind_punch Ω.top N).symm
    obtain ⟨hKnd, -, -⟩ := ns_context_nodup hN hK hNK
    have hroot : ∀ z ∈ Ω.component (Ω.side₁.nodes.length + 1), some z ∈ K.leaves := by
      intro z hz
      rw [Net.Cycle.component_root Ω hne] at hz
      obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
      rcases ns_context_cover hNK (show z ∈ N.leaves by simpa [Phylogenetics.Net.taxa] using hz1)
        with h | h
      · exact absurd (by simpa [Phylogenetics.Net.taxa] using h) hz2
      · exact h
    rw [show (reparamCycle Ω P).top = reparamTop Ω P from rfl,
      rootPairSep_stretch (C₂ := reparamTop Ω P) (N₂ := reparamNet Ω P)
        (fun h => hne (Net.punch_eq_hole_iff.1 h).symm) hKnd hK _
        (punch_reparamNet Ω P hN) hab (hroot a ha) (hroot b hb), neg_neg, Real.exp_log hlam]
  · -- an attached subnetwork
    simp only [Option.map_some]
    have hMnd : M.leaves.Nodup := (cyclePendants_sublist Ω hc).nodup hN
    exact pairSep_sub_log M hMnd b₀ hlam a b

/-! ### Three taxa in one component -/

/-- **At most one taxon below the top node**: the new network sends the forest of `N`. -/
theorem reparam_forestDist_of_le_one (x : Fin 4 → X)
    (h1 : #(univ.filter fun l => x l ∈ Ω.top.taxa) ≤ 1) :
    (reparamNet Ω P).forestDist x = N.forestDist x := by
  have h1' : #(univ.filter fun l => x l ∈ (reparamTop Ω P).taxa) ≤ 1 := by
    rwa [reparamTop_taxa]
  have hT : (reparamTop Ω P).forestDist x = Ω.top.forestDist x := by
    rw [Phylogenetics.Net.forestDist_of_card_le_one _ x h1',
      Phylogenetics.Net.forestDist_of_card_le_one _ x h1]
    unfold Phylogenetics.Net.sampledForest
    rw [reparamTop_taxa]
  have hsingle : ∀ δ : ℝ, Ω.top.forestDist x ᵥ* kingmanTransition δ = Ω.top.forestDist x := by
    intro δ
    rw [Phylogenetics.Net.forestDist_of_card_le_one _ x h1]
    refine single_vecMul_kingmanTransition (isGoodForest_singletons _).1
      ((card_le_card (roots_subset _)).trans ?_) δ
    exact card_image_le.trans h1
  have hin : (fun o : Option X => (o.elim (reparamTop Ω P) .leaf).forestDistOf (sampledInput x)) =
      fun o => o.elim (Ω.top.forestDist x) (sampledInput x) := by
    funext o
    cases o with
    | none => rw [← hT]; exact (Phylogenetics.Net.forestDist_eq x _).symm
    | some z => rfl
  rw [reparamNet, Phylogenetics.Net.forestDist_eq, Phylogenetics.Net.forestDistOf_bind, hin]
  conv_rhs => rw [forestDist_eq_punch N Ω.top x]
  by_cases ht : Ω.top = N
  · rw [reparamContext, Net.punch_eq_hole_iff.2 ht.symm]
    rfl
  · rw [reparamContext, Net.forestDistOf_stretch _ _ _
      (fun h => ht (Net.punch_eq_hole_iff.1 h).symm)]
    refine congrArg (fun ι => Phylogenetics.Net.forestDistOf ι (Net.punch Ω.top N)) ?_
    funext o
    cases o with
    | none => exact hsingle _
    | some z => simp only [stretchInput, Option.elim]

end Cycle

/-! ### The quartet CFs -/

/-- A function of the positions that takes, at the position of each pair, the value of `f` at
the pair. -/
theorem exists_pairFun (pos : Fin 4 → ℕ) (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2)
    (f : ℕ → Fin 4 → Fin 4 → ℝ) :
    ∃ π : ℕ → ℝ, ∀ l l', l < l' → pos l = pos l' → π (pos l) = f (pos l) l l' := by
  classical
  refine ⟨fun i => if h : ∃ l l', l < l' ∧ pos l = i ∧ pos l' = i then
    f i h.choose h.choose_spec.choose else 0, fun l l' hll hpp => ?_⟩
  have hex : ∃ m m', m < m' ∧ pos m = pos l ∧ pos m' = pos l := ⟨l, l', hll, rfl, hpp.symm⟩
  dsimp only
  rw [dite_eq_left hex]
  have hT : (univ.filter fun k => pos k = pos l) = {l, l'} := by
    symm
    refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hpp]
    · rw [card_pair hll.ne]
      exact htwo _
  have key : ∀ m m', m < m' → pos m = pos l → pos m' = pos l → m = l ∧ m' = l' := by
    intro m m' h1 h2 h3
    have hm : m ∈ ({l, l'} : Finset (Fin 4)) := hT ▸ mem_filter.2 ⟨mem_univ _, h2⟩
    have hm' : m' ∈ ({l, l'} : Finset (Fin 4)) := hT ▸ mem_filter.2 ⟨mem_univ _, h3⟩
    simp only [mem_insert, mem_singleton] at hm hm'
    rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
    · exact absurd h1 (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd (h1.trans hll) (lt_irrefl _)
    · exact absurd h1 (lt_irrefl _)
  obtain ⟨e1, e2⟩ := key _ _ hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2.1
    hex.choose_spec.choose_spec.2.2
  rw [e2]
  congr 1

section Master

variable {N : PNet X} (Ω : N.Cycle) (P : CycleParams)

/-- **The network with the new parameters has the quartet CFs of `N`** if it has them on every four
distinct taxa with at most two in each component of `Ω`: the CFs of four taxa with three or more
in one component are those of `N` in any case. -/
theorem reparam_sameCFs_of_pairs (hN : N.leaves.Nodup)
    (hq : ∀ x : Fin 4 → X, Function.Injective x → ∀ pos : Fin 4 → ℕ, (∀ l, pos l < Ω.size) →
      (∀ l, x l ∈ Ω.component (pos l)) → (∀ i, #(univ.filter fun l => pos l = i) ≤ 2) →
      N.quartetCF (x 0) (x 1) (x 2) (x 3) = (reparamNet Ω P).quartetCF (x 0) (x 1) (x 2) (x 3)) :
    SameCFs N (reparamNet Ω P) := by
  have hN₂ : (reparamNet Ω P).leaves.Nodup := by rw [reparamNet_leaves]; exact hN
  refine ⟨reparamNet_taxa Ω P, fun a ha b hb c hc e he hnd => ?_⟩
  set x : Fin 4 → X := ![a, b, c, e] with hx
  have hxinj : Function.Injective x := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    obtain ⟨⟨hab, hac, hae⟩, ⟨hbc, hbe⟩, hce⟩ := hnd
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x, eq_comm]
  have hxN : ∀ l, x l ∈ N.taxa := by
    intro l
    fin_cases l
    exacts [ha, hb, hc, he]
  have hxN₂ : ∀ l, x l ∈ (reparamNet Ω P).taxa := fun l => by rw [reparamNet_taxa]; exact hxN l
  show N.quartetCF (x 0) (x 1) (x 2) (x 3) = (reparamNet Ω P).quartetCF (x 0) (x 1) (x 2) (x 3)
  choose pos hpos hmem using fun l => exists_component Ω (hxN l)
  have hcomp : ∀ l i, x l ∈ Ω.component i → pos l = i := fun l i hl => by
    by_contra hne
    exact disjoint_left.1 (Net.Cycle.component_disjoint Ω hN hne) (hmem l) hl
  by_cases h3 : ∃ i, 3 ≤ #(univ.filter fun l => pos l = i)
  · obtain ⟨i, hi⟩ := h3
    obtain ⟨l₀, hl₀⟩ : (univ.filter fun l => pos l = i).Nonempty :=
      card_pos.1 (by omega)
    have hil : i < Ω.size := (mem_filter.1 hl₀).2 ▸ hpos l₀
    by_cases hroot : (cyclePendants Ω).getD i none = none
    · -- three taxa in the component of the root
      obtain ⟨hne, rfl⟩ := cyclePendants_eq_none Ω hil hroot
      have h1 : #(univ.filter fun l => x l ∈ Ω.top.taxa) ≤ 1 := by
        have hdisj : Disjoint (univ.filter fun l => x l ∈ Ω.top.taxa)
            (univ.filter fun l => pos l = Ω.side₁.nodes.length + 1) := by
          refine disjoint_filter.2 fun l _ hl hpl => ?_
          have := hmem l
          rw [hpl, Net.Cycle.component_root Ω hne] at this
          exact (mem_sdiff.1 this).2 hl
        have := card_union_of_disjoint hdisj
        have h4 := card_le_univ ((univ.filter fun l => x l ∈ Ω.top.taxa) ∪
          (univ.filter fun l => pos l = Ω.side₁.nodes.length + 1))
        rw [Fintype.card_fin] at h4
        omega
      unfold Phylogenetics.Net.quartetCF Phylogenetics.Net.geneTreeDist
      rw [vec_four_eq, reparam_forestDist_of_le_one Ω P x h1]
    · -- three taxa in an attached subnetwork
      obtain ⟨⟨b₀, M⟩, hbM⟩ := Option.ne_none_iff_exists'.1 hroot
      have hM : M ∈ N.subnets := cyclePendants_subnet Ω hbM
      have hbM₂ : (cyclePendants (reparamCycle Ω P)).getD i none =
          some (b₀ - Real.log (P.lam i), M) := by
        rw [reparam_cyclePendants Ω P hN, hbM]
        rfl
      have hM₂ : M ∈ (reparamNet Ω P).subnets := cyclePendants_subnet _ hbM₂
      have hcM : Ω.component i = M.taxa := by
        rw [component_eq_cyclePendants Ω hil, hbM]
        rfl
      have h3' : 3 ≤ #(univ.filter fun l => x l ∈ M.taxa) := by
        refine hi.trans (card_le_card fun l hl => ?_)
        have hl' := (mem_filter.1 hl).2
        have := hmem l
        rw [hl', hcM] at this
        exact mem_filter.2 ⟨mem_univ _, this⟩
      rw [quartetCF_eq_sum_subnet N hN M hM x hxN h3',
        quartetCF_eq_sum_subnet (reparamNet Ω P) hN₂ M hM₂ x hxN₂ h3']
  · -- at most two taxa per component
    push Not at h3
    exact hq x hxinj pos hpos hmem fun i => by
      have := h3 i
      omega

/-- **The network with the new parameters has the quartet CFs of `N`** if the closed form
`Snaq.pairCycleCF` gives the same values with the parameters of `Ω` and of the new cycle, for
every placement of four lineages on the components, at most two per component (and no more than
the component has taxa), and every value of the separations (multiplied by `P.lam` for the new
cycle). The CFs of four taxa with three or more in one component are those of `N` in any case. -/
theorem reparam_sameCFs (hN : N.leaves.Nodup) (hlam : ∀ i, 0 < P.lam i)
    (hcf : ∀ (pos : Fin 4 → ℕ) (π : ℕ → ℝ), (∀ l, pos l < Ω.size) →
      (∀ i, #(univ.filter fun l => pos l = i) ≤ 2) →
      (∀ i, #(univ.filter fun l => pos l = i) ≤ #(Ω.component i)) →
      pairCycleCF Ω.size Ω.γ Ω.edgeLen π pos =
        pairCycleCF Ω.size P.γ (reparamCycle Ω P).edgeLen (fun i => P.lam i * π i) pos) :
    SameCFs N (reparamNet Ω P) := by
  have hN₂ : (reparamNet Ω P).leaves.Nodup := by rw [reparamNet_leaves]; exact hN
  refine reparam_sameCFs_of_pairs Ω P hN fun x hxinj pos hpos hmem htwo => ?_
  have hle : ∀ i, #(univ.filter fun l => pos l = i) ≤ #(Ω.component i) := fun i => by
    refine card_le_card_of_injOn x (fun l hl => ?_) (fun l _ l' _ h => hxinj h)
    have hl' := (mem_filter.1 (Finset.mem_coe.1 hl)).2
    exact hl' ▸ hmem l
  obtain ⟨π, hπ⟩ := exists_pairFun pos htwo fun i l l' => cyclePairSep Ω i (x l) (x l')
  have hπ₂ : ∀ l l', l < l' → pos l = pos l' →
      P.lam (pos l) * π (pos l) = cyclePairSep (reparamCycle Ω P) (pos l) (x l) (x l') := by
    intro l l' hll hpp
    rw [hπ l l' hll hpp, reparam_cyclePairSep Ω P hN (hpos l) (hlam _) (hxinj.ne hll.ne)
      (hmem l) (hpp ▸ hmem l')]
  rw [quartetCF_eq_pairCycleCF N hN Ω x hxinj pos hpos hmem htwo π hπ,
    quartetCF_eq_pairCycleCF (reparamNet Ω P) hN₂ (reparamCycle Ω P) x hxinj pos
      (fun l => by rw [reparamCycle_size Ω P hN]; exact hpos l)
      (fun l => by rw [reparamCycle_component Ω P hN]; exact hmem l) htwo
      (fun i => P.lam i * π i) hπ₂,
    reparamCycle_size Ω P hN, reparamCycle_γ]
  exact hcf pos π hpos htwo hle

end Master

end Snaq
