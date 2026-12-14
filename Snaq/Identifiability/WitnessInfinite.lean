module

public import Snaq.Identifiability.WitnessConcrete
import all Phylogenetics.NMSC.Level1.Basic

/-! # A branch of infinite length

The network `Snaq.ibNet t` (the network of `Snaq.detect_infinite_branch`, a 3-cycle at the root
with the cherry `{1, 2}` above a pendant edge of length `t`) and the witness `Snaq.ibNet₂ t` with
the parameters of `N'`, the formalization's own construction: the lineage of `0` takes the hybrid
edge next to the cherry `{3, 4}`, whose pendant edge takes the length `Snaq.ibLen` that keeps the
CFs of the quartets with at most one of `1` and `2`. The CFs of the quartets with both differ by
`e^{-t}` times a constant (`Snaq.pcf_infinite`), and tend to the same limit. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real Filter Topology

local notation "PNet" => Phylogenetics.Net

/-- The separation of the two taxa of a cherry with pendant edges `1`, at the top of an edge of
length `b` above it, in either order: `e^{-b}`. -/
theorem pairSep_cherry_both {X : Type*} [DecidableEq X] {a a' : X} (h : a ≠ a') (b : ℝ) :
    pairSep (.tree 1 (.leaf a) 1 (.leaf a')) b a a' = exp (-b) ∧
      pairSep (.tree 1 (.leaf a) 1 (.leaf a')) b a' a = exp (-b) := by
  have hl : ∀ (s : Fin 2 → X) (x : X),
      (Phylogenetics.Net.leaf x).forestDist s = Pi.single (sampledAt s x) 1 := fun s x => by
    funext G
    simp [Phylogenetics.Net.forestDist, Pi.single_apply]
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
  · rw [Phylogenetics.Net.forestDist, hl, hl, h1, h2,
      single_vecMul_kingmanTransition hF1 hr1, single_vecMul_kingmanTransition hF2 hr2,
      forestUnion_single_single,
      show ({{0}} ∪ {{1}} : Finset (Finset (Fin 2))) = {{0}, {1}} from by decide, hfin]
  · rw [Phylogenetics.Net.forestDist, hl, hl, h1', h2',
      single_vecMul_kingmanTransition hF1 hr1, single_vecMul_kingmanTransition hF2 hr2,
      forestUnion_single_single,
      show ({{1}} ∪ {{0}} : Finset (Finset (Fin 2))) = {{0}, {1}} from by decide, hfin]

/-- The network of `Snaq.detect_infinite_branch`. -/
def ibNet (t : ℝ) : PNet (Fin 5) :=
  .cycle (1 / 2) (.node 1 t (.tree 1 (.leaf 1) 1 (.leaf 2)) (.hyb 1))
    (.node 1 1 (.tree 1 (.leaf 3) 1 (.leaf 4)) (.hyb 1)) 1 (.leaf 0)

/-- The cycle of `Snaq.ibNet t`. -/
def ibCycle (t : ℝ) : (ibNet t).Cycle where
  γ := 1 / 2
  side₁ := .node 1 t (.tree 1 (.leaf 1) 1 (.leaf 2)) (.hyb 1)
  side₂ := .node 1 1 (.tree 1 (.leaf 3) 1 (.leaf 4)) (.hyb 1)
  ℓ := 1
  below := .leaf 0
  mem := by simp [ibNet, Phylogenetics.Net.subnets]

/-- The length of the pendant edge of the cherry `{3, 4}` in the witness:
`1 - log ((1 + e^{-2})/2)`. -/
def ibLen : ℝ := 1 - log ((1 + exp (-2)) / 2)

theorem ibLen_pos : 0 < ibLen := by
  have h : exp (-2 : ℝ) < 1 := exp_lt_one_iff.2 (by norm_num)
  have : log ((1 + exp (-2)) / 2) < 0 := log_neg (by positivity) (by linarith)
  unfold ibLen
  linarith

theorem exp_neg_ibLen : exp (-ibLen) = exp (-1) * ((1 - 1 / 2) + 1 / 2 * exp (-2)) := by
  unfold ibLen
  rw [neg_sub, sub_eq_add_neg, exp_add, exp_log (by positivity)]
  ring

/-- The witness: `Snaq.ibNet t` with `γ = 0` and the pendant edge of the cherry `{3, 4}` of length
`Snaq.ibLen`. -/
def ibNet₂ (t : ℝ) : PNet (Fin 5) :=
  .cycle 0 (.node 1 t (.tree 1 (.leaf 1) 1 (.leaf 2)) (.hyb 1))
    (.node 1 ibLen (.tree 1 (.leaf 3) 1 (.leaf 4)) (.hyb 1)) 1 (.leaf 0)

/-- The cycle of `Snaq.ibNet₂ t`. -/
def ibCycle₂ (t : ℝ) : (ibNet₂ t).Cycle where
  γ := 0
  side₁ := .node 1 t (.tree 1 (.leaf 1) 1 (.leaf 2)) (.hyb 1)
  side₂ := .node 1 ibLen (.tree 1 (.leaf 3) 1 (.leaf 4)) (.hyb 1)
  ℓ := 1
  below := .leaf 0
  mem := by simp [ibNet₂, Phylogenetics.Net.subnets]

theorem ibCycle_components (t : ℝ) : (ibCycle t).components = [{0}, {1, 2}, {3, 4}] := by
  simp only [Net.Cycle.components, show (ibCycle t).top = ibNet t from rfl, ite_true]
  simp only [ibCycle, Phylogenetics.Side.nodes, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.map_cons, List.map_nil, List.cons_append, List.append_nil]
  decide

theorem ibCycle₂_components (t : ℝ) : (ibCycle₂ t).components = [{0}, {1, 2}, {3, 4}] := by
  simp only [Net.Cycle.components, show (ibCycle₂ t).top = ibNet₂ t from rfl, ite_true]
  simp only [ibCycle₂, Phylogenetics.Side.nodes, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.map_cons, List.map_nil, List.cons_append, List.append_nil]
  decide

theorem ibCycle_edges (t : ℝ) : (ibCycle t).edges = [1, 2, 1] := by
  simp only [Net.Cycle.edges, show (ibCycle t).top = ibNet t from rfl, ite_true]
  simp [ibCycle, Phylogenetics.Side.nodes, Phylogenetics.Side.hybLen]
  norm_num

theorem ibCycle₂_edges (t : ℝ) : (ibCycle₂ t).edges = [1, 2, 1] := by
  simp only [Net.Cycle.edges, show (ibCycle₂ t).top = ibNet₂ t from rfl, ite_true]
  simp [ibCycle₂, Phylogenetics.Side.nodes, Phylogenetics.Side.hybLen]
  norm_num

theorem ibNet_A1 {t : ℝ} (ht : 0 < t) : A1 (ibNet t) := by
  refine ⟨by simp only [ibNet, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves]; decide,
    fun γ a b ℓ B h => by simp [ibNet] at h, ?_, ?_⟩
  · simp only [ibNet, Net.EdgesA1, Side.EdgesA1]
    exact ⟨one_pos, ⟨one_pos, ht, ⟨one_pos, one_pos, trivial, trivial⟩, zero_le_one⟩,
      ⟨one_pos, one_pos, ⟨one_pos, one_pos, trivial, trivial⟩, zero_le_one⟩, trivial⟩
  · intro γ S₁ S₂ ℓ B h
    simp [ibNet, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
    obtain ⟨rfl, -⟩ := h
    norm_num

theorem ibNet₂_A1Without {t : ℝ} (ht : 0 < t) : A1Without (ibNet₂ t) (ibCycle₂ t) := by
  refine ⟨by simp only [ibNet₂, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves]; decide,
    fun γ a b ℓ B h => by simp [ibNet₂] at h, ?_, Or.inl rfl, ?_⟩
  · simp only [ibNet₂, Net.EdgesA1, Side.EdgesA1]
    exact ⟨one_pos, ⟨one_pos, ht, ⟨one_pos, one_pos, trivial, trivial⟩, zero_le_one⟩,
      ⟨one_pos, ibLen_pos, ⟨one_pos, one_pos, trivial, trivial⟩, zero_le_one⟩, trivial⟩
  · intro γ S₁ S₂ ℓ B h hne
    simp [ibNet₂, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
    exact absurd (by rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]; rfl) hne

theorem ibNet_sameShape (t : ℝ) : Net.SameShape (ibNet t) (ibNet₂ t) :=
  .cycle (.node (.tree (.leaf 1) (.leaf 2)) (.hyb _ _))
    (.node (.tree (.leaf 3) (.leaf 4)) (.hyb _ _)) (.leaf 0)

/-- The facts of the first part of `Snaq.detect_infinite_branch` other than detection. -/
theorem ibCycle_spec {t : ℝ} (ht : 0 < t) :
    A1 (ibNet t) ∧ (ibCycle t).size = 3 ∧
      2 ≤ #((range 3).filter fun i => 2 ≤ #((ibCycle t).component i)) ∧
      0 < (ibCycle t).edgeLen 1 ∧ (ibCycle t).γ = 1 / 2 ∧
      (1 - (ibCycle t).γ) * (1 - exp (-(ibCycle t).edgeLen 2)) ≠
        (ibCycle t).γ * ((1 - exp (-(ibCycle t).edgeLen 0)) +
          (1 - exp (-(ibCycle t).edgeLen 1))) ∧
      (ibCycle t).γ * (1 - exp (-(ibCycle t).edgeLen 0)) ≠
        (1 - (ibCycle t).γ) * ((1 - exp (-(ibCycle t).edgeLen 1)) +
          (1 - exp (-(ibCycle t).edgeLen 2))) := by
  have he : ∀ m, (ibCycle t).edgeLen m = [1, 2, 1].getD m 0 := fun m => by
    rw [Net.Cycle.edgeLen, ibCycle_edges]
  have hγ : (ibCycle t).γ = 1 / 2 := rfl
  refine ⟨ibNet_A1 ht, by simp [Net.Cycle.size, ibCycle_components], ?_, by rw [he]; norm_num,
    hγ, ?_, ?_⟩
  · simp only [Net.Cycle.component, ibCycle_components]
    decide
  · simp only [he, hγ]
    simpa using sample_conditions.1
  · simp only [he, hγ]
    simpa using sample_conditions.2

set_option maxHeartbeats 8000000 in
/-- **The closed form of `Snaq.ibNet t` and of the witness**: with the inheritance probability `0`
and the separations of the component `2` multiplied by `(1-γ) + γ x₁`, the difference of the closed
forms is `s` times its value at `s = 1`, `s` the separation of the component `1`. -/
theorem pcf_infinite (γ : ℝ) (x : ℕ → ℝ) :
    ∀ pos : Fin 4 → ℕ, (∀ l, pos l < 3) →
      (#(univ.filter fun l => pos l = 0) ≤ 1 ∧ #(univ.filter fun l => pos l = 1) ≤ 2 ∧
        #(univ.filter fun l => pos l = 2) ≤ 2) →
      ∀ s r : ℝ, pairCycleCFx 3 γ x (fun i => if i = 1 then s else if i = 2 then r else 0) pos -
          pairCycleCFx 3 0 x (fun i => if i = 1 then s else if i = 2 then
            r * ((1 - γ) + γ * x 1) else 0) pos =
        s * (pairCycleCFx 3 γ x (fun i => if i = 1 then 1 else if i = 2 then r else 0) pos -
          pairCycleCFx 3 0 x (fun i => if i = 1 then 1 else if i = 2 then
            r * ((1 - γ) + γ * x 1) else 0) pos) := by
  refine forall_pos _ _ fun p₀ h₀ p₁ h₁ p₂ h₂ p₃ h₃ hC s r => ?_
  interval_cases p₀ <;> interval_cases p₁ <;> interval_cases p₂ <;> interval_cases p₃ <;>
    first
    | exact absurd hC (by decide)
    | (conv_lhs => arg 1; pcf_eval); (conv_lhs => arg 2; pcf_eval)
      (conv_rhs => arg 2; arg 1; pcf_eval); (conv_rhs => arg 2; arg 2; pcf_eval)
      ring

/-- The position of each taxon on the cycle of `Snaq.ibNet t`. -/
def ibPos (z : Fin 5) : ℕ := if z = 0 then 0 else if z = 1 ∨ z = 2 then 1 else 2

/-- The edges of the cycles of `Snaq.ibNet t` and `Snaq.ibNet₂ t`, as `x m = e^{-w m}`. -/
def ibX (m : ℕ) : ℝ := exp (-([1, 2, 1] : List ℝ).getD m 0)

/-- The separations of the components, `s` for the cherry `{1, 2}` and `r` for `{3, 4}`. -/
def ibSep (s r : ℝ) (i : ℕ) : ℝ := if i = 1 then s else if i = 2 then r else 0

theorem ibPos_card (i : ℕ) : #(univ.filter fun z : Fin 5 => ibPos z = i) ≤ 2 ∧
    (i = 0 → #(univ.filter fun z : Fin 5 => ibPos z = i) ≤ 1) := by
  rcases i with _ | _ | _ | i
  · exact ⟨by decide, fun _ => by decide⟩
  · exact ⟨by decide, fun h => absurd h (by omega)⟩
  · exact ⟨by decide, fun h => absurd h (by omega)⟩
  · have : (univ.filter fun z : Fin 5 => ibPos z = i + 1 + 1 + 1) = ∅ :=
      filter_false_of_mem fun z _ h => by
        have : ibPos z ≤ 2 := by
          show (if z = 0 then 0 else if z = 1 ∨ z = 2 then 1 else 2) ≤ 2
          split_ifs <;> norm_num
        omega
    rw [this]
    exact ⟨by simp, fun h => absurd h (by omega)⟩

set_option maxHeartbeats 4000000 in
/-- **The quartet CFs of `Snaq.ibNet t` and of the witness** in the closed form. -/
theorem ib_quartetCF {t : ℝ} (ht : 0 < t) (x : Fin 4 → Fin 5) (hx : Function.Injective x) :
    (ibNet t).quartetCF (x 0) (x 1) (x 2) (x 3) =
        pairCycleCFx 3 (1 / 2) ibX (ibSep (exp (-t)) (exp (-1))) (fun l => ibPos (x l)) ∧
      (ibNet₂ t).quartetCF (x 0) (x 1) (x 2) (x 3) =
        pairCycleCFx 3 0 ibX (ibSep (exp (-t)) (exp (-ibLen))) (fun l => ibPos (x l)) := by
  have hs : (ibCycle t).size = 3 := by simp [Net.Cycle.size, ibCycle_components]
  have hs₂ : (ibCycle₂ t).size = 3 := by simp [Net.Cycle.size, ibCycle₂_components]
  have hmem : ∀ l, x l ∈ (ibCycle t).component (ibPos (x l)) := fun l => by
    simp only [Net.Cycle.component, ibCycle_components]
    generalize x l = z
    fin_cases z <;> decide
  have hmem₂ : ∀ l, x l ∈ (ibCycle₂ t).component (ibPos (x l)) := fun l => by
    simp only [Net.Cycle.component, ibCycle₂_components]
    generalize x l = z
    fin_cases z <;> decide
  have hpos : ∀ l, ibPos (x l) < 3 := fun l => by
    show (if x l = 0 then 0 else if x l = 1 ∨ x l = 2 then 1 else 2) < 3
    split_ifs <;> norm_num
  have htwo : ∀ i, #(univ.filter fun l => ibPos (x l) = i) ≤ 2 := fun i =>
    (card_le_card_of_injOn x (fun l hl => by simpa using hl) (fun l _ l' _ h => hx h)).trans
      (ibPos_card i).1
  have hX : ∀ (Ω' : List ℝ) (w : ℕ → ℝ), (∀ m, w m = Ω'.getD m 0) → Ω' = [1, 2, 1] →
      (fun m => exp (-w m)) = ibX := fun Ω' w h h' => by
    funext m; rw [h, h']; rfl
  have hpend : cyclePendants (ibCycle t) =
      [some (1, .leaf 0), some (t, .tree 1 (.leaf 1) 1 (.leaf 2)),
        some (1, .tree 1 (.leaf 3) 1 (.leaf 4))] := by
    rw [cyclePendants, ite_eq_left (show (ibCycle t).top = ibNet t from rfl)]
    simp [ibCycle, Phylogenetics.Side.nodes]
  have hpend₂ : cyclePendants (ibCycle₂ t) =
      [some (1, .leaf 0), some (t, .tree 1 (.leaf 1) 1 (.leaf 2)),
        some (ibLen, .tree 1 (.leaf 3) 1 (.leaf 4))] := by
    rw [cyclePendants, ite_eq_left (show (ibCycle₂ t).top = ibNet₂ t from rfl)]
    simp [ibCycle₂, Phylogenetics.Side.nodes]
  -- the separations of the pairs
  have hπ : ∀ l l', l < l' → ibPos (x l) = ibPos (x l') →
      ibSep (exp (-t)) (exp (-1)) (ibPos (x l)) =
        cyclePairSep (ibCycle t) (ibPos (x l)) (x l) (x l') := by
    intro l l' hll hpp
    have hne : x l ≠ x l' := hx.ne hll.ne
    unfold cyclePairSep
    rw [hpend]
    generalize x l = u at hpp hne ⊢
    generalize x l' = v at hpp hne ⊢
    have key : (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by
      revert hpp hne; revert u v; decide
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [ibSep, show ibPos 1 = 1 from rfl, show ibPos 2 = 1 from rfl,
        show ibPos 3 = 2 from rfl, show ibPos 4 = 2 from rfl, List.getD_cons_succ,
        List.getD_cons_zero, ite_true, show (2 : ℕ) ≠ 1 from by decide, ite_false]
    · exact (pairSep_cherry_both (by decide) _).1.symm
    · exact (pairSep_cherry_both (by decide) _).2.symm
    · exact (pairSep_cherry_both (by decide) _).1.symm
    · exact (pairSep_cherry_both (by decide) _).2.symm
  have hπ₂ : ∀ l l', l < l' → ibPos (x l) = ibPos (x l') →
      ibSep (exp (-t)) (exp (-ibLen)) (ibPos (x l)) =
        cyclePairSep (ibCycle₂ t) (ibPos (x l)) (x l) (x l') := by
    intro l l' hll hpp
    have hne : x l ≠ x l' := hx.ne hll.ne
    unfold cyclePairSep
    rw [hpend₂]
    generalize x l = u at hpp hne ⊢
    generalize x l' = v at hpp hne ⊢
    have key : (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by
      revert hpp hne; revert u v; decide
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [ibSep, show ibPos 1 = 1 from rfl, show ibPos 2 = 1 from rfl,
        show ibPos 3 = 2 from rfl, show ibPos 4 = 2 from rfl, List.getD_cons_succ,
        List.getD_cons_zero, ite_true, show (2 : ℕ) ≠ 1 from by decide, ite_false]
    · exact (pairSep_cherry_both (by decide) _).1.symm
    · exact (pairSep_cherry_both (by decide) _).2.symm
    · exact (pairSep_cherry_both (by decide) _).1.symm
    · exact (pairSep_cherry_both (by decide) _).2.symm
  constructor
  · rw [quartetCF_eq_pairCycleCF (ibNet t) (ibNet_A1 ht).1 (ibCycle t) x hx _
      (fun l => hs ▸ hpos l) hmem htwo _ hπ, hs, pairCycleCF_eq_x,
      hX _ _ (fun m => by rw [Net.Cycle.edgeLen]) (ibCycle_edges t)]
    rfl
  · rw [quartetCF_eq_pairCycleCF (ibNet₂ t) (ibNet₂_A1Without ht).1 (ibCycle₂ t) x hx _
      (fun l => hs₂ ▸ hpos l) hmem₂ htwo _ hπ₂, hs₂, pairCycleCF_eq_x,
      hX _ _ (fun m => by rw [Net.Cycle.edgeLen]) (ibCycle₂_edges t)]
    rfl

/-- **The CFs of `Snaq.ibNet t` and of the witness on four distinct taxa have the same limit.** -/
theorem ib_tendsto {a b c e : Fin 5} (hnd : [a, b, c, e].Nodup) :
    Tendsto (fun t => (ibNet t).quartetCF a b c e - (ibNet₂ t).quartetCF a b c e) atTop
      (𝓝 0) := by
  set x : Fin 4 → Fin 5 := ![a, b, c, e] with hx
  have hxinj : Function.Injective x := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    obtain ⟨⟨hab, hac, hae⟩, ⟨hbc, hbe⟩, hce⟩ := hnd
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x, eq_comm]
  have hC : #(univ.filter fun l => ibPos (x l) = 0) ≤ 1 ∧
      #(univ.filter fun l => ibPos (x l) = 1) ≤ 2 ∧ #(univ.filter fun l => ibPos (x l) = 2) ≤ 2 :=
    ⟨(card_le_card_of_injOn x (fun l hl => by simpa using hl) (fun l _ l' _ h => hxinj h)).trans
      ((ibPos_card 0).2 rfl),
     (card_le_card_of_injOn x (fun l hl => by simpa using hl) (fun l _ l' _ h => hxinj h)).trans
      (ibPos_card 1).1,
     (card_le_card_of_injOn x (fun l hl => by simpa using hl) (fun l _ l' _ h => hxinj h)).trans
      (ibPos_card 2).1⟩
  have hpos : ∀ l, ibPos (x l) < 3 := fun l => by
    show (if x l = 0 then 0 else if x l = 1 ∨ x l = 2 then 1 else 2) < 3
    split_ifs <;> norm_num
  set K := pairCycleCFx 3 (1 / 2) ibX (ibSep 1 (exp (-1))) (fun l => ibPos (x l)) -
    pairCycleCFx 3 0 ibX (ibSep 1 (exp (-1) * ((1 - 1 / 2) + 1 / 2 * ibX 1)))
      (fun l => ibPos (x l)) with hK
  have hr : exp (-ibLen) = exp (-1) * ((1 - 1 / 2) + 1 / 2 * ibX 1) := by
    rw [exp_neg_ibLen]; rfl
  have heq : ∀ᶠ t in atTop, exp (-t) * K =
      (ibNet t).quartetCF a b c e - (ibNet₂ t).quartetCF a b c e := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    obtain ⟨h1, h2⟩ := ib_quartetCF ht x hxinj
    rw [show (ibNet t).quartetCF a b c e = (ibNet t).quartetCF (x 0) (x 1) (x 2) (x 3) from rfl,
      show (ibNet₂ t).quartetCF a b c e = (ibNet₂ t).quartetCF (x 0) (x 1) (x 2) (x 3) from rfl,
      h1, h2, hr]
    exact (pcf_infinite (1 / 2) ibX _ hpos hC (exp (-t)) (exp (-1))).symm
  have hlim : Tendsto (fun t => exp (-t) * K) atTop (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero).mul_const K
    simpa using this
  exact hlim.congr' heq

end Snaq
