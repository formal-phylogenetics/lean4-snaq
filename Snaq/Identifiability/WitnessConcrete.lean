module

public import Snaq.Identifiability.Parameters
public import Snaq.Identifiability.WitnessDetection
public import Snaq.Identifiability.WitnessAlgebra
public import Snaq.Identifiability.Positivity

/-! # Concrete networks of the detection results

The networks of `Snaq.threeCycle_detectable_printed_false`, `Snaq.taxonSampling_detects`,
`Snaq.detect_zero_branch` and `Snaq.detect_infinite_branch`, with their cycles, components and edge
lengths, and the witnesses that do not need the detection theorems. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real

local notation "PNet" => Phylogenetics.Net

/-! ### A1 and the parameters of the model -/

section Stochastic

variable {X : Type*}

/-- **A1 gives parameters of the model.** -/
theorem stochastic_of_A1 [DecidableEq X] {N : PNet X} (h : A1 N) : Stochastic N :=
  ⟨h.1, h.2.1, Net.edgesNonneg_of_edgesA1 h.2.2.1, fun γ S₁ S₂ ℓ B hc =>
    ⟨(h.2.2.2 γ S₁ S₂ ℓ B hc).1.le, (h.2.2.2 γ S₁ S₂ ℓ B hc).2.le⟩⟩

end Stochastic

/-! ### A 3-cycle on four taxa and the taxon `4` added -/

/-- A 3-cycle at the root: the hybrid node above `0`, the taxon `1` hanging from the node of the
hybrid edge of `γ = 1/2`, the cherry `{2, 3}` from the other node; every edge has length `1`. -/
def sampleNet₁ : PNet (Fin 5) :=
  .cycle (1 / 2) (.node 1 1 (.leaf 1) (.hyb 1)) (.node 1 1 (.tree 1 (.leaf 2) 1 (.leaf 3)) (.hyb 1))
    1 (.leaf 0)

/-- `Snaq.sampleNet₁` with the taxon `1` replaced by the cherry `{1, 4}`. -/
def sampleNet₂ : PNet (Fin 5) :=
  .cycle (1 / 2) (.node 1 1 (.tree 1 (.leaf 1) 1 (.leaf 4)) (.hyb 1))
    (.node 1 1 (.tree 1 (.leaf 2) 1 (.leaf 3)) (.hyb 1)) 1 (.leaf 0)

/-- The cycle of `Snaq.sampleNet₁`. -/
def sampleCycle₁ : sampleNet₁.Cycle where
  γ := 1 / 2
  side₁ := .node 1 1 (.leaf 1) (.hyb 1)
  side₂ := .node 1 1 (.tree 1 (.leaf 2) 1 (.leaf 3)) (.hyb 1)
  ℓ := 1
  below := .leaf 0
  mem := by simp [sampleNet₁, Phylogenetics.Net.subnets]

/-- The cycle of `Snaq.sampleNet₂`. -/
def sampleCycle₂ : sampleNet₂.Cycle where
  γ := 1 / 2
  side₁ := .node 1 1 (.tree 1 (.leaf 1) 1 (.leaf 4)) (.hyb 1)
  side₂ := .node 1 1 (.tree 1 (.leaf 2) 1 (.leaf 3)) (.hyb 1)
  ℓ := 1
  below := .leaf 0
  mem := by simp [sampleNet₂, Phylogenetics.Net.subnets]

theorem sampleCycle₁_components : sampleCycle₁.components = [{0}, {1}, {2, 3}] := by
  simp only [Net.Cycle.components, show sampleCycle₁.top = sampleNet₁ from rfl, ite_true]
  decide

theorem sampleCycle₂_components : sampleCycle₂.components = [{0}, {1, 4}, {2, 3}] := by
  simp only [Net.Cycle.components, show sampleCycle₂.top = sampleNet₂ from rfl, ite_true]
  decide

theorem sampleCycle₁_edges : sampleCycle₁.edges = [1, 2, 1] := by
  simp only [Net.Cycle.edges, show sampleCycle₁.top = sampleNet₁ from rfl, ite_true]
  simp [sampleCycle₁, Phylogenetics.Side.nodes, Phylogenetics.Side.hybLen]
  norm_num

theorem sampleCycle₂_edges : sampleCycle₂.edges = [1, 2, 1] := by
  simp only [Net.Cycle.edges, show sampleCycle₂.top = sampleNet₂ from rfl, ite_true]
  simp [sampleCycle₂, Phylogenetics.Side.nodes, Phylogenetics.Side.hybLen]
  norm_num

theorem sampleNet₁_A1 : A1 sampleNet₁ := by
  refine ⟨by decide, fun γ a b ℓ B h => by simp [sampleNet₁] at h, ?_, ?_⟩
  · simp only [sampleNet₁, Net.EdgesA1, Side.EdgesA1]; norm_num
  · intro γ S₁ S₂ ℓ B h
    simp [sampleNet₁, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
    obtain ⟨rfl, -⟩ := h
    norm_num

theorem sampleNet₂_A1 : A1 sampleNet₂ := by
  refine ⟨by decide, fun γ a b ℓ B h => by simp [sampleNet₂] at h, ?_, ?_⟩
  · simp only [sampleNet₂, Net.EdgesA1, Side.EdgesA1]; norm_num
  · intro γ S₁ S₂ ℓ B h
    simp [sampleNet₂, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
    obtain ⟨rfl, -⟩ := h
    norm_num

/-- The inequalities of the sufficient conditions for `k = 3` at `γ = 1/2` and edges
`1, 2, 1`. -/
theorem sample_conditions :
    (1 - 1 / 2 : ℝ) * (1 - exp (-1)) ≠ 1 / 2 * ((1 - exp (-1)) + (1 - exp (-2))) ∧
      (1 / 2 : ℝ) * (1 - exp (-1)) ≠ (1 - 1 / 2) * ((1 - exp (-2)) + (1 - exp (-1))) := by
  have h : exp (-2 : ℝ) < 1 := exp_lt_one_iff.2 (by norm_num)
  constructor <;> intro e <;> linarith

/-- **E13**: the network of `Snaq.threeCycle_detectable_printed_false`, `Snaq.sampleNet₁`. -/
theorem sampleNet₁_printed :
    ∃ (N : PNet (Fin 5)) (Ω : N.Cycle), A1 N ∧ Ω.size = 3 ∧ 0 < Ω.edgeLen 1 ∧ 0 < Ω.γ ∧
      Ω.γ < 1 ∧
      (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) ≠
        Ω.γ * ((1 - exp (-Ω.edgeLen 0)) + (1 - exp (-Ω.edgeLen 1))) ∧
      Ω.γ * (1 - exp (-Ω.edgeLen 0)) ≠
        (1 - Ω.γ) * ((1 - exp (-Ω.edgeLen 1)) + (1 - exp (-Ω.edgeLen 2))) ∧
      Undetectable N Ω := by
  have hs : sampleCycle₁.size = 3 := by simp [Net.Cycle.size, sampleCycle₁_components]
  have he : ∀ m, sampleCycle₁.edgeLen m = [1, 2, 1].getD m 0 := fun m => by
    rw [Net.Cycle.edgeLen, sampleCycle₁_edges]
  have hγ : sampleCycle₁.γ = 1 / 2 := rfl
  refine ⟨sampleNet₁, sampleCycle₁, sampleNet₁_A1, hs, by rw [he]; norm_num, by rw [hγ]; norm_num,
    by rw [hγ]; norm_num, ?_, ?_, threeCycle_hybridSingle_undetectable sampleCycle₁ sampleNet₁_A1
      hs (by simp [Net.Cycle.component, sampleCycle₁_components])
      (Or.inl (by simp [Net.Cycle.component, sampleCycle₁_components]))⟩
  · simp only [he, hγ]
    simpa using sample_conditions.1
  · simp only [he, hγ]
    simpa using sample_conditions.2

/-- `Snaq.sampleNet₂` is `Snaq.sampleNet₁` with the cherry `{1, 4}` substituted for `1`. -/
theorem sampleNet₂_eq_bind :
    sampleNet₂ =
      sampleNet₁.bind fun z => if z = 1 then .tree 1 (.leaf 1) 1 (.leaf 4) else .leaf z := by
  simp [sampleNet₁, sampleNet₂, Phylogenetics.Net.bind, Phylogenetics.Side.bind]

/-- **Adding the taxon `4` keeps the CFs of the other taxa.** -/
theorem sampleNet₂_quartetCF {a b c e : Fin 5} (ha : a ≠ 4) (hb : b ≠ 4) (hc : c ≠ 4)
    (he : e ≠ 4) (hnd : [a, b, c, e].Nodup) :
    sampleNet₂.quartetCF a b c e = sampleNet₁.quartetCF a b c e := by
  set x : Fin 4 → Fin 5 := ![a, b, c, e] with hx
  have hx4 : ∀ l, x l ≠ 4 := fun l => by fin_cases l <;> assumption
  have hxinj : Function.Injective x := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    obtain ⟨⟨hab, hac, hae⟩, ⟨hbc, hbe⟩, hce⟩ := hnd
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x, eq_comm]
  have hf : sampleNet₂.forestDist x = sampleNet₁.forestDist x := by
    rw [sampleNet₂_eq_bind, Phylogenetics.Net.forestDist_eq, Phylogenetics.Net.forestDistOf_bind,
      Phylogenetics.Net.forestDist_eq]
    congr 1
    funext z
    by_cases hz : z = 1
    · subst hz
      simp only [ite_true]
      have hT : (univ.filter fun l => x l ∈ (Phylogenetics.Net.tree 1 (.leaf (1 : Fin 5)) 1
          (.leaf 4)).taxa) = univ.filter fun l => x l = 1 := by
        ext l
        simp [Phylogenetics.Net.taxa, Phylogenetics.Net.leaves, hx4 l]
      have hcard : #(univ.filter fun l => x l ∈ (Phylogenetics.Net.tree 1 (.leaf (1 : Fin 5)) 1
          (.leaf 4)).taxa) ≤ 1 := by
        rw [hT]
        exact card_le_one.2 fun i hi j hj =>
          hxinj ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
      rw [← Phylogenetics.Net.forestDist_eq, Phylogenetics.Net.forestDist_of_card_le_one _ _ hcard]
      unfold sampledInput Phylogenetics.Net.sampledForest sampledAt
      rw [hT]
    · simp only [hz, ite_false]
      rfl
  unfold Phylogenetics.Net.quartetCF Phylogenetics.Net.geneTreeDist
  rw [show ![a, b, c, e] = x from rfl, hf]

/-- The facts of `Snaq.taxonSampling_detects` other than the detection of `Snaq.sampleCycle₂`. -/
theorem sample_spec :
    A1 sampleNet₁ ∧ A1 sampleNet₂ ∧ sampleCycle₁.size = 3 ∧ sampleCycle₂.size = 3 ∧
      (4 : Fin 5) ∉ sampleNet₁.taxa ∧ sampleNet₂.taxa = insert 4 sampleNet₁.taxa ∧
      (∀ i, sampleCycle₂.component i =
        if i = 1 then insert 4 (sampleCycle₁.component i) else sampleCycle₁.component i) ∧
      sampleCycle₂.γ = sampleCycle₁.γ ∧ (∀ m, sampleCycle₂.edgeLen m = sampleCycle₁.edgeLen m) ∧
      (∀ a ∈ sampleNet₁.taxa, ∀ b ∈ sampleNet₁.taxa, ∀ c ∈ sampleNet₁.taxa,
        ∀ e ∈ sampleNet₁.taxa, [a, b, c, e].Nodup →
          sampleNet₂.quartetCF a b c e = sampleNet₁.quartetCF a b c e) ∧
      Undetectable sampleNet₁ sampleCycle₁ ∧
      0 < sampleCycle₂.edgeLen 1 ∧ sampleCycle₂.γ = 1 / 2 ∧
      2 ≤ #((range 3).filter fun i => 2 ≤ #(sampleCycle₂.component i)) ∧
      (1 - sampleCycle₂.γ) * (1 - exp (-sampleCycle₂.edgeLen 2)) ≠
        sampleCycle₂.γ * ((1 - exp (-sampleCycle₂.edgeLen 0)) +
          (1 - exp (-sampleCycle₂.edgeLen 1))) ∧
      sampleCycle₂.γ * (1 - exp (-sampleCycle₂.edgeLen 0)) ≠
        (1 - sampleCycle₂.γ) * ((1 - exp (-sampleCycle₂.edgeLen 1)) +
          (1 - exp (-sampleCycle₂.edgeLen 2))) := by
  have hs₁ : sampleCycle₁.size = 3 := by simp [Net.Cycle.size, sampleCycle₁_components]
  have hs₂ : sampleCycle₂.size = 3 := by simp [Net.Cycle.size, sampleCycle₂_components]
  have he₂ : ∀ m, sampleCycle₂.edgeLen m = [1, 2, 1].getD m 0 := fun m => by
    rw [Net.Cycle.edgeLen, sampleCycle₂_edges]
  have he₁ : ∀ m, sampleCycle₁.edgeLen m = [1, 2, 1].getD m 0 := fun m => by
    rw [Net.Cycle.edgeLen, sampleCycle₁_edges]
  have hγ : sampleCycle₂.γ = 1 / 2 := rfl
  have h4 : (4 : Fin 5) ∉ sampleNet₁.taxa := by decide
  refine ⟨sampleNet₁_A1, sampleNet₂_A1, hs₁, hs₂, h4, by decide, fun i => ?_, rfl,
    fun m => by rw [he₁, he₂], fun a ha b hb c hc e he hnd => ?_,
    threeCycle_hybridSingle_undetectable sampleCycle₁ sampleNet₁_A1 hs₁
      (by simp [Net.Cycle.component, sampleCycle₁_components])
      (Or.inl (by simp [Net.Cycle.component, sampleCycle₁_components])),
    by rw [he₂]; norm_num, hγ, ?_, ?_, ?_⟩
  · simp only [Net.Cycle.component, sampleCycle₁_components, sampleCycle₂_components]
    rcases i with _ | _ | _ | i
    · decide
    · decide
    · decide
    · simp
  · have hn : ∀ z ∈ sampleNet₁.taxa, z ≠ 4 := fun z hz h => h4 (h ▸ hz)
    exact sampleNet₂_quartetCF (hn a ha) (hn b hb) (hn c hc) (hn e he) hnd
  · simp only [Net.Cycle.component, sampleCycle₂_components]
    decide
  · simp only [he₂, hγ]
    simpa using sample_conditions.1
  · simp only [he₂, hγ]
    simpa using sample_conditions.2

/-! ### A tree edge of length `0` -/

set_option maxHeartbeats 4000000 in
/-- **A 4-cycle with the tree edge between the positions `1` and `2` of length `0`**: with the
inheritance probability `0` and `x₂' = γ + (1-γ) x₂`, the closed form of four taxa in distinct
components is unchanged. -/
theorem pcf_zero (γ : ℝ) (x x' : ℕ → ℝ) (h1 : x 1 = 1) (h2 : x' 2 = γ + (1 - γ) * x 2) :
    ∀ pos : Fin 4 → ℕ, (∀ l, pos l < 4) →
      (#(univ.filter fun l => pos l = 0) ≤ 1 ∧ #(univ.filter fun l => pos l = 1) ≤ 1 ∧
        #(univ.filter fun l => pos l = 2) ≤ 1 ∧ #(univ.filter fun l => pos l = 3) ≤ 1) →
      ∀ ρ : ℕ → ℝ, pairCycleCFx 4 γ x ρ pos = pairCycleCFx 4 0 x' ρ pos := by
  refine forall_pos _ _ fun p₀ h₀ p₁ h₁ p₂ h₂ p₃ h₃ hC ρ => ?_
  interval_cases p₀ <;> interval_cases p₁ <;> interval_cases p₂ <;> interval_cases p₃ <;>
    first
    | exact absurd hC (by decide)
    | (conv_lhs => pcf_eval); (conv_rhs => pcf_eval); rw [h1, h2]; ring

/-- A 4-cycle at the root on four taxa, the hybrid node above `0`, with `γ = 1/2` and the tree edge
of the cycle between the nodes of `1` and `2` (two edges at the root) of length `0`. -/
def zeroNet : PNet (Fin 4) :=
  .cycle (1 / 2) (.node 0 1 (.leaf 1) (.hyb 1)) (.node 0 1 (.leaf 2) (.node 1 1 (.leaf 3) (.hyb 1)))
    1 (.leaf 0)

/-- The cycle of `Snaq.zeroNet`. -/
def zeroCycle : zeroNet.Cycle where
  γ := 1 / 2
  side₁ := .node 0 1 (.leaf 1) (.hyb 1)
  side₂ := .node 0 1 (.leaf 2) (.node 1 1 (.leaf 3) (.hyb 1))
  ℓ := 1
  below := .leaf 0
  mem := by simp [zeroNet, Phylogenetics.Net.subnets]

/-- The length `-log ((1 + e^{-1})/2)` of the tree edge of the witness of `Snaq.zeroNet`. -/
def zeroLen : ℝ := -log ((1 + exp (-1)) / 2)

theorem zeroLen_pos : 0 < zeroLen := by
  have h : exp (-1 : ℝ) < 1 := exp_lt_one_iff.2 (by norm_num)
  exact neg_pos.2 (log_neg (by positivity) (by linarith))

/-- The witness: the network of `Snaq.zeroNet` with `γ = 0`, the tree edges of the root of length
`1` and the tree edge between the nodes of `2` and `3` of length `Snaq.zeroLen`. -/
def zeroNet₂ : PNet (Fin 4) :=
  .cycle 0 (.node 1 1 (.leaf 1) (.hyb 1)) (.node 1 1 (.leaf 2) (.node zeroLen 1 (.leaf 3) (.hyb 1)))
    1 (.leaf 0)

/-- The cycle of `Snaq.zeroNet₂`. -/
def zeroCycle₂ : zeroNet₂.Cycle where
  γ := 0
  side₁ := .node 1 1 (.leaf 1) (.hyb 1)
  side₂ := .node 1 1 (.leaf 2) (.node zeroLen 1 (.leaf 3) (.hyb 1))
  ℓ := 1
  below := .leaf 0
  mem := by simp [zeroNet₂, Phylogenetics.Net.subnets]

theorem zeroCycle_components : zeroCycle.components = [{0}, {1}, {2}, {3}] := by
  simp only [Net.Cycle.components, show zeroCycle.top = zeroNet from rfl, ite_true]
  decide

theorem zeroCycle₂_components : zeroCycle₂.components = [{0}, {1}, {2}, {3}] := by
  simp only [Net.Cycle.components, show zeroCycle₂.top = zeroNet₂ from rfl, ite_true]
  decide

theorem zeroCycle_edges : zeroCycle.edges = [1, 0, 1, 1] := by
  simp only [Net.Cycle.edges, show zeroCycle.top = zeroNet from rfl, ite_true]
  simp [zeroCycle, Phylogenetics.Side.nodes, Phylogenetics.Side.hybLen]

theorem zeroCycle₂_edges : zeroCycle₂.edges = [1, 2, zeroLen, 1] := by
  simp only [Net.Cycle.edges, show zeroCycle₂.top = zeroNet₂ from rfl, ite_true]
  simp [zeroCycle₂, Phylogenetics.Side.nodes, Phylogenetics.Side.hybLen]
  norm_num

/-- The CF of four distinct taxa of a 4-cycle on four taxa, the taxon `i` at position `i`. -/
theorem quartetCF_four {N : PNet (Fin 4)} (hN : N.leaves.Nodup) (Ω : N.Cycle)
    (hc : Ω.components = [{0}, {1}, {2}, {3}]) (x : Fin 4 → Fin 4) (hx : Function.Injective x) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) =
      pairCycleCFx 4 Ω.γ (fun m => exp (-Ω.edgeLen m)) (fun _ => 0) fun l => (x l : ℕ) := by
  have hs : Ω.size = 4 := by simp [Net.Cycle.size, hc]
  have hmem : ∀ l, x l ∈ Ω.component (x l : ℕ) := fun l => by
    simp only [Net.Cycle.component, hc]
    generalize x l = z
    fin_cases z <;> simp
  have hinj : ∀ i, #(univ.filter fun l => (x l : ℕ) = i) ≤ 1 := fun i =>
    card_le_one.2 fun a ha b hb => hx (Fin.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm))
  rw [quartetCF_eq_pairCycleCF N hN Ω x hx (fun l => (x l : ℕ)) (fun l => by rw [hs]; exact (x l).2)
    hmem (fun i => (hinj i).trans (by norm_num)) (fun _ => 0)
    (fun l l' hll hpp => absurd (hx (Fin.ext hpp)) hll.ne), hs, pairCycleCF_eq_x]

/-- **The witness of `Snaq.detect_zero_branch`.** -/
theorem zeroNet_spec :
    ∃ (N : PNet (Fin 4)) (Ω : N.Cycle), Stochastic N ∧ Ω.size = 4 ∧ 0 < Ω.γ ∧ Ω.γ < 1 ∧
      Ω.edgeLen 1 = 0 ∧ 0 < Ω.edgeLen 2 ∧ Undetectable N Ω := by
  have he : ∀ m, zeroCycle.edgeLen m = [1, 0, 1, 1].getD m 0 := fun m => by
    rw [Net.Cycle.edgeLen, zeroCycle_edges]
  have he₂ : ∀ m, zeroCycle₂.edgeLen m = [1, 2, zeroLen, 1].getD m 0 := fun m => by
    rw [Net.Cycle.edgeLen, zeroCycle₂_edges]
  have hN : zeroNet.leaves.Nodup := by decide
  have hN₂ : zeroNet₂.leaves.Nodup := by decide
  have hS : Stochastic zeroNet := by
    refine ⟨hN, fun γ a b ℓ B h => by simp [zeroNet] at h, ?_, ?_⟩
    · simp only [zeroNet, Net.EdgesNonneg, Side.EdgesNonneg]; norm_num
    · intro γ S₁ S₂ ℓ B h
      simp [zeroNet, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
      obtain ⟨rfl, -⟩ := h
      norm_num
  refine ⟨zeroNet, zeroCycle, hS, by simp [Net.Cycle.size, zeroCycle_components],
    by norm_num [zeroCycle], by norm_num [zeroCycle], by rw [he]; rfl, by rw [he]; norm_num,
    zeroNet₂, zeroCycle₂, ?_, by rw [zeroCycle_components, zeroCycle₂_components], ?_, ?_⟩
  · exact .cycle (.node (.leaf 1) (.hyb _ _)) (.node (.leaf 2) (.node (.leaf 3) (.hyb _ _)))
      (.leaf 0)
  · refine ⟨hN₂, fun γ a b ℓ B h => by simp [zeroNet₂] at h, ?_, Or.inl rfl, ?_⟩
    · simp only [zeroNet₂, Net.EdgesA1, Side.EdgesA1]
      exact ⟨one_pos, ⟨one_pos, one_pos, trivial, zero_le_one⟩,
        ⟨one_pos, one_pos, trivial, zeroLen_pos, one_pos, trivial, zero_le_one⟩, trivial⟩
    · intro γ S₁ S₂ ℓ B h hne
      simp [zeroNet₂, Phylogenetics.Net.subnets, Phylogenetics.Side.subnets] at h
      exact absurd (by rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]; rfl) hne
  · refine ⟨by decide, fun a _ b _ c _ e _ hnd => ?_⟩
    set x : Fin 4 → Fin 4 := ![a, b, c, e] with hx
    have hxinj : Function.Injective x := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnd
      obtain ⟨⟨hab, hac, hae⟩, ⟨hbc, hbe⟩, hce⟩ := hnd
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [x, eq_comm]
    show zeroNet.quartetCF (x 0) (x 1) (x 2) (x 3) = zeroNet₂.quartetCF (x 0) (x 1) (x 2) (x 3)
    rw [quartetCF_four hN zeroCycle zeroCycle_components x hxinj,
      quartetCF_four hN₂ zeroCycle₂ zeroCycle₂_components x hxinj]
    have hinj : ∀ i, #(univ.filter fun l => (x l : ℕ) = i) ≤ 1 := fun i =>
      card_le_one.2 fun a ha b hb => hxinj (Fin.ext ((mem_filter.1 ha).2.trans
        (mem_filter.1 hb).2.symm))
    refine pcf_zero (1 / 2) _ _ (by rw [he]; simp) ?_ _ (fun l => (x l).2)
      ⟨hinj 0, hinj 1, hinj 2, hinj 3⟩ _
    rw [he₂, he]
    simp only [List.getD_cons_succ, List.getD_cons_zero, zeroLen, neg_neg]
    rw [exp_log (by positivity)]
    ring

end Snaq
