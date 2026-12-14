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

/-- **E10**: the network of `Snaq.threeCycle_detectable_printed_false`, `Snaq.sampleNet₁`. -/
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
    sampleNet₂ = sampleNet₁.bind fun z => if z = 1 then .tree 1 (.leaf 1) 1 (.leaf 4) else .leaf z := by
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

end Snaq
