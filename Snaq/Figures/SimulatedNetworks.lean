module

public import Snaq.Identifiability.Defs

/-! # Fig. S5: the networks of the simulations (`snaq:simnets`)

S1 Text, Fig. S5: "True networks used for the simulations, including a bad diamond I (top right,
`n = 6`, with `γ = 0.2`) and a bad diamond II (bottom left, `n = 10`, with `γ = 0.3`). Branch
lengths are in coalescent units", with the subcaptions "(a) `n = 6` taxa, `h = 1` hybridization
(`k = 4`)", "(b) `n = 6` taxa, `h = 2` hybridizations (`k = 4, 4`)", "(c) `n = 10` taxa, `h = 2`
hybridizations (`k = 4, 7`)", "(d) `n = 15` taxa, `h = 3` hybridizations (`k = 4, 5, 6`)". The main
text: "On 6 taxa all reticulations were hard to reconstruct with `k = 4`, including a bad diamond I
in the case `h = 2`. On 10 and 15 taxa, both networks also had a diamond, of the bad type II for
`n = 10`."

The four networks are terms of `Phylogenetics.Net` on the taxa `1, …, n` (natural numbers), rooted
as drawn, with the edge lengths and the inheritance probabilities printed in the figures. Each
cycle's inheritance probability `γ` is that of the side `side₁`, the side of the hybrid edge next to
which the figure prints `γ`; the figures print one value for each pair of hybrid edges and do not
mark which edge is the minor one. A diamond is a cycle of size `4`; its components (`C₀` below the
hybrid node, `C₁` and `C₃` next to the hybrid edges, `C₂` opposite the hybrid node) make it a bad
diamond I when `C₂` has two taxa or more and the others one, a bad diamond II when `C₀` has two taxa
or more and the others one (main text, Fig. 5, where `C₀, C₁, C₂, C₃` are `n₃, n₀, n₁, n₂`). The
number `h` of hybridizations is the number of cycles: each statement lists the cycles of the
network, distinct, and shows that every cycle of the term is one of them.

* `Snaq.simNet6a`, `Snaq.simNet6b`, `Snaq.simNet10`, `Snaq.simNet15`: Fig. S5 (a)-(d).
* `Snaq.simNet6a_spec`, `Snaq.simNet6b_spec`, `Snaq.simNet10_spec`, `Snaq.simNet15_spec`: the
  subcaptions, and the diamonds of the caption and of the main text.

The main text lists the simulated networks as `(n, h) = (6, 1), (6, 2), (10, 1), (15, 3)`: the
network of Fig. S5 (c) on 10 taxa has two hybridizations, as its subcaption says. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

local notation "PNet" => Phylogenetics.Net

/-! ### Fig. S5 (a) -/

/-- **Fig. S5 (a)** (`snaq:simnets`), rooted as drawn: the root has the pendant edge of `6` and an
edge to the top node of a 4-cycle, whose sides pass by the node above `5` (`γ = 0.3`, hybrid edge of
length `0`) and by the node above the cherry `{1, 2}`; the hybrid node is above the cherry
`{3, 4}`. -/
def simNet6a : PNet ℕ :=
  .tree 1.0
    (.cycle 0.3 (.node 3.1 1.5 (.leaf 5) (.hyb 0.0))
      (.node 2.0 2.4 (.tree 0.2 (.leaf 2) 0.2 (.leaf 1)) (.hyb 1.1)) 1.1
      (.tree 0.4 (.leaf 4) 0.4 (.leaf 3)))
    5.6 (.leaf 6)

/-- The 4-cycle of Fig. S5 (a). -/
def simNet6aCycle : simNet6a.Cycle where
  γ := 0.3
  side₁ := .node 3.1 1.5 (.leaf 5) (.hyb 0.0)
  side₂ := .node 2.0 2.4 (.tree 0.2 (.leaf 2) 0.2 (.leaf 1)) (.hyb 1.1)
  ℓ := 1.1
  below := .tree 0.4 (.leaf 4) 0.4 (.leaf 3)
  mem := by simp [simNet6a, Net.subnets]

/-! ### Fig. S5 (b) -/

/-- The part of Fig. S5 (b) below the node where the taxa `1`, `2`, `3` meet: a 4-cycle whose sides
pass by the node above `1` (`γ = 0.2`) and by the node above `3`, with the hybrid node above `2`. -/
def simNet6bLow : PNet ℕ :=
  .cycle 0.2 (.node 1.3 1.4 (.leaf 1) (.hyb 0.7)) (.node 0.9 1.8 (.leaf 3) (.hyb 1.1)) 0.7 (.leaf 2)

/-- **Fig. S5 (b)** (`snaq:simnets`), rooted as drawn: the root has the pendant edge of `6` and an
edge to the top node of a 4-cycle, whose sides pass by the node above `5` (`γ = 0.3`) and by the
node above `Snaq.simNet6bLow`; the hybrid node is above `4`. -/
def simNet6b : PNet ℕ :=
  .tree 7.4 (.leaf 6) 1.5
    (.cycle 0.3 (.node 2.0 3.9 (.leaf 5) (.hyb 0.5)) (.node 2.0 1.2 simNet6bLow (.hyb 0.5)) 3.4
      (.leaf 4))

/-- The 4-cycle of Fig. S5 (b) above `4`. -/
def simNet6bCycle₁ : simNet6b.Cycle where
  γ := 0.3
  side₁ := .node 2.0 3.9 (.leaf 5) (.hyb 0.5)
  side₂ := .node 2.0 1.2 simNet6bLow (.hyb 0.5)
  ℓ := 3.4
  below := .leaf 4
  mem := by simp [simNet6b, Net.subnets]

/-- The 4-cycle of Fig. S5 (b) above `2`, the bad diamond I of the caption. -/
def simNet6bCycle₂ : simNet6b.Cycle where
  γ := 0.2
  side₁ := .node 1.3 1.4 (.leaf 1) (.hyb 0.7)
  side₂ := .node 0.9 1.8 (.leaf 3) (.hyb 1.1)
  ℓ := 0.7
  below := .leaf 2
  mem := by simp [simNet6b, simNet6bLow, Net.subnets, Side.subnets]

/-! ### Fig. S5 (c) -/

/-- The part of Fig. S5 (c) below the hybrid node of the 4-cycle: a 7-cycle whose top node has the
hybrid edge of length `5` to the hybrid node above `9`, and whose other side passes by the nodes
above `3`, `4`, the cherry `{5, 6}`, `7` and `8`, the last one with the hybrid edge of length `0`
(`γ = 0.2`). -/
def simNet10Low : PNet ℕ :=
  .cycle 0.2
    (.node 1.0 4.4 (.leaf 3) (.node 0.9 3.5 (.leaf 4)
      (.node 1.2 2.1 (.tree 0.2 (.leaf 6) 0.2 (.leaf 5))
        (.node 0.9 1.4 (.leaf 7) (.node 1.0 0.4 (.leaf 8) (.hyb 0.0))))))
    (.hyb 5.0) 0.4 (.leaf 9)

/-- **Fig. S5 (c)** (`snaq:simnets`), rooted as drawn: the root has the pendant edge of `10` and an
edge to the top node of a 4-cycle, which has the hybrid edge of length `2.9` (`γ = 0.3`) to its
hybrid node and, on its other side, the nodes above `1` and `2`; below the hybrid node is
`Snaq.simNet10Low`. -/
def simNet10 : PNet ℕ :=
  .tree 1.2
    (.cycle 0.3 (.hyb 2.9) (.node 1.2 7.2 (.leaf 1) (.node 1.2 6.0 (.leaf 2) (.hyb 0.5))) 0.1
      simNet10Low)
    9.6 (.leaf 10)

/-- The 4-cycle of Fig. S5 (c), the bad diamond II of the caption. -/
def simNet10Cycle₁ : simNet10.Cycle where
  γ := 0.3
  side₁ := .hyb 2.9
  side₂ := .node 1.2 7.2 (.leaf 1) (.node 1.2 6.0 (.leaf 2) (.hyb 0.5))
  ℓ := 0.1
  below := simNet10Low
  mem := by simp [simNet10, Net.subnets]

/-- The 7-cycle of Fig. S5 (c). -/
def simNet10Cycle₂ : simNet10.Cycle where
  γ := 0.2
  side₁ := .node 1.0 4.4 (.leaf 3) (.node 0.9 3.5 (.leaf 4)
      (.node 1.2 2.1 (.tree 0.2 (.leaf 6) 0.2 (.leaf 5))
        (.node 0.9 1.4 (.leaf 7) (.node 1.0 0.4 (.leaf 8) (.hyb 0.0)))))
  side₂ := .hyb 5.0
  ℓ := 0.4
  below := .leaf 9
  mem := by simp [simNet10, simNet10Low, Net.subnets, Side.subnets]

/-! ### Fig. S5 (d) -/

/-- The 6-cycle of Fig. S5 (d), above `10`: its top node has two sides, by the nodes above the
cherry `{12, 13}` and above `11` (`γ = 0.2`), and by the nodes above `7` and above the cherry
`{8, 9}`. -/
def simNet15Six : PNet ℕ :=
  .cycle 0.2
    (.node 0.8 2.4 (.tree 0.4 (.leaf 13) 0.4 (.leaf 12)) (.node 1.2 1.6 (.leaf 11) (.hyb 1.0)))
    (.node 0.8 2.8 (.leaf 7) (.node 1.2 1.2 (.tree 0.4 (.leaf 9) 0.4 (.leaf 8)) (.hyb 1.0))) 0.6
    (.leaf 10)

/-- The 5-cycle of Fig. S5 (d), above the cherry `{2, 3}`: its top node has the hybrid edge of
length `3.8` and a side by the nodes above `6`, `5` and `4` (`γ = 0.2`). -/
def simNet15Five : PNet ℕ :=
  .cycle 0.2
    (.node 0.8 4.8 (.leaf 6) (.node 1.2 3.6 (.leaf 5) (.node 0.8 2.8 (.leaf 4) (.hyb 1.0))))
    (.hyb 3.8) 1.4 (.tree 0.4 (.leaf 2) 0.4 (.leaf 3))

/-- The 4-cycle of Fig. S5 (d): its top node has the hybrid edge of length `2.6` and a side by the
nodes above `14` and above `Snaq.simNet15Six` (`γ = 0.3`); below its hybrid node is
`Snaq.simNet15Five`. -/
def simNet15Four : PNet ℕ :=
  .cycle 0.3 (.node 1.2 8.0 (.leaf 14) (.node 1.0 3.4 simNet15Six (.hyb 0.4))) (.hyb 2.6) 1.0
    simNet15Five

/-- **Fig. S5 (d)** (`snaq:simnets`), rooted as drawn: the root has the pendant edge of `15` and an
edge to the node where `1` and the top node of `Snaq.simNet15Four` meet. -/
def simNet15 : PNet ℕ :=
  .tree 11.0 (.leaf 15) 1.0 (.tree 0.8 simNet15Four 10.0 (.leaf 1))

/-- The 4-cycle of Fig. S5 (d). -/
def simNet15Cycle₄ : simNet15.Cycle where
  γ := 0.3
  side₁ := .node 1.2 8.0 (.leaf 14) (.node 1.0 3.4 simNet15Six (.hyb 0.4))
  side₂ := .hyb 2.6
  ℓ := 1.0
  below := simNet15Five
  mem := by simp [simNet15, simNet15Four, Net.subnets]

/-- The 5-cycle of Fig. S5 (d). -/
def simNet15Cycle₅ : simNet15.Cycle where
  γ := 0.2
  side₁ := .node 0.8 4.8 (.leaf 6) (.node 1.2 3.6 (.leaf 5) (.node 0.8 2.8 (.leaf 4) (.hyb 1.0)))
  side₂ := .hyb 3.8
  ℓ := 1.4
  below := .tree 0.4 (.leaf 2) 0.4 (.leaf 3)
  mem := by simp [simNet15, simNet15Four, simNet15Five, Net.subnets]

/-- The 6-cycle of Fig. S5 (d). -/
def simNet15Cycle₆ : simNet15.Cycle where
  γ := 0.2
  side₁ := .node 0.8 2.4 (.tree 0.4 (.leaf 13) 0.4 (.leaf 12)) (.node 1.2 1.6 (.leaf 11) (.hyb 1.0))
  side₂ := .node 0.8 2.8 (.leaf 7) (.node 1.2 1.2 (.tree 0.4 (.leaf 9) 0.4 (.leaf 8)) (.hyb 1.0))
  ℓ := 0.6
  below := .leaf 10
  mem := by simp [simNet15, simNet15Four, simNet15Six, Net.subnets, Side.subnets]

/-! ### The subcaptions and the diamonds -/

/-- **Fig. S5 (a)** (`snaq:simnets`): `n = 6`, A1, `h = 1` (the 4-cycle is the only cycle), `k = 4`;
its components are `{3, 4}` below the hybrid node, `{5}` and `{1, 2}` next to the hybrid edges and
`{6}` opposite: a diamond with two taxa next to a hybrid edge, which is not a bad diamond. -/
theorem simNet6a_spec :
    simNet6a.taxa = Icc 1 6 ∧ A1 simNet6a ∧ OneHybridization simNet6a simNet6aCycle ∧
      simNet6aCycle.size = 4 ∧ simNet6aCycle.components = [{3, 4}, {5}, {6}, {1, 2}] := by
  have hc : simNet6aCycle.components = [{3, 4}, {5}, {6}, {1, 2}] := by
    have htop : simNet6aCycle.top ≠ simNet6a := by
      simp [Net.Cycle.top, simNet6aCycle, simNet6a]
    simp only [Net.Cycle.components, htop, ite_false]
    decide
  refine ⟨by decide, ⟨by decide, ?_, ?_, ?_⟩, ?_, by simp [Net.Cycle.size, hc], hc⟩
  · intro γ a b ℓ B h
    simp [simNet6a] at h
  · simp only [simNet6a, Net.EdgesA1, Side.EdgesA1]
    norm_num
  · intro γ S₁ S₂ ℓ B h
    simp only [simNet6a, Net.subnets, Side.subnets, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, Net.cycle.injEq, reduceCtorEq, List.not_mem_nil, or_false,
      false_or] at h
    obtain ⟨rfl, -⟩ := h
    norm_num
  · intro γ S₁ S₂ ℓ B h
    simp only [simNet6a, Net.subnets, Side.subnets, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, Net.cycle.injEq, reduceCtorEq, List.not_mem_nil, or_false,
      false_or] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl

/-- **Fig. S5 (b)** (`snaq:simnets`): `n = 6`, A1, `h = 2` (two distinct cycles, and every cycle is
one of them), `k = 4, 4`. The cycle above `2`, with `γ = 0.2`, is a bad diamond I (the caption, "a
bad diamond I (top right, `n = 6`, with `γ = 0.2`)"; the main text, "a bad diamond I in the case
`h = 2`"): `{2}` below the hybrid node, `{1}` and `{3}` next to the hybrid edges, `{4, 5, 6}`
opposite. The cycle above `4` has `{1, 2, 3}` next to a hybrid edge. -/
theorem simNet6b_spec :
    simNet6b.taxa = Icc 1 6 ∧ A1 simNet6b ∧ simNet6bCycle₁.top ≠ simNet6bCycle₂.top ∧
      (∀ γ S₁ S₂ ℓ B, Net.cycle γ S₁ S₂ ℓ B ∈ simNet6b.subnets →
        Net.cycle γ S₁ S₂ ℓ B = simNet6bCycle₁.top ∨ Net.cycle γ S₁ S₂ ℓ B = simNet6bCycle₂.top) ∧
      simNet6bCycle₁.size = 4 ∧ simNet6bCycle₂.size = 4 ∧
      simNet6bCycle₁.components = [{4}, {5}, {6}, {1, 2, 3}] ∧
      simNet6bCycle₂.components = [{2}, {1}, {4, 5, 6}, {3}] ∧ simNet6bCycle₂.γ = 0.2 ∧
      #(simNet6bCycle₂.component 0) = 1 ∧ #(simNet6bCycle₂.component 1) = 1 ∧
      #(simNet6bCycle₂.component 3) = 1 ∧ 2 ≤ #(simNet6bCycle₂.component 2) := by
  have hc₁ : simNet6bCycle₁.components = [{4}, {5}, {6}, {1, 2, 3}] := by
    have htop : simNet6bCycle₁.top ≠ simNet6b := by
      simp [Net.Cycle.top, simNet6bCycle₁, simNet6b]
    simp only [Net.Cycle.components, htop, ite_false]
    decide
  have hc₂ : simNet6bCycle₂.components = [{2}, {1}, {4, 5, 6}, {3}] := by
    have htop : simNet6bCycle₂.top ≠ simNet6b := by
      simp [Net.Cycle.top, simNet6bCycle₂, simNet6b]
    simp only [Net.Cycle.components, htop, ite_false]
    decide
  have hcy : ∀ γ S₁ S₂ ℓ B, Net.cycle γ S₁ S₂ ℓ B ∈ simNet6b.subnets →
      Net.cycle γ S₁ S₂ ℓ B = simNet6bCycle₁.top ∨ Net.cycle γ S₁ S₂ ℓ B = simNet6bCycle₂.top := by
    intro γ S₁ S₂ ℓ B h
    simp only [simNet6b, simNet6bLow, Net.subnets, Side.subnets, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, Net.cycle.injEq, reduceCtorEq, List.not_mem_nil, or_false,
      false_or] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨by decide, ⟨by decide, ?_, ?_, ?_⟩,
    by simp [Net.Cycle.top, simNet6bCycle₁, simNet6bCycle₂],
    hcy, by simp [Net.Cycle.size, hc₁], by simp [Net.Cycle.size, hc₂], hc₁, hc₂, rfl, ?_⟩
  · intro γ a b ℓ B h
    simp [simNet6b] at h
  · simp only [simNet6b, simNet6bLow, Net.EdgesA1, Side.EdgesA1]
    norm_num
  · intro γ S₁ S₂ ℓ B h
    rcases hcy γ S₁ S₂ ℓ B h with h' | h' <;>
    · simp only [Net.Cycle.top, simNet6bCycle₁, simNet6bCycle₂, Net.cycle.injEq] at h'
      rw [h'.1]
      norm_num
  · simp only [Net.Cycle.component, hc₂]
    decide

/-- **Fig. S5 (c)** (`snaq:simnets`): `n = 10`, A1, `h = 2`, `k = 4, 7`. The 4-cycle, with
`γ = 0.3`, is a bad diamond II (the caption, "a bad diamond II (bottom left, `n = 10`, with
`γ = 0.3`)"; the main text, "of the bad type II for `n = 10`"): `{3, …, 9}` below the hybrid node,
`{10}` and `{2}` next to the hybrid edges, `{1}` opposite. -/
theorem simNet10_spec :
    simNet10.taxa = Icc 1 10 ∧ A1 simNet10 ∧ simNet10Cycle₁.top ≠ simNet10Cycle₂.top ∧
      (∀ γ S₁ S₂ ℓ B, Net.cycle γ S₁ S₂ ℓ B ∈ simNet10.subnets →
        Net.cycle γ S₁ S₂ ℓ B = simNet10Cycle₁.top ∨ Net.cycle γ S₁ S₂ ℓ B = simNet10Cycle₂.top) ∧
      simNet10Cycle₁.size = 4 ∧ simNet10Cycle₂.size = 7 ∧
      simNet10Cycle₁.components = [{3, 4, 5, 6, 7, 8, 9}, {10}, {1}, {2}] ∧
      simNet10Cycle₂.components = [{9}, {8}, {7}, {5, 6}, {4}, {3}, {1, 2, 10}] ∧
      simNet10Cycle₁.γ = 0.3 ∧
      2 ≤ #(simNet10Cycle₁.component 0) ∧ #(simNet10Cycle₁.component 1) = 1 ∧
      #(simNet10Cycle₁.component 2) = 1 ∧ #(simNet10Cycle₁.component 3) = 1 := by
  have hc₁ : simNet10Cycle₁.components = [{3, 4, 5, 6, 7, 8, 9}, {10}, {1}, {2}] := by
    have htop : simNet10Cycle₁.top ≠ simNet10 := by
      simp [Net.Cycle.top, simNet10Cycle₁, simNet10]
    simp only [Net.Cycle.components, htop, ite_false]
    decide
  have hc₂ : simNet10Cycle₂.components = [{9}, {8}, {7}, {5, 6}, {4}, {3}, {1, 2, 10}] := by
    have htop : simNet10Cycle₂.top ≠ simNet10 := by
      simp [Net.Cycle.top, simNet10Cycle₂, simNet10]
    simp only [Net.Cycle.components, htop, ite_false]
    decide
  have hcy : ∀ γ S₁ S₂ ℓ B, Net.cycle γ S₁ S₂ ℓ B ∈ simNet10.subnets →
      Net.cycle γ S₁ S₂ ℓ B = simNet10Cycle₁.top ∨ Net.cycle γ S₁ S₂ ℓ B = simNet10Cycle₂.top := by
    intro γ S₁ S₂ ℓ B h
    simp only [simNet10, simNet10Low, Net.subnets, Side.subnets, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, Net.cycle.injEq, reduceCtorEq, List.not_mem_nil, or_false,
      false_or] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨by decide, ⟨by decide, ?_, ?_, ?_⟩,
    by simp [Net.Cycle.top, simNet10Cycle₁, simNet10Cycle₂], hcy, by simp [Net.Cycle.size, hc₁],
    by simp [Net.Cycle.size, hc₂], hc₁, hc₂, rfl, ?_⟩
  · intro γ a b ℓ B h
    simp [simNet10] at h
  · simp only [simNet10, simNet10Low, Net.EdgesA1, Side.EdgesA1]
    norm_num
  · intro γ S₁ S₂ ℓ B h
    rcases hcy γ S₁ S₂ ℓ B h with h' | h' <;>
    · simp only [Net.Cycle.top, simNet10Cycle₁, simNet10Cycle₂, Net.cycle.injEq] at h'
      rw [h'.1]
      norm_num
  · simp only [Net.Cycle.component, hc₁]
    decide

/-- **Fig. S5 (d)** (`snaq:simnets`): `n = 15`, A1, `h = 3`, `k = 4, 5, 6`. The 4-cycle is a
diamond (the main text, "On 10 and 15 taxa, both networks also had a diamond"), with `{2, …, 6}`
below the hybrid node, `{7, …, 13}` and `{1, 15}` next to the hybrid edges and `{14}` opposite: two
taxa or more next to a hybrid edge, so not a bad diamond. -/
theorem simNet15_spec :
    simNet15.taxa = Icc 1 15 ∧ A1 simNet15 ∧ simNet15Cycle₄.top ≠ simNet15Cycle₅.top ∧
      simNet15Cycle₄.top ≠ simNet15Cycle₆.top ∧ simNet15Cycle₅.top ≠ simNet15Cycle₆.top ∧
      (∀ γ S₁ S₂ ℓ B, Net.cycle γ S₁ S₂ ℓ B ∈ simNet15.subnets →
        Net.cycle γ S₁ S₂ ℓ B = simNet15Cycle₄.top ∨ Net.cycle γ S₁ S₂ ℓ B = simNet15Cycle₅.top ∨
          Net.cycle γ S₁ S₂ ℓ B = simNet15Cycle₆.top) ∧
      simNet15Cycle₄.size = 4 ∧ simNet15Cycle₅.size = 5 ∧ simNet15Cycle₆.size = 6 ∧
      simNet15Cycle₄.components =
        [{2, 3, 4, 5, 6}, {7, 8, 9, 10, 11, 12, 13}, {14}, {1, 15}] ∧
      simNet15Cycle₅.components = [{2, 3}, {4}, {5}, {6}, {1, 7, 8, 9, 10, 11, 12, 13, 14, 15}] ∧
      simNet15Cycle₆.components =
        [{10}, {11}, {12, 13}, {1, 2, 3, 4, 5, 6, 14, 15}, {7}, {8, 9}] := by
  have hc₄ : simNet15Cycle₄.components =
      [{2, 3, 4, 5, 6}, {7, 8, 9, 10, 11, 12, 13}, {14}, {1, 15}] := by
    have htop : simNet15Cycle₄.top ≠ simNet15 := by
      simp [Net.Cycle.top, simNet15Cycle₄, simNet15]
    simp only [Net.Cycle.components, htop, ite_false]
    decide
  have hc₅ : simNet15Cycle₅.components =
      [{2, 3}, {4}, {5}, {6}, {1, 7, 8, 9, 10, 11, 12, 13, 14, 15}] := by
    have htop : simNet15Cycle₅.top ≠ simNet15 := by
      simp [Net.Cycle.top, simNet15Cycle₅, simNet15]
    simp only [Net.Cycle.components, htop, ite_false]
    decide
  have hc₆ : simNet15Cycle₆.components =
      [{10}, {11}, {12, 13}, {1, 2, 3, 4, 5, 6, 14, 15}, {7}, {8, 9}] := by
    have htop : simNet15Cycle₆.top ≠ simNet15 := by
      simp [Net.Cycle.top, simNet15Cycle₆, simNet15]
    simp only [Net.Cycle.components, htop, ite_false]
    decide
  have hcy : ∀ γ S₁ S₂ ℓ B, Net.cycle γ S₁ S₂ ℓ B ∈ simNet15.subnets →
      Net.cycle γ S₁ S₂ ℓ B = simNet15Cycle₄.top ∨ Net.cycle γ S₁ S₂ ℓ B = simNet15Cycle₅.top ∨
        Net.cycle γ S₁ S₂ ℓ B = simNet15Cycle₆.top := by
    intro γ S₁ S₂ ℓ B h
    simp only [simNet15, simNet15Four, simNet15Five, simNet15Six, Net.subnets, Side.subnets,
      List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, Net.cycle.injEq, reduceCtorEq, List.not_mem_nil, or_false,
      false_or] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  refine ⟨by decide, ⟨by decide, ?_, ?_, ?_⟩,
    by simp [Net.Cycle.top, simNet15Cycle₄, simNet15Cycle₅],
    by simp [Net.Cycle.top, simNet15Cycle₄, simNet15Cycle₆],
    by simp [Net.Cycle.top, simNet15Cycle₅, simNet15Cycle₆], hcy, by simp [Net.Cycle.size, hc₄],
    by simp [Net.Cycle.size, hc₅], by simp [Net.Cycle.size, hc₆], hc₄, hc₅, hc₆⟩
  · intro γ a b ℓ B h
    simp [simNet15] at h
  · simp only [simNet15, simNet15Four, simNet15Five, simNet15Six, Net.EdgesA1, Side.EdgesA1]
    norm_num
  · intro γ S₁ S₂ ℓ B h
    rcases hcy γ S₁ S₂ ℓ B h with h' | h' | h' <;>
    · simp only [Net.Cycle.top, simNet15Cycle₄, simNet15Cycle₅, simNet15Cycle₆,
        Net.cycle.injEq] at h'
      rw [h'.1]
      norm_num

end Snaq
