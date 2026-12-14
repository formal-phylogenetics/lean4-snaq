module

public import Snaq.Figures.SimulatedNetworks
public import Snaq.Identifiability.Reduction
public import Snaq.Quartets.Induced

/-! # Fig. S1 (right) is extracted from Fig. S5 (d) (`snaq:morehyb`)

S1 Text, §1.3: "Fig. S1 (right) shows such an example: when reduced to the four taxa 1, 2, 4 and
10, the network in Fig. S5 (d) has two hybridizations of type 1."

Removing the other taxa of `Snaq.simNet15` one at a time (`Snaq.removeNet`, which suppresses the
nodes of degree two and deletes the hybrid edges of a cycle with nothing below its hybrid node)
leaves the network `Snaq.simNet15Induced` (`Snaq.simNet15_inducedSeq`). It is the network of
`Snaq.figureS1Right` (with the taxa `1, 2, 4, 10` relabelled `0, 1, 2, 3`), and one more cycle: the
6-cycle above `10` keeps its two hybrid edges and its top node, and becomes a 2-cycle on the pendant
edge of `10`. Fig. S1 (right) does not draw it. Only one lineage, that of `10`, passes through it,
and the quartet CFs on the four taxa are those of `Snaq.figureS1Right` with the parameters of the
figure (`Snaq.simNet15_quartetCF`). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

universe u

local notation "PNet" => Phylogenetics.Net

/-! ### Removing several taxa -/

section Seq

variable {X : Type u} [DecidableEq X]

/-- The network `N` with the taxa `xs` removed, first to last (`Snaq.induced`). -/
def inducedSeq : List X → PNet X → PNet X
  | [], N => N
  | x :: xs, N => inducedSeq xs (induced x N)

/-- Each removal of `inducedSeq xs N` removes a leaf of a network with another leaf and leaves
distinct leaves. -/
def RemovalsOk : List X → PNet X → Prop
  | [], _ => True
  | x :: xs, N => (removeNet x N).isSome ∧ (induced x N).leaves.Nodup ∧ RemovalsOk xs (induced x N)

/-- **The quartet CFs of four taxa are those of the network induced on them**, removing the other
taxa one at a time (`Snaq.quartetCF_induced`). -/
theorem quartetCF_inducedSeq :
    ∀ (xs : List X) (N : PNet X), RemovalsOk xs N → ∀ {a b c e : X}, a ∉ xs → b ∉ xs → c ∉ xs →
      e ∉ xs → N.quartetCF a b c e = (inducedSeq xs N).quartetCF a b c e
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | x :: xs, N, ⟨h, hnd, hok⟩, a, b, c, e, ha, hb, hc, he => by
    simp only [List.mem_cons, not_or] at ha hb hc he
    rw [quartetCF_induced ha.1 hb.1 hc.1 he.1 h hnd]
    exact quartetCF_inducedSeq xs _ hok ha.2 hb.2 hc.2 he.2

end Seq

/-! ### The network of Fig. S5 (d) on the taxa `1, 2, 4, 10` -/

/-- The network of Fig. S5 (d) on the taxa `1, 2, 4, 10`, with a network `P` in place of the part
above `10`. Its root is the node where `1` and the 4-cycle of Fig. S5 (d) meet. Without the node
above `14`, the 4-cycle is a 3-cycle, with `P` hanging from the node on its side; below its hybrid
node, the 5-cycle, without the nodes above `5` and `6`, is a 3-cycle above `2` whose side passes by
the node above `4`. -/
def simNet15Ctx (P : PNet ℕ) : PNet ℕ :=
  .tree 0.8
    (.cycle 0.3 (.node 2.2 3.4 P (.hyb 0.4)) (.hyb 2.6) 1.0
      (.cycle 0.2 (.node 2.8 2.8 (.leaf 4) (.hyb 1.0)) (.hyb 3.8) 1.8 (.leaf 2)))
    10.0 (.leaf 1)

/-- The 2-cycle on the pendant edge of `10` that the 6-cycle of Fig. S5 (d) becomes. -/
def simNet15TwoCycle : PNet ℕ := .cycle 0.2 (.hyb 3.0) (.hyb 3.0) 0.6 (.leaf 10)

/-- **The network induced by Fig. S5 (d) on the taxa `1, 2, 4, 10`.** -/
def simNet15Induced : PNet ℕ := simNet15Ctx simNet15TwoCycle

/-- The taxa removed from Fig. S5 (d), in the order of the removals. -/
def simNet15Removed : List ℕ := [15, 14, 13, 12, 11, 9, 8, 7, 6, 5, 3]

theorem simNet15_removalsOk : RemovalsOk simNet15Removed simNet15 := by
  simp only [simNet15Removed, RemovalsOk, simNet15, simNet15Four, simNet15Five, simNet15Six]
  induced_eval

/-- **Removing the other taxa from Fig. S5 (d) leaves `Snaq.simNet15Induced`** (`snaq:morehyb`):
`Snaq.figureS1Right` with a 2-cycle on the pendant edge of `10`. -/
theorem simNet15_inducedSeq : inducedSeq simNet15Removed simNet15 = simNet15Induced := by
  simp only [simNet15Removed, inducedSeq, simNet15, simNet15Four, simNet15Five, simNet15Six,
    simNet15Induced, simNet15Ctx, simNet15TwoCycle]
  induced_eval
  norm_num

/-! ### The quartet CFs -/

/-- A network with at most one sampled lineage has the forest of that lineage at its root, whatever
its cycles: the 2-cycle above `10` and the leaf `10` have the same forest at the root. -/
theorem forestDist_simNet15TwoCycle {L : Type*} [Fintype L] [DecidableEq L] (s : L → ℕ)
    (hs : #(univ.filter fun l => s l = 10) ≤ 1) :
    simNet15TwoCycle.forestDist s = (Phylogenetics.Net.leaf 10).forestDist s := by
  have ht : simNet15TwoCycle.taxa = (Phylogenetics.Net.leaf (10 : ℕ)).taxa := rfl
  have h1 : #(univ.filter fun l => s l ∈ simNet15TwoCycle.taxa) ≤ 1 := by
    simpa [simNet15TwoCycle, Phylogenetics.Net.taxa, Phylogenetics.Net.leaves,
      Phylogenetics.Side.leaves] using hs
  rw [Phylogenetics.Net.forestDist_of_card_le_one _ s h1,
    Phylogenetics.Net.forestDist_of_card_le_one _ s (ht ▸ h1), Phylogenetics.Net.sampledForest,
    Phylogenetics.Net.sampledForest, ht]

theorem forestDist_simNet15Ctx {L : Type*} [Fintype L] [DecidableEq L] (s : L → ℕ)
    {P Q : PNet ℕ} (h : P.forestDist s = Q.forestDist s) :
    (simNet15Ctx P).forestDist s = (simNet15Ctx Q).forestDist s := by
  simp only [simNet15Ctx, Phylogenetics.Net.forestDist, Phylogenetics.Side.forestDist, h]

/-- The taxa `1, 2, 4, 10` of Fig. S5 (d), as the taxa `0, 1, 2, 3` of Fig. S1 (right). -/
def figS1Taxa : Fin 4 → ℕ := ![1, 2, 4, 10]

/-- The inheritance probabilities of Fig. S1 (right) extracted from Fig. S5 (d): those of the
4-cycle and of the 5-cycle of Fig. S5 (d). -/
def figS1γ : Fin 2 → ℝ := ![0.3, 0.2]

/-- The edge lengths of Fig. S1 (right) extracted from Fig. S5 (d), in the order of
`Snaq.figureS1Right`. The pendant edge of `10` (`ℓ 7`) has the length of the edge from the 3-cycle
to the 2-cycle; the 2-cycle and the edge below it carry one lineage and do not change the quartet
CFs. -/
def figS1ℓ : Fin 11 → ℝ := ![2.8, 2.8, 1.0, 3.8, 1.8, 10.8, 2.2, 3.4, 0.4, 2.6, 1.0]

/-- Without the 2-cycle, the induced network is Fig. S1 (right), relabelled. -/
theorem simNet15Ctx_leaf_netEq :
    NetEq (simNet15Ctx (.leaf 10))
      (External.AllmanDegnanRhodes2011.relabel figS1Taxa (figureS1Right figS1γ figS1ℓ 10.0)) := by
  simp only [simNet15Ctx, External.AllmanDegnanRhodes2011.relabel, figureS1Right, Net.bind,
    Side.bind, figS1Taxa, figS1γ, figS1ℓ, Matrix.cons_val, Fin.isValue, NetEq, SideEq]
  norm_num

/-- **Fig. S1 (right) is extracted from Fig. S5 (d)** (`snaq:morehyb`): the quartet CFs of the
network of Fig. S5 (d) on the taxa `1, 2, 4, 10`, in any order, are those of `Snaq.figureS1Right`
on the taxa `0, 1, 2, 3` with the parameters of Fig. S5 (d) (`Snaq.figS1γ`, `Snaq.figS1ℓ`, the root
at distance `10` from `1`). The induced network is `Snaq.figureS1Right` with one more 2-cycle, on
the pendant edge of `10` (`Snaq.simNet15_inducedSeq`); this statement is therefore on the quartet
CFs. -/
theorem simNet15_quartetCF (a b c e : Fin 4) (h : [a, b, c, e].Nodup) :
    simNet15.quartetCF (figS1Taxa a) (figS1Taxa b) (figS1Taxa c) (figS1Taxa e) =
      (figureS1Right figS1γ figS1ℓ 10.0).quartetCF a b c e := by
  have hinj : Function.Injective figS1Taxa := by
    unfold figS1Taxa
    decide
  have hnot : ∀ i, figS1Taxa i ∉ simNet15Removed := by
    unfold figS1Taxa simNet15Removed
    decide
  rw [quartetCF_inducedSeq _ _ simNet15_removalsOk (hnot a) (hnot b) (hnot c) (hnot e),
    simNet15_inducedSeq,
    ← External.AllmanDegnanRhodes2011.quartetCF_relabel figS1Taxa hinj,
    ← simNet15Ctx_leaf_netEq.quartetCF_eq]
  -- the 2-cycle carries at most one lineage
  set q : Fin 4 → ℕ := ![figS1Taxa a, figS1Taxa b, figS1Taxa c, figS1Taxa e] with hqdef
  have hs : #(univ.filter fun l => q l = 10) ≤ 1 := by
    have hq : Function.Injective q := by
      have : q = figS1Taxa ∘ ![a, b, c, e] := by
        funext i
        fin_cases i <;> rfl
      rw [this]
      refine hinj.comp ?_
      revert h
      revert a b c e
      decide
    refine card_le_one.2 fun i hi j hj => hq ?_
    simp only [mem_filter, mem_univ, true_and] at hi hj
    rw [hi, hj]
  rw [hqdef] at hs
  simp only [Phylogenetics.Net.quartetCF, Phylogenetics.Net.geneTreeDist, simNet15Induced,
    forestDist_simNet15Ctx _ (forestDist_simNet15TwoCycle _ hs)]

end Snaq
