module

public import Snaq.External.AllmanDegnanRhodes2011.QuartetTrees
public import Snaq.Model
public import Snaq.Quartets.Relabel

/-! # The quartet CFs of a species tree (main text, "Pseudolikelihood on a network")

The paper takes the quartet CFs of a species tree from Allman, Degnan and Rhodes (2011): for the
unrooted species tree `ab|cd` with internal edge `t`, `(1 - (2/3)e^{-t}, (1/3)e^{-t}, (1/3)e^{-t})`,
whatever the placement of the root. The rootings of `Snaq.quartetTree` are the rooted trees of
their Proposition 1 (`External.AllmanDegnanRhodes2011.proposition1`). -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

private theorem quartetTree_toPhylo (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) :
    ∃ r' y p', (quartetTree r s t p).toPhylo = rootedQuartet r' t y p' := by
  cases r
  · exact ⟨.catA, p 0 - s, Function.update p 0 s, by
      simp [quartetTree, rootedQuartet, Net.toPhylo, Function.update]⟩
  · exact ⟨.catB, p 1 - s, Function.update p 1 s, by
      simp [quartetTree, rootedQuartet, Net.toPhylo, Function.update]⟩
  · exact ⟨.catC, p 2 - s, Function.update p 2 s, by
      simp [quartetTree, rootedQuartet, Net.toPhylo, Function.update]⟩
  · exact ⟨.catD, p 3 - s, Function.update p 3 s, by
      simp [quartetTree, rootedQuartet, Net.toPhylo, Function.update]⟩
  · exact ⟨.balanced, s, p, by simp [quartetTree, rootedQuartet, Net.toPhylo]⟩

/-- **The quartet CFs of a species tree** (`snaq:treeCF`; main text, from Allman, Degnan, Rhodes
2011). For every placement of the root on the quartet tree `AB|CD` with internal edge `t`,
`CF_{AB|CD} = 1 - (2/3)e^{-t}` and `CF_{AC|BD} = CF_{AD|BC} = (1/3)e^{-t}`. -/
theorem quartetTree_quartetCF (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree r s t p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-t) ∧
    (quartetTree r s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) ∧
    (quartetTree r s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) := by
  obtain ⟨r', y, p', h⟩ := quartetTree_toPhylo r s t p
  simp only [Net.quartetCF_toPhylo, h]
  exact proposition1 r' t y p'

theorem quartetTree_nodup (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree r s t p).toPhylo.leaves.Nodup := by
  cases r <;> simp [quartetTree, Net.toPhylo, Phylogenetics.Net.leaves]

/-- The quartet tree `AC|BD`: `quartetTree` with the labels `B` and `C` exchanged. -/
def quartetTreeAC (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  (quartetTree r s t p).relabel ![0, 2, 1, 3]

/-- The quartet tree `AD|BC`: `quartetTree` with the labels `B` and `D` exchanged. -/
def quartetTreeAD (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  (quartetTree r s t p).relabel ![0, 3, 2, 1]

private theorem inj_AC : Function.Injective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
private theorem inj_AD : Function.Injective (![0, 3, 2, 1] : Fin 4 → Fin 4) := by decide

/-- The quartet CFs of the quartet tree `AC|BD`. -/
theorem quartetTreeAC_quartetCF (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTreeAC r s t p).quartetCF 0 1 2 3 = 1 / 3 * Real.exp (-t) ∧
    (quartetTreeAC r s t p).quartetCF 0 2 1 3 = 1 - 2 / 3 * Real.exp (-t) ∧
    (quartetTreeAC r s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) := by
  obtain ⟨h1, h2, h3⟩ := quartetTree_quartetCF r s t p
  have hN := quartetTree_nodup r s t p
  have e1 := Net.quartetCF_relabel _ inj_AC (quartetTree r s t p) 0 2 1 3
  have e2 := Net.quartetCF_relabel _ inj_AC (quartetTree r s t p) 0 1 2 3
  have e3 := Net.quartetCF_relabel _ inj_AC (quartetTree r s t p) 0 3 2 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · rw [quartetTreeAC, e1, h2]
  · rw [quartetTreeAC, e2, h1]
  · rw [quartetTreeAC, e3, Net.quartetCF_swap_right _ hN (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h3]

/-- The quartet CFs of the quartet tree `AD|BC`. -/
theorem quartetTreeAD_quartetCF (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTreeAD r s t p).quartetCF 0 1 2 3 = 1 / 3 * Real.exp (-t) ∧
    (quartetTreeAD r s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) ∧
    (quartetTreeAD r s t p).quartetCF 0 3 1 2 = 1 - 2 / 3 * Real.exp (-t) := by
  obtain ⟨h1, h2, h3⟩ := quartetTree_quartetCF r s t p
  have hN := quartetTree_nodup r s t p
  have e1 := Net.quartetCF_relabel _ inj_AD (quartetTree r s t p) 0 3 2 1
  have e2 := Net.quartetCF_relabel _ inj_AD (quartetTree r s t p) 0 2 3 1
  have e3 := Net.quartetCF_relabel _ inj_AD (quartetTree r s t p) 0 1 3 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · rw [quartetTreeAD, e1, Net.quartetCF_swap_right _ hN (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h3]
  · rw [quartetTreeAD, e2, Net.quartetCF_swap_right _ hN (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h2]
  · rw [quartetTreeAD, e3, Net.quartetCF_swap_right _ hN (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h1]

end Snaq
