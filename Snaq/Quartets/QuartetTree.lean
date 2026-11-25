module

public import Snaq.External.AllmanDegnanRhodes2011.QuartetTrees
public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Model
public import Snaq.Quartets.Relabel

/-! # The quartet CFs of a species tree (main text, "Pseudolikelihood on a network")

The paper takes the quartet CFs of a species tree from Allman, Degnan and Rhodes (2011): for the
unrooted species tree `ab|cd` with internal edge `t`, `(1 - (2/3)e^{-t}, (1/3)e^{-t}, (1/3)e^{-t})`,
whatever the placement of the root. The rootings of `Snaq.quartetTree` are the rooted trees of
their Proposition 1 (`External.AllmanDegnanRhodes2011.proposition1`), which holds for positive
lengths, as for the species trees of the source: `quartetTree_quartetCF`.

The paper's identities between networks and trees with transformed lengths (S1 Text, §1.2) hold for
all real lengths, a transformed length being possibly negative. `quartetTree_quartetCF_all` gives
the same formulas for all real lengths, by the computation that proves the CFs of the paper's
networks (`External.AllmanDegnanRhodes2011.cf_prove`); the library has no such statement. -/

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

/-- The length of the edge that holds the root of `quartetTree r s t p`. -/
def RootTree.edgeLength (t : ℝ) (p : Fin 4 → ℝ) : RootTree → ℝ
  | .pendantA => p 0
  | .pendantB => p 1
  | .pendantC => p 2
  | .pendantD => p 3
  | .internal => t

/-- **The quartet CFs of a species tree** (`snaq:treeCF`; main text, from Allman, Degnan, Rhodes
2011). For every placement of the root, strictly inside an edge, on the quartet tree `AB|CD` with
positive lengths and internal edge `t`, `CF_{AB|CD} = 1 - (2/3)e^{-t}` and
`CF_{AC|BD} = CF_{AD|BC} = (1/3)e^{-t}`. -/
theorem quartetTree_quartetCF (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) (ht : 0 < t)
    (hp : ∀ i, 0 < p i) (hs : 0 < s) (hs' : s < r.edgeLength t p) :
    (quartetTree r s t p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-t) ∧
    (quartetTree r s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) ∧
    (quartetTree r s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) := by
  have hupd : ∀ (j : Fin 4) (i : Fin 4), 0 < Function.update p j s i := by
    intro j i
    by_cases h : i = j
    · subst h; simp [hs]
    · simp [h, hp i]
  simp only [Net.quartetCF_toPhylo]
  cases r
  · rw [show (quartetTree .pendantA s t p).toPhylo = rootedQuartet .catA t (p 0 - s)
      (Function.update p 0 s) by simp [quartetTree, rootedQuartet, Net.toPhylo, Function.update]]
    exact proposition1 _ t _ _ ht (by simp [RootTree.edgeLength] at hs'; linarith)
      (by intro h; cases h) (hupd 0)
  · rw [show (quartetTree .pendantB s t p).toPhylo = rootedQuartet .catB t (p 1 - s)
      (Function.update p 1 s) by simp [quartetTree, rootedQuartet, Net.toPhylo, Function.update]]
    exact proposition1 _ t _ _ ht (by simp [RootTree.edgeLength] at hs'; linarith)
      (by intro h; cases h) (hupd 1)
  · rw [show (quartetTree .pendantC s t p).toPhylo = rootedQuartet .catC t (p 2 - s)
      (Function.update p 2 s) by simp [quartetTree, rootedQuartet, Net.toPhylo, Function.update]]
    exact proposition1 _ t _ _ ht (by simp [RootTree.edgeLength] at hs'; linarith)
      (by intro h; cases h) (hupd 2)
  · rw [show (quartetTree .pendantD s t p).toPhylo = rootedQuartet .catD t (p 3 - s)
      (Function.update p 3 s) by simp [quartetTree, rootedQuartet, Net.toPhylo, Function.update]]
    exact proposition1 _ t _ _ ht (by simp [RootTree.edgeLength] at hs'; linarith)
      (by intro h; cases h) (hupd 3)
  · rw [show (quartetTree .internal s t p).toPhylo = rootedQuartet .balanced t s p by
      simp [quartetTree, rootedQuartet, Net.toPhylo]]
    exact proposition1 _ t s p ht hs (fun _ => by simpa [RootTree.edgeLength] using hs') hp

private theorem qt_pendantA_AB (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .pendantA s t p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_pendantA_AC (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .pendantA s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_pendantA_AD (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .pendantA s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_pendantB_AB (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .pendantB s t p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_pendantB_AC (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .pendantB s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_pendantB_AD (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .pendantB s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_pendantC_AB (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .pendantC s t p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_pendantC_AC (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .pendantC s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_pendantC_AD (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .pendantC s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_pendantD_AB (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .pendantD s t p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_pendantD_AC (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .pendantD s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_pendantD_AD (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .pendantD s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_internal_AB (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .internal s t p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_internal_AC (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .internal s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

private theorem qt_internal_AD (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree .internal s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) := by
  simp only [Net.quartetCF_toPhylo, quartetTree, Net.toPhylo]
  cf_prove

/-- **The quartet CFs of a species tree, for all real lengths** (`snaq:treeCF`): for every
placement of the root on the quartet tree `AB|CD` with internal edge `t`,
`CF_{AB|CD} = 1 - (2/3)e^{-t}` and `CF_{AC|BD} = CF_{AD|BC} = (1/3)e^{-t}`, by the computation of
`External.AllmanDegnanRhodes2011.cf_prove`. For positive lengths, `quartetTree_quartetCF` reads the
same formulas off Allman, Degnan, Rhodes 2011. -/
theorem quartetTree_quartetCF_all (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree r s t p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-t) ∧
    (quartetTree r s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) ∧
    (quartetTree r s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) := by
  cases r
  · exact ⟨qt_pendantA_AB s t p, qt_pendantA_AC s t p, qt_pendantA_AD s t p⟩
  · exact ⟨qt_pendantB_AB s t p, qt_pendantB_AC s t p, qt_pendantB_AD s t p⟩
  · exact ⟨qt_pendantC_AB s t p, qt_pendantC_AC s t p, qt_pendantC_AD s t p⟩
  · exact ⟨qt_pendantD_AB s t p, qt_pendantD_AC s t p, qt_pendantD_AD s t p⟩
  · exact ⟨qt_internal_AB s t p, qt_internal_AC s t p, qt_internal_AD s t p⟩


theorem quartetTree_nodup (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTree r s t p).toPhylo.leaves.Nodup := by
  cases r <;> simp [quartetTree, Net.toPhylo, Phylogenetics.Net.leaves]

private theorem inj_AC : Function.Injective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
private theorem inj_AD : Function.Injective (![0, 3, 2, 1] : Fin 4 → Fin 4) := by decide

/-- The quartet CFs of the quartet tree `AC|BD`, for all real lengths. -/
theorem quartetTreeAC_quartetCF (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTreeAC r s t p).quartetCF 0 1 2 3 = 1 / 3 * Real.exp (-t) ∧
    (quartetTreeAC r s t p).quartetCF 0 2 1 3 = 1 - 2 / 3 * Real.exp (-t) ∧
    (quartetTreeAC r s t p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-t) := by
  obtain ⟨h1, h2, h3⟩ := quartetTree_quartetCF_all r s t p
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

/-- The quartet CFs of the quartet tree `AD|BC`, for all real lengths. -/
theorem quartetTreeAD_quartetCF (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) :
    (quartetTreeAD r s t p).quartetCF 0 1 2 3 = 1 / 3 * Real.exp (-t) ∧
    (quartetTreeAD r s t p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-t) ∧
    (quartetTreeAD r s t p).quartetCF 0 3 1 2 = 1 - 2 / 3 * Real.exp (-t) := by
  obtain ⟨h1, h2, h3⟩ := quartetTree_quartetCF_all r s t p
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
