module

public import Snaq.External.AllmanDegnanRhodes2011.Compute
public import Snaq.Quartets.QuartetTree
public import Snaq.Quartets.Displayed

/-! # The quartet CFs of the main text's examples (main text, "Quartet CF for a 4-taxon network
under ILS")

* `figure2`: the semi-directed network of Fig 2 (top right), a 3-cycle whose hybrid node is the
  parent of `C`, with minor parent on the pendant edge of `D`. Its quartet CFs
  (`figure2_quartetCF`, `snaq:fig2CF`) are the weighted averages of those of the two displayed
  trees, and it has the quartet CFs of the quartet tree `ab|cd` with internal edge `t₃`,
  `e^{-t₃} = (1-γ)e^{-t₁} + γe^{-t₁-t₂}` (`figure2_eq_quartetTree`, `snaq:fig2tree`).
* `figure3`: the semi-directed network of Fig 3, a 2-cycle whose hybrid node is the parent of the
  cherry `AB` (edge `t₁`); `figure3_quartetCF` (`snaq:fig3CF`). The main text places the root "on
  the internal edges with length `t₂`, `t₃`, `t₄`, or on the external edges to `C` or `D`".

Fig 2 is Network 2 of S1 Text with `C` and `D` exchanged, and Fig 3 is Network 4 with the cherries
`AB` and `CD` exchanged. The proofs are the main text's argument, for each rooting and each
quartet: for Fig 2, the lineage of `C` takes one hybrid edge or the other, and each CF is the
weighted average of the CFs of the two displayed trees (`Snaq.quartetCF_eq_displayed`, the tactic
`displayed_cf`); for Fig 3, the lineages of `A` and `B` coalesce on the edge `t₁` or take the
hybrid edges independently, which gives the four displayed trees of the figure
(`Snaq.quartetCF_eq_displayed₂`, the tactic `displayed₂_cf`). The CFs of the displayed trees are
those of the quartet tree (`Snaq.quartetTree_quartetCF_all`). `figure2_quartetCF_direct` and
`figure3_quartetCF_direct` give the same CFs by the direct computation of the expected score of the
four lineages (`External.AllmanDegnanRhodes2011.cf_prove`), a simpler argument that is not the
paper's. -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

/-- The edges of the network of Fig 2 that can hold the root. -/
inductive RootFig2
  /-- the pendant edge of `A`, at distance `s` from `A` -/
  | pendantA
  /-- the pendant edge of `B`, at distance `s` from `B` -/
  | pendantB
  /-- the internal edge `t₁`, at distance `s` from the node of `AB` -/
  | internal
  /-- the tree edge `t₂` of the cycle, at distance `s` from the node `v` -/
  | cycleEdge
  /-- the pendant edge of `D`, at distance `s` from `D` -/
  | pendantD
  /-- the major hybrid edge (length `ℓ₁`), at distance `s` from the hybrid node -/
  | major
  /-- the minor hybrid edge (length `ℓ₂`), at distance `s` from the hybrid node -/
  | minor

/-- **The network of Fig 2** (semi-directed version, top right): the cherry `AB` hangs by the internal
edge `t₁` from the node `v`; `v` is the major parent of the hybrid node of `C` (hybrid edge `ℓ₁`,
inheritance `1 - γ`) and is joined by `t₂` to the node `w` of `D`, the minor parent (hybrid edge
`ℓ₂`, inheritance `γ`). -/
def figure2 (r : RootFig2) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  let AB : Net (Fin 4) := .tree (p 0) (.leaf 0) (p 1) (.leaf 1)
  let C₀ : Net (Fin 4) := .cycle γ (.node t₂ (p 3) (.leaf 3) (.hyb ℓ₂)) (.hyb ℓ₁) (p 2) (.leaf 2)
  match r with
  | .pendantA => .tree s (.leaf 0) (p 0 - s) (.tree (p 1) (.leaf 1) t₁ C₀)
  | .pendantB => .tree s (.leaf 1) (p 1 - s) (.tree (p 0) (.leaf 0) t₁ C₀)
  | .internal => .tree s AB (t₁ - s) C₀
  | .cycleEdge => .cycle γ (.node (t₂ - s) (p 3) (.leaf 3) (.hyb ℓ₂)) (.node s t₁ AB (.hyb ℓ₁))
      (p 2) (.leaf 2)
  | .pendantD => .tree s (.leaf 3) (p 3 - s)
      (.cycle γ (.hyb ℓ₂) (.node t₂ t₁ AB (.hyb ℓ₁)) (p 2) (.leaf 2))
  | .major => .cycle γ (.node (ℓ₁ - s) t₁ AB (.node t₂ (p 3) (.leaf 3) (.hyb ℓ₂))) (.hyb s)
      (p 2) (.leaf 2)
  | .minor => .cycle γ (.hyb s) (.node (ℓ₂ - s) (p 3) (.leaf 3) (.node t₂ t₁ AB (.hyb ℓ₁)))
      (p 2) (.leaf 2)

/-- The edges of the network of Fig 3 that can hold the root. -/
inductive RootFig3
  /-- the tree edge `t₂`, at distance `s` from the node of the cherry `CD` -/
  | edgeT₂
  /-- the major hybrid edge (length `t₃`), at distance `s` from the hybrid node -/
  | major
  /-- the minor hybrid edge (length `t₄`), at distance `s` from the hybrid node -/
  | minor
  /-- the pendant edge of `C`, at distance `s` from `C` -/
  | pendantC
  /-- the pendant edge of `D`, at distance `s` from `D` -/
  | pendantD

/-- **The network of Fig 3**: the hybrid node is the parent of the cherry `AB` (edge `t₁`); its
parents are both the node `x`, by the major hybrid edge `t₃` (inheritance `1 - γ`) and the minor
hybrid edge `t₄` (inheritance `γ`); `x` is joined by `t₂` to the node of the cherry `CD`. -/
def figure3 (r : RootFig3) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  let AB : Net (Fin 4) := .tree (p 0) (.leaf 0) (p 1) (.leaf 1)
  let CD : Net (Fin 4) := .tree (p 2) (.leaf 2) (p 3) (.leaf 3)
  let X₀ : Net (Fin 4) := .cycle γ (.hyb t₄) (.hyb t₃) t₁ AB
  match r with
  | .edgeT₂ => .tree s CD (t₂ - s) X₀
  | .major => .cycle γ (.node (t₃ - s) t₂ CD (.hyb t₄)) (.hyb s) t₁ AB
  | .minor => .cycle γ (.hyb s) (.node (t₄ - s) t₂ CD (.hyb t₃)) t₁ AB
  | .pendantC => .tree s (.leaf 2) (p 2 - s) (.tree (p 3) (.leaf 3) t₂ X₀)
  | .pendantD => .tree s (.leaf 3) (p 3 - s) (.tree (p 2) (.leaf 2) t₂ X₀)

/-- **The network of Fig 2** (`snaq:fig2CF`; main text). For every placement of the root,
`CF_{ab|cd} = (1-γ)(1 - ⅔e^{-t₁}) + γ(1 - ⅔e^{-t₁-t₂})` and the two other quartets have equal
CFs, `CF_{ac|bd} = CF_{ad|bc} = (1-γ)⅓e^{-t₁} + γ⅓e^{-t₁-t₂}`. -/
theorem figure2_quartetCF (r : RootFig2) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) ∧
    (figure2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) ∧
    (figure2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  cases r <;> simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo] <;>
    refine ⟨?_, ?_, ?_⟩ <;> displayed_cf γ

/-- **The network of Fig 3** (`snaq:fig3CF`; main text). For every placement of the root,
`CF_{AB|CD} = 1 - e^{-t₁} + e^{-t₁}((1-γ)²(1 - ⅔e^{-t₂-t₃}) + 2γ(1-γ)(1 - ⅔e^{-t₂}) +
γ²(1 - ⅔e^{-t₄-t₂}))`. -/
theorem figure3_quartetCF (r : RootFig3) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (figure3 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      1 - Real.exp (-t₁) + Real.exp (-t₁) * ((1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) +
        2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) + γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₄ - t₂))) := by
  cases r <;> simp only [Net.quartetCF_toPhylo, figure3, Net.toPhylo, Side.toPhylo] <;>
    displayed₂_cf γ t₁ 0 1

/-- **The network of Fig 2 has the quartet CFs of a tree** (`snaq:fig2tree`; main text). If
`e^{-t₃} = (1-γ)e^{-t₁} + γe^{-t₁-t₂}` (the main text's `t₃ = -log((1-γ)e^{-t₁} + γe^{-t₁-t₂})`),
the network of Fig 2 and the quartet tree `ab|cd` with internal edge `t₃` have the same quartet
CFs, for every placement of the root on either; in particular `(1/3)e^{-t₃} = CF_{ac|bd}`. -/
theorem figure2_eq_quartetTree (r : RootFig2) (r' : RootTree) (s s' γ t₁ t₂ t₃ ℓ₁ ℓ₂ : ℝ)
    (p p' : Fin 4 → ℝ) (ht₃ : Real.exp (-t₃) = (1 - γ) * Real.exp (-t₁) + γ * Real.exp (-t₁ - t₂)) :
    (figure2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 = (quartetTree r' s' t₃ p').quartetCF 0 1 2 3 ∧
    (figure2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 = (quartetTree r' s' t₃ p').quartetCF 0 2 1 3 ∧
    (figure2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 = (quartetTree r' s' t₃ p').quartetCF 0 3 1 2 := by
  obtain ⟨h1, h2, h3⟩ := figure2_quartetCF r s γ t₁ t₂ ℓ₁ ℓ₂ p
  obtain ⟨k1, k2, k3⟩ := quartetTree_quartetCF_all r' s' t₃ p'
  rw [h1, h2, h3, k1, k2, k3, ht₃]
  refine ⟨by ring, by ring, by ring⟩

/-! ### The direct computation -/

private theorem figure2_pendantA_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .pendantA s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_pendantA_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .pendantA s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_pendantA_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .pendantA s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_pendantB_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .pendantB s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_pendantB_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .pendantB s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_pendantB_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .pendantB s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_internal_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_internal_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_internal_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .internal s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_cycleEdge_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .cycleEdge s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_cycleEdge_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .cycleEdge s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_cycleEdge_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .cycleEdge s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_pendantD_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .pendantD s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_pendantD_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .pendantD s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_pendantD_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .pendantD s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_major_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .major s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_major_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .major s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_major_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .major s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_minor_AB (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .minor s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
      (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_minor_AC (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .minor s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure2_minor_AD (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 .minor s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
      (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  simp only [Net.quartetCF_toPhylo, figure2, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **The network of Fig 2, by the direct computation.** The quartet CFs of `figure2_quartetCF`, by
the direct computation of the expected score of the four lineages
(`External.AllmanDegnanRhodes2011.cf_prove`). This argument is simpler than the paper's
and is recorded in the report's list of simpler proofs; it is not the paper's argument,
which goes through the displayed trees. -/
theorem figure2_quartetCF_direct (r : RootFig2) (s γ t₁ t₂ ℓ₁ ℓ₂ : ℝ) (p : Fin 4 → ℝ) :
    (figure2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 1 2 3 =
        (1 - γ) * (1 - 2 / 3 * Real.exp (-t₁)) + γ * (1 - 2 / 3 * Real.exp (-t₁ - t₂)) ∧
    (figure2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 2 1 3 =
        (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) ∧
    (figure2 r s γ t₁ t₂ ℓ₁ ℓ₂ p).quartetCF 0 3 1 2 =
        (1 - γ) * (1 / 3) * Real.exp (-t₁) + γ * (1 / 3) * Real.exp (-t₁ - t₂) := by
  cases r
  · exact ⟨figure2_pendantA_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_pendantA_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_pendantA_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨figure2_pendantB_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_pendantB_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_pendantB_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨figure2_internal_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_internal_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_internal_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨figure2_cycleEdge_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_cycleEdge_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_cycleEdge_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨figure2_pendantD_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_pendantD_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_pendantD_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨figure2_major_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_major_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_major_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩
  · exact ⟨figure2_minor_AB s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_minor_AC s γ t₁ t₂ ℓ₁ ℓ₂ p, figure2_minor_AD s γ t₁ t₂ ℓ₁ ℓ₂ p⟩

private theorem figure3_edgeT₂_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (figure3 .edgeT₂ s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      1 - Real.exp (-t₁) + Real.exp (-t₁) * ((1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) +
        2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) + γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₄ - t₂))) := by
  simp only [Net.quartetCF_toPhylo, figure3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure3_major_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (figure3 .major s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      1 - Real.exp (-t₁) + Real.exp (-t₁) * ((1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) +
        2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) + γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₄ - t₂))) := by
  simp only [Net.quartetCF_toPhylo, figure3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure3_minor_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (figure3 .minor s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      1 - Real.exp (-t₁) + Real.exp (-t₁) * ((1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) +
        2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) + γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₄ - t₂))) := by
  simp only [Net.quartetCF_toPhylo, figure3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure3_pendantC_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (figure3 .pendantC s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      1 - Real.exp (-t₁) + Real.exp (-t₁) * ((1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) +
        2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) + γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₄ - t₂))) := by
  simp only [Net.quartetCF_toPhylo, figure3, Net.toPhylo, Side.toPhylo]
  cf_prove

private theorem figure3_pendantD_AB (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (figure3 .pendantD s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      1 - Real.exp (-t₁) + Real.exp (-t₁) * ((1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) +
        2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) + γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₄ - t₂))) := by
  simp only [Net.quartetCF_toPhylo, figure3, Net.toPhylo, Side.toPhylo]
  cf_prove

/-- **The network of Fig 3, by the direct computation.** The quartet CFs of `figure3_quartetCF`, by
the direct computation of the expected score of the four lineages
(`External.AllmanDegnanRhodes2011.cf_prove`). This argument is simpler than the paper's
and is recorded in the report's list of simpler proofs; it is not the paper's argument,
which goes through the displayed trees. -/
theorem figure3_quartetCF_direct (r : RootFig3) (s γ t₁ t₂ t₃ t₄ : ℝ) (p : Fin 4 → ℝ) :
    (figure3 r s γ t₁ t₂ t₃ t₄ p).quartetCF 0 1 2 3 =
      1 - Real.exp (-t₁) + Real.exp (-t₁) * ((1 - γ) ^ 2 * (1 - 2 / 3 * Real.exp (-t₂ - t₃)) +
        2 * γ * (1 - γ) * (1 - 2 / 3 * Real.exp (-t₂)) + γ ^ 2 * (1 - 2 / 3 * Real.exp (-t₄ - t₂))) := by
  cases r
  · exact figure3_edgeT₂_AB s γ t₁ t₂ t₃ t₄ p
  · exact figure3_major_AB s γ t₁ t₂ t₃ t₄ p
  · exact figure3_minor_AB s γ t₁ t₂ t₃ t₄ p
  · exact figure3_pendantC_AB s γ t₁ t₂ t₃ t₄ p
  · exact figure3_pendantD_AB s γ t₁ t₂ t₃ t₄ p

end Snaq
