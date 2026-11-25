module

public import Snaq.External.AllmanDegnanRhodes2011.Compute

/-! # Identifiability from quartets versus triples (S1 Text, §5)

Yu and Nakhleh (2015) give two rooted networks on the taxa `A, B, C, D`, not distinguishable by their
rooted triples; S1 Text adds an outgroup `E` and shows that the quartet CFs of the 4-taxon sets with
`E` agree while the CF of `AB|CD` differs. The two networks, as drawn in S1 Text (Fig. S4), with the
taxa `A = 0`, …, `E = 4`:

* `psiAlpha` (drawn as `Ψ₁`): the hybrid node is the parent of the cherry `CD` (edge `b₄`); its
  parents are the root `r` of the ingroup (hybrid edge `b₃`, inheritance `1 - α`) and a node `q` on
  the path to `B` (hybrid edge `b₅`, inheritance `α`); `r` is joined to the node `x` of `A` by `b₂`,
  and `x` to `q` by `b₁`.
* `psiBeta` (drawn as `Ψ₂`): the hybrid node is the parent of `B`; its parents are a node `p` on the
  path to `A` (inheritance `β`), at distance `l₂` from `r`, and the node `y` (inheritance `1 - β`),
  at distance `l₃` from `r`, which is joined to the cherry `CD` by `l₁`.

The outgroup `E` joins `r` at the root of the whole network (edge `e₀`); `p` holds the pendant
lengths. `psiAlpha_quartetCF` and `psiBeta_quartetCF` (`snaq:yu`) are the five formulas of S1 Text:
those that S1 Text writes for `Ψ₂` are those of `psiAlpha`, and those it writes for `Ψ₁` are those
of `psiBeta`, while its numbers follow the figure's names (a misprint in the names). -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011 Phylogenetics

/-- The network drawn as `Ψ₁` in Fig. S4 of S1 Text, rooted as drawn, with the outgroup `E`. -/
def psiAlpha (α b₁ b₂ b₃ b₄ b₅ e₀ : ℝ) (p : Fin 5 → ℝ) : Net (Fin 5) :=
  .tree (p 4) (.leaf 4) e₀
    (.cycle α (.node b₂ (p 0) (.leaf 0) (.node b₁ (p 1) (.leaf 1) (.hyb b₅))) (.hyb b₃) b₄
      (.tree (p 2) (.leaf 2) (p 3) (.leaf 3)))

/-- The network drawn as `Ψ₂` in Fig. S4 of S1 Text, rooted as drawn, with the outgroup `E`. The
hybrid edges have lengths `m₁` (from `p`) and `m₂` (from `y`). -/
def psiBeta (β l₁ l₂ l₃ m₁ m₂ e₀ : ℝ) (p : Fin 5 → ℝ) : Net (Fin 5) :=
  .tree (p 4) (.leaf 4) e₀
    (.cycle β (.node l₂ (p 0) (.leaf 0) (.hyb m₁)) (.node l₃ l₁ (.tree (p 2) (.leaf 2) (p 3) (.leaf 3))
      (.hyb m₂)) (p 1) (.leaf 1))

private theorem psiAlpha_cf0 (α b₁ b₂ b₃ b₄ b₅ e₀ : ℝ) (p : Fin 5 → ℝ) :
    (psiAlpha α b₁ b₂ b₃ b₄ b₅ e₀ p).quartetCF 1 2 0 4 =
      α * (1 - 2 / 3 * Real.exp (-b₁)) + (1 - α) * (1 / 3 * Real.exp (-b₂)) := by
  simp only [psiAlpha]
  cf_prove

private theorem psiAlpha_cf1 (α b₁ b₂ b₃ b₄ b₅ e₀ : ℝ) (p : Fin 5 → ℝ) :
    (psiAlpha α b₁ b₂ b₃ b₄ b₅ e₀ p).quartetCF 1 0 2 4 =
      α * (1 / 3 * Real.exp (-b₁)) + (1 - α) * (1 - 2 / 3 * Real.exp (-b₂)) := by
  simp only [psiAlpha]
  cf_prove

private theorem psiAlpha_cf2 (α b₁ b₂ b₃ b₄ b₅ e₀ : ℝ) (p : Fin 5 → ℝ) :
    (psiAlpha α b₁ b₂ b₃ b₄ b₅ e₀ p).quartetCF 1 4 2 3 =
      α ^ 2 * (1 - 2 / 3 * Real.exp (-b₄ - b₅)) +
        2 * α * (1 - α) * (1 - Real.exp (-b₄) + 1 / 3 * Real.exp (-b₂ - b₄ - b₁)) +
        (1 - α) ^ 2 * (1 - 2 / 3 * Real.exp (-b₄ - b₃)) := by
  simp only [psiAlpha]
  cf_prove

private theorem psiAlpha_cf3 (α b₁ b₂ b₃ b₄ b₅ e₀ : ℝ) (p : Fin 5 → ℝ) :
    (psiAlpha α b₁ b₂ b₃ b₄ b₅ e₀ p).quartetCF 0 4 2 3 =
      α ^ 2 * (1 - 2 / 3 * Real.exp (-b₄ - b₅ - b₁)) +
        2 * α * (1 - α) * (1 - Real.exp (-b₄) + 1 / 3 * Real.exp (-b₂ - b₄)) +
        (1 - α) ^ 2 * (1 - 2 / 3 * Real.exp (-b₄ - b₃)) := by
  simp only [psiAlpha]
  cf_prove

private theorem psiAlpha_cf4 (α b₁ b₂ b₃ b₄ b₅ e₀ : ℝ) (p : Fin 5 → ℝ) :
    (psiAlpha α b₁ b₂ b₃ b₄ b₅ e₀ p).quartetCF 0 1 2 3 =
      α ^ 2 * (1 - 2 / 3 * Real.exp (-b₄ - b₅)) +
        2 * α * (1 - α) * (1 - Real.exp (-b₄) + 1 / 3 * Real.exp (-b₄ - b₁)) +
        (1 - α) ^ 2 * (1 - 2 / 3 * Real.exp (-b₄ - b₃ - b₂)) := by
  simp only [psiAlpha]
  cf_prove

/-- **The quartet CFs of the network drawn as `Ψ₁`** (`snaq:yu`; S1 Text, §5): `CF_{BC|AE}`,
`CF_{BA|CE}`, `CF_{BE|CD}`, `CF_{AE|CD}` and `CF_{AB|CD}`, the formulas that S1 Text writes for
`Ψ₂`. -/
theorem psiAlpha_quartetCF (α b₁ b₂ b₃ b₄ b₅ e₀ : ℝ) (p : Fin 5 → ℝ) :
    (psiAlpha α b₁ b₂ b₃ b₄ b₅ e₀ p).quartetCF 1 2 0 4 =
      α * (1 - 2 / 3 * Real.exp (-b₁)) + (1 - α) * (1 / 3 * Real.exp (-b₂)) ∧
    (psiAlpha α b₁ b₂ b₃ b₄ b₅ e₀ p).quartetCF 1 0 2 4 =
      α * (1 / 3 * Real.exp (-b₁)) + (1 - α) * (1 - 2 / 3 * Real.exp (-b₂)) ∧
    (psiAlpha α b₁ b₂ b₃ b₄ b₅ e₀ p).quartetCF 1 4 2 3 =
      α ^ 2 * (1 - 2 / 3 * Real.exp (-b₄ - b₅)) +
        2 * α * (1 - α) * (1 - Real.exp (-b₄) + 1 / 3 * Real.exp (-b₂ - b₄ - b₁)) +
        (1 - α) ^ 2 * (1 - 2 / 3 * Real.exp (-b₄ - b₃)) ∧
    (psiAlpha α b₁ b₂ b₃ b₄ b₅ e₀ p).quartetCF 0 4 2 3 =
      α ^ 2 * (1 - 2 / 3 * Real.exp (-b₄ - b₅ - b₁)) +
        2 * α * (1 - α) * (1 - Real.exp (-b₄) + 1 / 3 * Real.exp (-b₂ - b₄)) +
        (1 - α) ^ 2 * (1 - 2 / 3 * Real.exp (-b₄ - b₃)) ∧
    (psiAlpha α b₁ b₂ b₃ b₄ b₅ e₀ p).quartetCF 0 1 2 3 =
      α ^ 2 * (1 - 2 / 3 * Real.exp (-b₄ - b₅)) +
        2 * α * (1 - α) * (1 - Real.exp (-b₄) + 1 / 3 * Real.exp (-b₄ - b₁)) +
        (1 - α) ^ 2 * (1 - 2 / 3 * Real.exp (-b₄ - b₃ - b₂)) :=
  ⟨psiAlpha_cf0 α b₁ b₂ b₃ b₄ b₅ e₀ p, psiAlpha_cf1 α b₁ b₂ b₃ b₄ b₅ e₀ p, psiAlpha_cf2 α b₁ b₂ b₃ b₄ b₅ e₀ p, psiAlpha_cf3 α b₁ b₂ b₃ b₄ b₅ e₀ p,
    psiAlpha_cf4 α b₁ b₂ b₃ b₄ b₅ e₀ p⟩

private theorem psiBeta_cf0 (β l₁ l₂ l₃ m₁ m₂ e₀ : ℝ) (p : Fin 5 → ℝ) :
    (psiBeta β l₁ l₂ l₃ m₁ m₂ e₀ p).quartetCF 1 2 0 4 =
      (1 - β) * (1 - 2 / 3 * Real.exp (-l₃)) + β * (1 / 3 * Real.exp (-l₂)) := by
  simp only [psiBeta]
  cf_prove

private theorem psiBeta_cf1 (β l₁ l₂ l₃ m₁ m₂ e₀ : ℝ) (p : Fin 5 → ℝ) :
    (psiBeta β l₁ l₂ l₃ m₁ m₂ e₀ p).quartetCF 1 0 2 4 =
      (1 - β) * (1 / 3 * Real.exp (-l₃)) + β * (1 - 2 / 3 * Real.exp (-l₂)) := by
  simp only [psiBeta]
  cf_prove

private theorem psiBeta_cf2 (β l₁ l₂ l₃ m₁ m₂ e₀ : ℝ) (p : Fin 5 → ℝ) :
    (psiBeta β l₁ l₂ l₃ m₁ m₂ e₀ p).quartetCF 1 4 2 3 =
      (1 - β) * (1 - 2 / 3 * Real.exp (-l₁)) + β * (1 - 2 / 3 * Real.exp (-l₃ - l₁)) := by
  simp only [psiBeta]
  cf_prove

private theorem psiBeta_cf3 (β l₁ l₂ l₃ m₁ m₂ e₀ : ℝ) (p : Fin 5 → ℝ) :
    (psiBeta β l₁ l₂ l₃ m₁ m₂ e₀ p).quartetCF 0 4 2 3 =
      1 - 2 / 3 * Real.exp (-l₁ - l₃) := by
  simp only [psiBeta]
  cf_prove

private theorem psiBeta_cf4 (β l₁ l₂ l₃ m₁ m₂ e₀ : ℝ) (p : Fin 5 → ℝ) :
    (psiBeta β l₁ l₂ l₃ m₁ m₂ e₀ p).quartetCF 0 1 2 3 =
      (1 - β) * (1 - 2 / 3 * Real.exp (-l₁)) + β * (1 - 2 / 3 * Real.exp (-l₃ - l₂ - l₁)) := by
  simp only [psiBeta]
  cf_prove

/-- **The quartet CFs of the network drawn as `Ψ₂`** (`snaq:yu`; S1 Text, §5): the formulas that
S1 Text writes for `Ψ₁`. -/
theorem psiBeta_quartetCF (β l₁ l₂ l₃ m₁ m₂ e₀ : ℝ) (p : Fin 5 → ℝ) :
    (psiBeta β l₁ l₂ l₃ m₁ m₂ e₀ p).quartetCF 1 2 0 4 =
      (1 - β) * (1 - 2 / 3 * Real.exp (-l₃)) + β * (1 / 3 * Real.exp (-l₂)) ∧
    (psiBeta β l₁ l₂ l₃ m₁ m₂ e₀ p).quartetCF 1 0 2 4 =
      (1 - β) * (1 / 3 * Real.exp (-l₃)) + β * (1 - 2 / 3 * Real.exp (-l₂)) ∧
    (psiBeta β l₁ l₂ l₃ m₁ m₂ e₀ p).quartetCF 1 4 2 3 =
      (1 - β) * (1 - 2 / 3 * Real.exp (-l₁)) + β * (1 - 2 / 3 * Real.exp (-l₃ - l₁)) ∧
    (psiBeta β l₁ l₂ l₃ m₁ m₂ e₀ p).quartetCF 0 4 2 3 =
      1 - 2 / 3 * Real.exp (-l₁ - l₃) ∧
    (psiBeta β l₁ l₂ l₃ m₁ m₂ e₀ p).quartetCF 0 1 2 3 =
      (1 - β) * (1 - 2 / 3 * Real.exp (-l₁)) + β * (1 - 2 / 3 * Real.exp (-l₃ - l₂ - l₁)) :=
  ⟨psiBeta_cf0 β l₁ l₂ l₃ m₁ m₂ e₀ p, psiBeta_cf1 β l₁ l₂ l₃ m₁ m₂ e₀ p, psiBeta_cf2 β l₁ l₂ l₃ m₁ m₂ e₀ p, psiBeta_cf3 β l₁ l₂ l₃ m₁ m₂ e₀ p,
    psiBeta_cf4 β l₁ l₂ l₃ m₁ m₂ e₀ p⟩

end Snaq
