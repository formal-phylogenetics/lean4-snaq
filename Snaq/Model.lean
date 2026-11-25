module

public import Snaq.Defs
public import Phylogenetics.NMSC.Level1.Defs

/-! # The Challenge's model is the library's

The definitions of `Snaq.Defs`, which the Challenge copies, restate those of `Phylogenetics` in
Mathlib's vocabulary: the network terms (`Snaq.Net`, `Snaq.Side` are `Phylogenetics.Net`,
`Phylogenetics.Side`), Kingman's coalescent, the network multispecies coalescent and the quartet
CFs. This module maps the terms to the library's (`Snaq.Net.toPhylo`) and proves that the quartet
CFs agree (`Snaq.Net.quartetCF_toPhylo`), so that the library's theory applies to the Challenge's
statements. -/

@[expose] public noncomputable section

namespace Snaq

open Finset Matrix

universe u

variable {X : Type u}

mutual
/-- A network term of the Challenge as a network term of `Phylogenetics`. -/
def Net.toPhylo : Net X → Phylogenetics.Net X
  | .leaf x => .leaf x
  | .tree ℓ₁ N₁ ℓ₂ N₂ => .tree ℓ₁ N₁.toPhylo ℓ₂ N₂.toPhylo
  | .cycle γ S₁ S₂ ℓ N => .cycle γ S₁.toPhylo S₂.toPhylo ℓ N.toPhylo

/-- A side of the Challenge as a side of `Phylogenetics`. -/
def Side.toPhylo : Side X → Phylogenetics.Side X
  | .hyb ℓ => .hyb ℓ
  | .node ℓ b N S => .node ℓ b N.toPhylo S.toPhylo
end

section Kingman

variable {L : Type*} [Fintype L] [DecidableEq L]

theorem roots_eq (F : Finset (Finset L)) : roots F = Phylogenetics.roots F := rfl

theorem kingmanTransition_eq (t : ℝ) :
    (kingmanTransition t : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ) =
      Phylogenetics.kingmanTransition t := rfl

theorem kingmanAbsorption_eq :
    (kingmanAbsorption : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ) =
      Phylogenetics.kingmanAbsorption := rfl

omit [Fintype L] in
theorem forestBelow_eq (F A : Finset (Finset L)) :
    forestBelow F A = Phylogenetics.forestBelow F A := rfl

theorem forestUnion_eq (μ ν : Finset (Finset L) → ℝ) :
    forestUnion μ ν = Phylogenetics.forestUnion μ ν := rfl

theorem unroot_eq (G : Finset (Finset L)) : unroot G = Phylogenetics.unroot G := rfl

end Kingman

section Coalescent

variable [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

theorem sampledAt_eq (s : L → X) (x : X) : sampledAt s x = Phylogenetics.sampledAt s x := rfl

mutual
theorem Net.forestDist_toPhylo (s : L → X) :
    ∀ N : Net X, N.forestDist s = N.toPhylo.forestDist s
  | .leaf x => by
      ext G
      simp only [Net.forestDist, Net.toPhylo, Phylogenetics.Net.forestDist, sampledAt_eq]
      exact if_congr Iff.rfl rfl rfl
  | .tree ℓ₁ N₁ ℓ₂ N₂ => by
      simp only [Net.forestDist, Net.toPhylo, Phylogenetics.Net.forestDist,
        Net.forestDist_toPhylo s N₁, Net.forestDist_toPhylo s N₂, kingmanTransition_eq,
        forestUnion_eq]
  | .cycle γ S₁ S₂ ℓ N => by
      ext G
      simp only [Net.forestDist, Net.toPhylo, Phylogenetics.Net.forestDist,
        Net.forestDist_toPhylo s N, Side.forestDist_toPhylo s S₁, Side.forestDist_toPhylo s S₂,
        kingmanTransition_eq, forestUnion_eq, roots_eq, forestBelow_eq]

theorem Side.forestDist_toPhylo (s : L → X) :
    ∀ S : Side X, S.forestDist s = S.toPhylo.forestDist s
  | .hyb ℓ => by
      simp only [Side.forestDist, Side.toPhylo, Phylogenetics.Side.forestDist,
        kingmanTransition_eq]
  | .node ℓ b N S => by
      ext F G
      simp only [Side.forestDist, Side.toPhylo, Phylogenetics.Side.forestDist,
        Net.forestDist_toPhylo s N, Side.forestDist_toPhylo s S, kingmanTransition_eq,
        forestUnion_eq]
end

/-- **The quartet CFs of the Challenge are those of `Phylogenetics`.** -/
theorem Net.quartetCF_toPhylo (N : Net X) (a b c e : X) :
    N.quartetCF a b c e = N.toPhylo.quartetCF a b c e := by
  simp only [Net.quartetCF, Phylogenetics.Net.quartetCF, Net.geneTreeDist,
    Phylogenetics.Net.geneTreeDist, Net.forestDist_toPhylo, kingmanAbsorption_eq, unroot_eq]

end Coalescent

end Snaq
