module

public import Snaq.Defs
public import Phylogenetics.NMSC.Level1.Defs

/-! # The Challenge's model is the library's

The definitions of `Snaq.Defs`, which the Challenge copies, restate those of `Phylogenetics` in
Mathlib's vocabulary: the network terms (`Snaq.Net`, `Snaq.Side` are `Phylogenetics.Net`,
`Phylogenetics.Side`), Kingman's coalescent, the network multispecies coalescent and the quartet
CFs. This module maps the terms to the library's (`Snaq.Net.toPhylo`, a bijection with inverse
`Snaq.Net.ofPhylo`: `Snaq.Net.equivPhylo`) and proves that the quartet CFs agree
(`Snaq.Net.quartetCF_toPhylo`), so that the library's theory applies to the Challenge's statements.
`Snaq.Bridge.Cycles` and `Snaq.Bridge.Identifiability` carry the cycles of a network, A1 and the
notions of detection and identifiability across the same map. -/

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

mutual
/-- A network term of `Phylogenetics` as a network term of the Challenge: the inverse of
`Snaq.Net.toPhylo`. -/
def Net.ofPhylo : Phylogenetics.Net X → Net X
  | .leaf x => .leaf x
  | .tree ℓ₁ N₁ ℓ₂ N₂ => .tree ℓ₁ (Net.ofPhylo N₁) ℓ₂ (Net.ofPhylo N₂)
  | .cycle γ S₁ S₂ ℓ N => .cycle γ (Side.ofPhylo S₁) (Side.ofPhylo S₂) ℓ (Net.ofPhylo N)

/-- A side of `Phylogenetics` as a side of the Challenge. -/
def Side.ofPhylo : Phylogenetics.Side X → Side X
  | .hyb ℓ => .hyb ℓ
  | .node ℓ b N S => .node ℓ b (Net.ofPhylo N) (Side.ofPhylo S)
end

mutual
theorem Net.toPhylo_ofPhylo : ∀ N : Phylogenetics.Net X, (Net.ofPhylo N).toPhylo = N
  | .leaf _ => rfl
  | .tree ℓ₁ N₁ ℓ₂ N₂ => by
      simp only [Net.ofPhylo, Net.toPhylo, Net.toPhylo_ofPhylo N₁, Net.toPhylo_ofPhylo N₂]
  | .cycle γ S₁ S₂ ℓ N => by
      simp only [Net.ofPhylo, Net.toPhylo, Side.toPhylo_ofPhylo S₁, Side.toPhylo_ofPhylo S₂,
        Net.toPhylo_ofPhylo N]

theorem Side.toPhylo_ofPhylo : ∀ S : Phylogenetics.Side X, (Side.ofPhylo S).toPhylo = S
  | .hyb _ => rfl
  | .node ℓ b N S => by
      simp only [Side.ofPhylo, Side.toPhylo, Net.toPhylo_ofPhylo N, Side.toPhylo_ofPhylo S]
end

mutual
theorem Net.ofPhylo_toPhylo : ∀ N : Net X, Net.ofPhylo N.toPhylo = N
  | .leaf _ => rfl
  | .tree ℓ₁ N₁ ℓ₂ N₂ => by
      simp only [Net.ofPhylo, Net.toPhylo, Net.ofPhylo_toPhylo N₁, Net.ofPhylo_toPhylo N₂]
  | .cycle γ S₁ S₂ ℓ N => by
      simp only [Net.ofPhylo, Net.toPhylo, Side.ofPhylo_toPhylo S₁, Side.ofPhylo_toPhylo S₂,
        Net.ofPhylo_toPhylo N]

theorem Side.ofPhylo_toPhylo : ∀ S : Side X, Side.ofPhylo S.toPhylo = S
  | .hyb _ => rfl
  | .node ℓ b N S => by
      simp only [Side.ofPhylo, Side.toPhylo, Net.ofPhylo_toPhylo N, Side.ofPhylo_toPhylo S]
end

/-- **The network terms of the Challenge are those of `Phylogenetics`**: `Snaq.Net.toPhylo` is a
bijection, with inverse `Snaq.Net.ofPhylo`. -/
def Net.equivPhylo : Net X ≃ Phylogenetics.Net X where
  toFun := Net.toPhylo
  invFun := Net.ofPhylo
  left_inv := Net.ofPhylo_toPhylo
  right_inv := Net.toPhylo_ofPhylo

/-- The sides of the Challenge are those of `Phylogenetics`. -/
def Side.equivPhylo : Side X ≃ Phylogenetics.Side X where
  toFun := Side.toPhylo
  invFun := Side.ofPhylo
  left_inv := Side.ofPhylo_toPhylo
  right_inv := Side.toPhylo_ofPhylo

theorem Net.toPhylo_injective : Function.Injective (Net.toPhylo (X := X)) :=
  Net.equivPhylo.injective

theorem Net.toPhylo_surjective : Function.Surjective (Net.toPhylo (X := X)) :=
  Net.equivPhylo.surjective

theorem Side.toPhylo_injective : Function.Injective (Side.toPhylo (X := X)) :=
  Side.equivPhylo.injective

theorem Side.toPhylo_surjective : Function.Surjective (Side.toPhylo (X := X)) :=
  Side.equivPhylo.surjective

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

/-! ### The entries of `Net.cf15` -/

theorem Net.cf15_0 (N : Net (Fin 5)) : N.cf15 0 = N.quartetCF 0 1 2 3 := rfl
theorem Net.cf15_1 (N : Net (Fin 5)) : N.cf15 1 = N.quartetCF 0 3 1 2 := rfl
theorem Net.cf15_2 (N : Net (Fin 5)) : N.cf15 2 = N.quartetCF 0 2 1 3 := rfl
theorem Net.cf15_3 (N : Net (Fin 5)) : N.cf15 3 = N.quartetCF 0 1 2 4 := rfl
theorem Net.cf15_4 (N : Net (Fin 5)) : N.cf15 4 = N.quartetCF 0 4 1 2 := rfl
theorem Net.cf15_5 (N : Net (Fin 5)) : N.cf15 5 = N.quartetCF 0 2 1 4 := rfl
theorem Net.cf15_6 (N : Net (Fin 5)) : N.cf15 6 = N.quartetCF 0 2 3 4 := rfl
theorem Net.cf15_7 (N : Net (Fin 5)) : N.cf15 7 = N.quartetCF 0 3 2 4 := rfl
theorem Net.cf15_8 (N : Net (Fin 5)) : N.cf15 8 = N.quartetCF 0 4 2 3 := rfl
theorem Net.cf15_9 (N : Net (Fin 5)) : N.cf15 9 = N.quartetCF 1 2 3 4 := rfl
theorem Net.cf15_10 (N : Net (Fin 5)) : N.cf15 10 = N.quartetCF 1 3 2 4 := rfl
theorem Net.cf15_11 (N : Net (Fin 5)) : N.cf15 11 = N.quartetCF 1 4 2 3 := rfl
theorem Net.cf15_12 (N : Net (Fin 5)) : N.cf15 12 = N.quartetCF 0 1 3 4 := rfl
theorem Net.cf15_13 (N : Net (Fin 5)) : N.cf15 13 = N.quartetCF 0 3 1 4 := rfl
theorem Net.cf15_14 (N : Net (Fin 5)) : N.cf15 14 = N.quartetCF 0 4 1 3 := rfl

end Snaq
