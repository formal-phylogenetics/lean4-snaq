module

public import Snaq.External.AllmanDegnanRhodes2011.Symmetry
public import Snaq.Model

/-! # Relabelling the taxa of a network term

`Snaq.Net.relabel σ N` relabels the leaf `x` of `N` as `σ x`. For injective `σ` its quartet CFs are
those of `N` at the relabelled taxa (`Snaq.Net.quartetCF_relabel`), and a quartet CF depends only on
its split (`Snaq.Net.quartetCF_swap_left`, `…_swap_right`, `…_swap_pairs`). -/

@[expose] public section

namespace Snaq

open External.AllmanDegnanRhodes2011

universe u v

variable {X : Type u} {Y : Type v}

mutual
/-- Relabel the leaves of a network. -/
def Net.relabel (σ : X → Y) : Net X → Net Y
  | .leaf x => .leaf (σ x)
  | .tree ℓ₁ N₁ ℓ₂ N₂ => .tree ℓ₁ (N₁.relabel σ) ℓ₂ (N₂.relabel σ)
  | .cycle γ S₁ S₂ ℓ N => .cycle γ (S₁.relabel σ) (S₂.relabel σ) ℓ (N.relabel σ)

/-- Relabel the leaves of a side. -/
def Side.relabel (σ : X → Y) : Side X → Side Y
  | .hyb ℓ => .hyb ℓ
  | .node ℓ b N S => .node ℓ b (N.relabel σ) (S.relabel σ)
end

mutual
theorem Net.toPhylo_relabel (σ : X → Y) :
    ∀ N : Net X, (N.relabel σ).toPhylo = N.toPhylo.bind fun x => .leaf (σ x)
  | .leaf x => by simp [Net.relabel, Net.toPhylo, Phylogenetics.Net.bind]
  | .tree ℓ₁ N₁ ℓ₂ N₂ => by
      simp [Net.relabel, Net.toPhylo, Phylogenetics.Net.bind, Net.toPhylo_relabel σ N₁,
        Net.toPhylo_relabel σ N₂]
  | .cycle γ S₁ S₂ ℓ N => by
      simp [Net.relabel, Net.toPhylo, Phylogenetics.Net.bind, Net.toPhylo_relabel σ N,
        Side.toPhylo_relabel σ S₁, Side.toPhylo_relabel σ S₂]

theorem Side.toPhylo_relabel (σ : X → Y) :
    ∀ S : Side X, (S.relabel σ).toPhylo = S.toPhylo.bind fun x => .leaf (σ x)
  | .hyb ℓ => by simp [Side.relabel, Side.toPhylo, Phylogenetics.Side.bind]
  | .node ℓ b N S => by
      simp [Side.relabel, Side.toPhylo, Phylogenetics.Side.bind, Net.toPhylo_relabel σ N,
        Side.toPhylo_relabel σ S]
end

variable [DecidableEq X] [DecidableEq Y]

/-- **Relabelling the taxa**: for injective `σ`, the quartet CFs of the relabelled network at the
relabelled taxa are those of the network. -/
theorem Net.quartetCF_relabel (σ : X → Y) (hσ : Function.Injective σ) (N : Net X) (a b c e : X) :
    (N.relabel σ).quartetCF (σ a) (σ b) (σ c) (σ e) = N.quartetCF a b c e := by
  rw [Net.quartetCF_toPhylo, Net.quartetCF_toPhylo, Net.toPhylo_relabel]
  exact External.AllmanDegnanRhodes2011.quartetCF_relabel σ hσ N.toPhylo a b c e

section Split

variable [Fintype X] (N : Net X) (hN : N.toPhylo.leaves.Nodup) {a b c e : X} (hab : a ≠ b)
  (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)

include hN hab hac hae hbc hbe hce

theorem Net.quartetCF_swap_left : N.quartetCF a b c e = N.quartetCF b a c e := by
  rw [Net.quartetCF_toPhylo, Net.quartetCF_toPhylo]
  exact External.AllmanDegnanRhodes2011.quartetCF_swap_left N.toPhylo hN hab hac hae hbc hbe hce

theorem Net.quartetCF_swap_right : N.quartetCF a b c e = N.quartetCF a b e c := by
  rw [Net.quartetCF_toPhylo, Net.quartetCF_toPhylo]
  exact External.AllmanDegnanRhodes2011.quartetCF_swap_right N.toPhylo hN hab hac hae hbc hbe hce

theorem Net.quartetCF_swap_pairs : N.quartetCF a b c e = N.quartetCF c e a b := by
  rw [Net.quartetCF_toPhylo, Net.quartetCF_toPhylo]
  exact External.AllmanDegnanRhodes2011.quartetCF_swap_pairs N.toPhylo hN hab hac hae hbc hbe hce

end Split

end Snaq
