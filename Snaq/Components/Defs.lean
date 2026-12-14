module

public import Phylogenetics.NMSC.Level1.Defs
public import Phylogenetics.NMSC.Level1.Process

/-! # Quartets with up to two taxa in a component of a cycle: the definitions

S1 Text, §2.2 and §3.2-3.3, studies the hybridization of one cycle of an `n`-taxon network through
the quartets that have at most two taxa in each of the subnetworks attached to the cycle (its
*components*). This module defines the quantities their quartet CFs are given by
(`Snaq.quartetCF_eq_pairCycleCF`, in `Snaq.Components.Pairs`).

* `Snaq.pairSep M ℓ a b`: the probability that the gene lineages of two taxa `a, b` of a
  subnetwork `M` are still two lineages at the top of an edge of length `ℓ` above the root of `M`
  (they have not coalesced in `M` or on the edge).
* `Snaq.Net.punch C N`: the context of a subnetwork `C` in `N`, the network `N` with `C` replaced by
  a leaf `none`; `Snaq.rootPairSep N C w w'` is the analogue of `pairSep` for two taxa `w, w'` of the
  part of `N` above `C`, read from the CFs of the context when two lineages arrive at `none`.
* `Snaq.cyclePendants`, `Snaq.cyclePairSep`: the subnetworks attached to a cycle, with
  their edges, in the cyclic order of `Phylogenetics.Net.Cycle.components`, and the separation of
  two taxa of one component.
* `Snaq.pairCycleCF`: the quartet CF of four lineages at positions of a cycle, at most two per
  position: the pairs that share a position coalesce before reaching the cycle (probability
  `1 - π`) or reach it apart; the lineages of the hybrid component take the hybrid edge of `γ`
  (position `0`) or the other (position `d`) independently; the gene tree then follows the quartet
  tree that the positions induce on the path `0 — 1 — ⋯ — d` of the unfolded cycle
  (`Phylogenetics.pathCF`). With one lineage per position it is `Phylogenetics.cycleCF`, the CF of
  the induced metric quarnet (Baños 2019). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

universe u

/- The names of the Challenge's definitions in the namespace `Snaq` hide those of `Phylogenetics`;
this module works with the latter. -/
local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side

variable {X : Type u} [DecidableEq X]

/-- The probability that the gene lineages of the taxa `a` and `b`, one sampled from each, are still
two lineages at the top of an edge of length `ℓ` above the root of the network `M`. -/
def pairSep (M : PNet X) (ℓ : ℝ) (a b : X) : ℝ :=
  (M.forestDist ![a, b] ᵥ* kingmanTransition ℓ) {{0}, {1}}

open Classical in
mutual
/-- The context of the subnetwork `C` in a network: the network with every occurrence of `C`
replaced by a leaf `none`, and every other leaf `x` relabelled `some x`. -/
def Net.punch (C : PNet X) : PNet X → PNet (Option X)
  | .leaf x => if Phylogenetics.Net.leaf x = C then .leaf none else .leaf (some x)
  | .tree ℓ₁ N₁ ℓ₂ N₂ =>
      if Phylogenetics.Net.tree ℓ₁ N₁ ℓ₂ N₂ = C then .leaf none
      else .tree ℓ₁ (Net.punch C N₁) ℓ₂ (Net.punch C N₂)
  | .cycle γ S₁ S₂ ℓ N =>
      if Phylogenetics.Net.cycle γ S₁ S₂ ℓ N = C then .leaf none
      else .cycle γ (Side.punch C S₁) (Side.punch C S₂) ℓ (Net.punch C N)

/-- The context of `C` along a side. -/
def Side.punch (C : PNet X) : PSide X → PSide (Option X)
  | .hyb ℓ => .hyb ℓ
  | .node ℓ b N S => .node ℓ b (Net.punch C N) (Side.punch C S)
end

/-- The forests at the leaves of a context, for the quartet `w w' | (two lineages of the hole)`:
the lineages `0` and `1` at the taxa `w` and `w'`, the lineages `2` and `3` apart at the hole
`none`. -/
def rootInput (w w' : X) : Option X → Finset (Finset (Fin 4)) → ℝ
  | none => Pi.single {{2}, {3}} 1
  | some x => Pi.single ((if x = w then {{0}} else ∅) ∪ (if x = w' then {{1}} else ∅)) 1

/-- The separation of two taxa `w, w'` of the part of `N` above its subnetwork `C`, read from the
quartet CF that their lineages and two lineages arriving apart at the top of `C` give: the
CF of `w w' | ∙∙` in the context of `C` is `1 - (2/3) rootPairSep N C w w'`. If the part of `N`
above `C` is a tree, it is `e^{-D}`, `D` the length of the path from the top of `C` to the path
between `w` and `w'`; it may exceed `1` when that part has cycles. -/
def rootPairSep (N C : PNet X) (w w' : X) : ℝ :=
  3 / 2 * (1 - ∑ G, if ({0, 1} : Finset (Fin 4)) ∈ unroot G then
    ((Net.punch C N).forestDistOf (rootInput w w') ᵥ* kingmanAbsorption) G else 0)

section Cycle

variable {N : PNet X} (Ω : N.Cycle)

open Classical in
/-- The subnetworks attached to the cycle `Ω`, with the lengths of the edges joining them to it,
in the cyclic order of `Ω.components`: the network below the hybrid node (with the child edge of
the hybrid node), the networks hanging from `side₁` from the hybrid node up and from `side₂` from
the top node down (with their pendant edges); `none` for the component of the root of `N`, which is
not a subnetwork of `N`. -/
def cyclePendants : List (Option (ℝ × PNet X)) :=
  [some (Ω.ℓ, Ω.below)] ++ Ω.side₁.nodes.reverse.map (fun n => some (n.2.1, n.2.2)) ++
    (if Ω.top = N then [] else [none]) ++ Ω.side₂.nodes.map (fun n => some (n.2.1, n.2.2))

/-- The separation `π_i(a, b)` of two taxa `a, b` of the component `C_i` of `Ω`: for a subnetwork
attached to the cycle, the probability that their lineages reach the cycle apart
(`Snaq.pairSep`); for the component of the root, `Snaq.rootPairSep`. -/
def cyclePairSep (i : ℕ) (a b : X) : ℝ :=
  match (cyclePendants Ω).getD i none with
  | some (ℓ, M) => pairSep M ℓ a b
  | none => rootPairSep N Ω.top a b

end Cycle

/-- **The quartet CF of four lineages at positions of a cycle** (S1 Text, §2.2): the lineage `l`
is in the component at position `pos l` of a `d`-cycle with inheritance probability `γ` (of the
hybrid edge between positions `0` and `1`) and edge lengths `w m` (between the positions `m` and
`m + 1`, and `w (d - 1)` between `d - 1` and `0`), at most two lineages per position. The two
lineages of a position `i` reach the cycle apart with probability `π i`; if they have coalesced
first, the gene tree has their cherry. Otherwise each lineage of the hybrid component takes the
hybrid edge of `γ` (it is then at position `0` of the unfolded cycle `0 — 1 — ⋯ — d`) or the other
one (position `d`), independently, and the CF is that of the quartet tree on the path,
`Phylogenetics.pathCF`. The value is `CF(0 1 | 2 3)`. -/
def pairCycleCF (d : ℕ) (γ : ℝ) (w : ℕ → ℝ) (π : ℕ → ℝ) (pos : Fin 4 → ℕ) : ℝ :=
  let at_ (i : ℕ) : Finset (Fin 4) := univ.filter fun l => pos l = i
  let Q : Finset ℕ := (univ.image pos).filter fun i => #(at_ i) = 2
  let H : Finset (Fin 4) := at_ 0
  ∑ M ∈ Q.powerset, (∏ i ∈ M, (1 - π i)) * (∏ i ∈ Q \ M, π i) *
    if M.Nonempty then
      (if ∃ i ∈ M, at_ i = {0, 1} ∨ at_ i = {2, 3} then 1 else 0)
    else
      ∑ A ∈ H.powerset, γ ^ #A * (1 - γ) ^ #(H \ A) *
        pathCF w (if 0 ∈ H \ A then d else pos 0) (if 1 ∈ H \ A then d else pos 1)
          (if 2 ∈ H \ A then d else pos 2) (if 3 ∈ H \ A then d else pos 3)

end Snaq
