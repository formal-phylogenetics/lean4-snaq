module

public import Snaq.Quartets.QuartetTree
import Phylogenetics.NMSC.Level1.Context

/-! # Displayed trees (main text, "Quartet CF for a 4-taxon network under ILS")

The paper computes the quartet CFs of a network with one hybridization as weighted averages of the
quartet CFs of species trees. This module follows that argument on the network terms of
`Phylogenetics` with one cycle.

* **Displayed trees as terms.** `graft S ℓ M` reads the side `S` of a cycle, with the tree `M`
  hanging from the hybrid node by an edge of length `ℓ`, as a tree hanging from the top node of the
  cycle; `prune S` reads it with nothing at its bottom (the hybrid edge deleted). The nodes of
  degree two are suppressed, their edges merged. `displayed c N` is the tree displayed by `N` in
  which the lineages at the hybrid node take the side `S₁` (`c = true`) or `S₂`; `displayed₂` gives
  the four trees of the main text's Fig 3, when two lineages of a cherry reach the hybrid node
  apart and take the hybrid edges independently. Both are *planted* trees `(e, M)`: an edge of
  length `e` above the root of `M`, where the root of the network is a node of degree two.
* **One lineage through the hybrid node** (Fig 2): the forest at the root is the mixture, with the
  weights `γ`, `1 - γ`, of the forests of the two displayed trees (`forestDist_eq_displayed`), so
  that the quartet CFs are the weighted averages of theirs (`quartetCF_eq_displayed`).
* **Two lineages, of a cherry `xy` below the hybrid node** (Fig 3): they coalesce on the edge
  below the hybrid node with probability `1 - e^{-ℓ}`, and the gene tree then has the cherry `xy`
  (`cfOf_coalesced`); otherwise each takes a hybrid edge independently, with the weights
  `γ²`, `γ(1 - γ)`, `γ(1 - γ)`, `(1 - γ)²` of the four trees of `displayed₂`
  (`forestDist_eq_displayed₂`, `quartetCF_eq_displayed₂`).
* **The CFs of the displayed trees.** A quartet CF is a linear function `cfOf` of the forest at the
  root, which an edge above the root does not change. The forest of a displayed tree, sampled at
  four taxa, is that of a rooting of `Snaq.quartetTree` with suitable lengths and labels: single
  lineages do not change along their pendant edges, a leaf without lineage disappears with its
  edge, consecutive edges merge, and the children of a node may be exchanged. The two rooted shapes
  of a quartet tree, a root on the internal edge or on a pendant edge, get their CFs from
  `Snaq.quartetTree_quartetCF_all` (`cfOf_balanced`, `cfOf_pendant`), and the tactic `tree_cf`
  applies them to the displayed trees of an explicit network.
* **The CFs of an explicit network.** The tactics `displayed_cf` (Fig 2) and `displayed₂_cf`
  (Fig 3) prove a quartet CF of an explicit network term with one cycle from the CFs of its
  displayed trees. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

universe u

/- The names of the Challenge's definitions in the namespace `Snaq` hide those of `Phylogenetics`;
this module works with the latter. -/
local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side
local notation "kT" => Phylogenetics.kingmanTransition
local notation "fUnion" => Phylogenetics.forestUnion

/-! ### Reading the sides of a cycle as trees -/

section Terms

variable {X : Type u}

/-- The side `S` of a cycle with the tree `M` hanging from its hybrid node by an edge of length
`ℓ`, read from the top node of the cycle: a planted tree `(e, T)`, the tree `T` with an edge of
length `e` above its root. The hybrid edge and the edge `ℓ` merge into one edge. -/
def graft : PSide X → ℝ → PNet X → ℝ × PNet X
  | .hyb h, ℓ, M => (ℓ + h, M)
  | .node e b N S, ℓ, M => (e, .tree (graft S ℓ M).1 (graft S ℓ M).2 b N)

/-- The side `S` of a cycle with nothing at its bottom (its hybrid edge deleted), read from the top
node of the cycle: nothing, if `S` is a single hybrid edge, and otherwise a planted tree. The node
above the deleted hybrid edge has degree two; its edges merge. -/
def prune : PSide X → Option (ℝ × PNet X)
  | .hyb _ => none
  | .node e b N S =>
      match prune S with
      | none => some (b + e, N)
      | some P => some (e, .tree P.1 P.2 b N)

/-- The top node of a cycle, joining the planted tree of the side `S₁` and the side `S₂`. -/
def joinL (P : ℝ × PNet X) :
    Option (ℝ × PNet X) → ℝ × PNet X
  | none => P
  | some Q => (0, .tree P.1 P.2 Q.1 Q.2)

/-- The top node of a cycle, joining the side `S₁` and the planted tree of the side `S₂`. -/
def joinR :
    Option (ℝ × PNet X) → ℝ × PNet X → ℝ × PNet X
  | none, Q => Q
  | some P, Q => (0, .tree P.1 P.2 Q.1 Q.2)

/-- **The displayed tree** of a network with one cycle in which the lineages at the hybrid node
take the side `S₁` (`c = true`, the hybrid edge of `γ`) or the side `S₂` (`c = false`), as a
planted tree. The other hybrid edge is deleted. -/
def displayed (c : Bool) : PNet X → ℝ × PNet X
  | .leaf x => (0, .leaf x)
  | .tree ℓ₁ N₁ ℓ₂ N₂ =>
      (0, .tree ((displayed c N₁).1 + ℓ₁) (displayed c N₁).2 ((displayed c N₂).1 + ℓ₂)
        (displayed c N₂).2)
  | .cycle _ S₁ S₂ ℓ N =>
      bif c then joinL (graft S₁ ℓ N) (prune S₂) else joinR (prune S₁) (graft S₂ ℓ N)

/-- The tree of a cycle whose hybrid node is the parent of the cherry `tree a (leaf x) b (leaf y)`,
when the lineages of `x` and `y` reach the hybrid node apart, the lineage of `x` takes the side
`S₁` (`c₁ = true`) or `S₂`, and that of `y` the side `S₁` (`c₂ = true`) or `S₂`. If both take the
same side, the cherry hangs from its bottom, the edge below the hybrid node contracted; otherwise
`x` and `y` hang from the bottoms of the two sides. -/
def cherryTree (c₁ c₂ : Bool) (S₁ S₂ : PSide X) (a : ℝ) (x : X) (b : ℝ) (y : X) :
    ℝ × PNet X :=
  match c₁, c₂ with
  | true, true => joinL (graft S₁ 0 (.tree a (.leaf x) b (.leaf y))) (prune S₂)
  | true, false => joinL (graft S₁ a (.leaf x)) (some (graft S₂ b (.leaf y)))
  | false, true => joinL (graft S₁ b (.leaf y)) (some (graft S₂ a (.leaf x)))
  | false, false => joinR (prune S₁) (graft S₂ 0 (.tree a (.leaf x) b (.leaf y)))

/-- **The displayed trees of a cycle above a cherry** (Fig 3): the tree of a network with one cycle,
whose hybrid node is the parent of a cherry, in which the two lineages of the cherry take the
sides given by `c₁` and `c₂` (`cherryTree`), as a planted tree. -/
def displayed₂ (c₁ c₂ : Bool) : PNet X → ℝ × PNet X
  | .leaf x => (0, .leaf x)
  | .tree ℓ₁ N₁ ℓ₂ N₂ =>
      (0, .tree ((displayed₂ c₁ c₂ N₁).1 + ℓ₁) (displayed₂ c₁ c₂ N₁).2
        ((displayed₂ c₁ c₂ N₂).1 + ℓ₂) (displayed₂ c₁ c₂ N₂).2)
  | .cycle _ S₁ S₂ _ (.tree a (.leaf x) b (.leaf y)) => cherryTree c₁ c₂ S₁ S₂ a x b y
  | .cycle γ S₁ S₂ ℓ N => (0, .cycle γ S₁ S₂ ℓ N)

/-- The network has no cycle. -/
def NoCycle : PNet X → Prop
  | .leaf _ => True
  | .tree _ N₁ _ N₂ => NoCycle N₁ ∧ NoCycle N₂
  | .cycle .. => False

variable [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-- The network has one cycle, of inheritance `γ`, outside of which it is a tree, and at most one
of the lineages sampled by `s` lies below its hybrid node. -/
def OneCycle (s : L → X) (γ : ℝ) : PNet X → Prop
  | .leaf _ => False
  | .tree _ N₁ _ N₂ => OneCycle s γ N₁ ∧ NoCycle N₂ ∨ NoCycle N₁ ∧ OneCycle s γ N₂
  | .cycle γ' _ _ _ N => γ' = γ ∧ #(univ.filter fun l => s l ∈ N.taxa) ≤ 1

/-- The network has one cycle, of inheritance `γ`, outside of which it is a tree, and its hybrid
node is the parent, by an edge of length `ℓ`, of a cherry of the leaves `x` and `y`. -/
def OneCycle₂ (γ ℓ : ℝ) (x y : X) : PNet X → Prop
  | .leaf _ => False
  | .tree _ N₁ _ N₂ => OneCycle₂ γ ℓ x y N₁ ∧ NoCycle N₂ ∨ NoCycle N₁ ∧ OneCycle₂ γ ℓ x y N₂
  | .cycle γ' _ _ ℓ' (.tree _ (.leaf x') _ (.leaf y')) => γ' = γ ∧ ℓ' = ℓ ∧ x' = x ∧ y' = y
  | .cycle .. => False

end Terms

/-! ### The leaves of the displayed trees -/

section Leaves

variable {X : Type u} [DecidableEq X]

/-- The leaves of a planted tree, or of nothing. -/
def optLeaves : Option (ℝ × PNet X) → List X
  | none => []
  | some P => P.2.leaves

/-- Two lists with the same counts are permutations of each other. -/
macro "perm_count" : tactic => `(tactic|
  (rw [List.perm_iff_count]; intro z; simp only [List.count_append, List.count_cons,
    List.count_nil]; omega))

theorem leaves_graft (ℓ : ℝ) (M : PNet X) :
    ∀ S : PSide X, (graft S ℓ M).2.leaves.Perm (M.leaves ++ S.leaves)
  | .hyb _ => by simp [graft, Phylogenetics.Side.leaves]
  | .node e b N S => by
      have ih := List.perm_iff_count.1 (leaves_graft ℓ M S)
      simp only [graft, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves]
      rw [List.perm_iff_count]
      intro z
      have := ih z
      simp only [List.count_append] at this ⊢
      omega

theorem leaves_prune : ∀ S : PSide X, (optLeaves (prune S)).Perm S.leaves
  | .hyb _ => by simp [prune, optLeaves, Phylogenetics.Side.leaves]
  | .node e b N S => by
      have ih := List.perm_iff_count.1 (leaves_prune S)
      simp only [prune, Phylogenetics.Side.leaves]
      rw [List.perm_iff_count]
      intro z
      have := ih z
      cases h : prune S <;> simp only [h, optLeaves, Phylogenetics.Net.leaves, List.count_append,
        List.count_nil] at this ⊢ <;> omega

omit [DecidableEq X] in
theorem leaves_joinL (P : ℝ × PNet X) (O : Option (ℝ × PNet X)) :
    (joinL P O).2.leaves = P.2.leaves ++ optLeaves O := by
  cases O <;> simp [joinL, optLeaves, Phylogenetics.Net.leaves]

omit [DecidableEq X] in
theorem leaves_joinR (O : Option (ℝ × PNet X)) (Q : ℝ × PNet X) :
    (joinR O Q).2.leaves = optLeaves O ++ Q.2.leaves := by
  cases O <;> simp [joinR, optLeaves, Phylogenetics.Net.leaves]

theorem leaves_displayed (c : Bool) : ∀ N : PNet X, (displayed c N).2.leaves.Perm N.leaves
  | .leaf _ => by simp [displayed]
  | .tree ℓ₁ N₁ ℓ₂ N₂ => by
      simp only [displayed, Phylogenetics.Net.leaves]
      exact (leaves_displayed c N₁).append (leaves_displayed c N₂)
  | .cycle _ S₁ S₂ ℓ N => by
      rw [List.perm_iff_count]
      intro z
      have h₁ := List.perm_iff_count.1 (leaves_graft ℓ N S₁) z
      have h₂ := List.perm_iff_count.1 (leaves_graft ℓ N S₂) z
      have h₃ := List.perm_iff_count.1 (leaves_prune S₁) z
      have h₄ := List.perm_iff_count.1 (leaves_prune S₂) z
      cases c <;> simp only [displayed, Bool.cond_false, Bool.cond_true, leaves_joinL, leaves_joinR,
        Phylogenetics.Net.leaves, List.count_append] at h₁ h₂ h₃ h₄ ⊢ <;> omega

theorem leaves_cherryTree (c₁ c₂ : Bool) (S₁ S₂ : PSide X) (a : ℝ) (x : X) (b : ℝ)
    (y : X) :
    (cherryTree c₁ c₂ S₁ S₂ a x b y).2.leaves.Perm (S₁.leaves ++ S₂.leaves ++ [x, y]) := by
  rw [List.perm_iff_count]
  intro z
  have h₁ := List.perm_iff_count.1 (leaves_graft 0 (.tree a (.leaf x) b (.leaf y)) S₁) z
  have h₂ := List.perm_iff_count.1 (leaves_graft 0 (.tree a (.leaf x) b (.leaf y)) S₂) z
  have h₃ := List.perm_iff_count.1 (leaves_prune S₁) z
  have h₄ := List.perm_iff_count.1 (leaves_prune S₂) z
  have h₅ := List.perm_iff_count.1 (leaves_graft a (.leaf x) S₁) z
  have h₆ := List.perm_iff_count.1 (leaves_graft a (.leaf x) S₂) z
  have h₇ := List.perm_iff_count.1 (leaves_graft b (.leaf y) S₁) z
  have h₈ := List.perm_iff_count.1 (leaves_graft b (.leaf y) S₂) z
  cases c₁ <;> cases c₂ <;>
    simp only [cherryTree, leaves_joinL, leaves_joinR, optLeaves, Phylogenetics.Net.leaves,
      List.count_append, List.count_cons, List.count_nil] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⊢ <;>
    omega

theorem leaves_displayed₂ (c₁ c₂ : Bool) :
    ∀ N : PNet X, (displayed₂ c₁ c₂ N).2.leaves.Perm N.leaves
  | .leaf _ => by simp [displayed₂]
  | .tree ℓ₁ N₁ ℓ₂ N₂ => by
      simp only [displayed₂, Phylogenetics.Net.leaves]
      exact (leaves_displayed₂ c₁ c₂ N₁).append (leaves_displayed₂ c₁ c₂ N₂)
  | .cycle _ S₁ S₂ _ (.tree a (.leaf x) b (.leaf y)) => by
      simp only [displayed₂, Phylogenetics.Net.leaves]
      exact (leaves_cherryTree c₁ c₂ S₁ S₂ a x b y).trans (by simp)
  | .cycle _ _ _ _ (.leaf _) => by simp [displayed₂]
  | .cycle _ _ _ _ (.cycle ..) => by simp [displayed₂]
  | .cycle _ _ _ _ (.tree _ (.tree ..) _ _) => by simp [displayed₂]
  | .cycle _ _ _ _ (.tree _ (.cycle ..) _ _) => by simp [displayed₂]
  | .cycle _ _ _ _ (.tree _ (.leaf _) _ (.tree ..)) => by simp [displayed₂]
  | .cycle _ _ _ _ (.tree _ (.leaf _) _ (.cycle ..)) => by simp [displayed₂]

end Leaves

/-! ### The forests at the top of the displayed trees -/

section Dist

variable {X : Type u} [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L] (s : L → X)

/-- The distribution of the forest at the top of the edge above the root of a planted tree. -/
def pdist (P : ℝ × PNet X) : Finset (Finset L) → ℝ :=
  P.2.forestDist s ᵥ* kT P.1

/-- The same for a planted tree or nothing (the empty forest). -/
def pdistOpt : Option (ℝ × PNet X) → Finset (Finset L) → ℝ
  | none => Pi.single ∅ 1
  | some P => pdist s P

theorem pdistOpt_some (P : ℝ × PNet X) : pdistOpt s (some P) = pdist s P := rfl

/-- The kernel of a side: the forest arriving at the top node of the cycle, from the forest taking
the hybrid edge at its bottom. -/
def sideKernel (S : PSide X) : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  Matrix.of fun F => S.forestDist s F

theorem sideKernel_hyb (h : ℝ) :
    sideKernel s (Phylogenetics.Side.hyb h : PSide X) = kT h := by
  ext F G
  rfl

theorem vecMul_sideKernel_node (μ : Finset (Finset L) → ℝ) (e b : ℝ) (N : PNet X)
    (S : PSide X) :
    μ ᵥ* sideKernel s (.node e b N S) =
      fUnion (μ ᵥ* sideKernel s S) (N.forestDist s ᵥ* kT b) ᵥ*
        kT e := by
  have h : sideKernel s (.node e b N S) =
      sideKernel s S * (unionKernel (N.forestDist s ᵥ* kT b) *
        kT e) := by
    ext F G
    simp only [sideKernel, Matrix.of_apply, Phylogenetics.Side.forestDist, forestUnion_eq_vecMul, vecMul_vecMul]
    rfl
  rw [h, forestUnion_eq_vecMul, vecMul_vecMul, vecMul_vecMul]

theorem single_vecMul_sideKernel (F : Finset (Finset L)) (S : PSide X) :
    Pi.single F 1 ᵥ* sideKernel s S = S.forestDist s F := by
  rw [single_one_vecMul]
  rfl

/-- **A side with a tree at its bottom.** The forest at the top of the side `S`, when the forest
of `M` arrives at the hybrid node by the edge `ℓ`, is that of the planted tree `graft S ℓ M`. -/
theorem vecMul_sideKernel_graft (ℓ : ℝ) (M : PNet X) :
    ∀ S : PSide X,
      M.forestDist s ᵥ* kT ℓ ᵥ* sideKernel s S = pdist s (graft S ℓ M)
  | .hyb h => by
      rw [sideKernel_hyb, kingmanTransition_add_vecMul]
      rfl
  | .node e b N S => by
      rw [vecMul_sideKernel_node, vecMul_sideKernel_graft ℓ M S]
      rfl

omit [DecidableEq X] in
theorem kingmanTransition_empty (t : ℝ) :
    kT t (∅ : Finset (Finset L)) = Pi.single ∅ 1 := by
  funext G
  rw [kingmanTransition_of_card_roots_le_one isForest_empty (by simp) t G, Pi.single_apply]

theorem single_empty_vecMul (t : ℝ) :
    Pi.single (∅ : Finset (Finset L)) 1 ᵥ* kT t = Pi.single ∅ 1 := by
  rw [single_one_vecMul, row_apply', kingmanTransition_empty]

theorem forestUnion_single_empty_left (μ : Finset (Finset L) → ℝ) :
    fUnion (Pi.single ∅ 1) μ = μ := by
  rw [forestUnion_comm, forestUnion_single_empty]

/-- **A side with nothing at its bottom.** The forest at the top of the side `S`, when no lineage
takes its hybrid edge, is that of `prune S`. -/
theorem forestDist_empty_eq_prune :
    ∀ S : PSide X, S.forestDist s ∅ = pdistOpt s (prune S)
  | .hyb h => kingmanTransition_empty h
  | .node e b N S => by
      have ih := forestDist_empty_eq_prune S
      simp only [Phylogenetics.Side.forestDist, prune]
      rw [ih]
      cases prune S with
      | none =>
          simp only [pdistOpt, pdist, forestUnion_single_empty_left, kingmanTransition_add_vecMul]
      | some P => rfl

theorem pdist_joinL (P : ℝ × PNet X) :
    ∀ O, pdist s (joinL P O) = fUnion (pdist s P) (pdistOpt s O)
  | none => (forestUnion_single_empty _).symm
  | some Q => by
      simp only [joinL, pdist, pdistOpt, kingmanTransition_zero, vecMul_one, Phylogenetics.Net.forestDist]

theorem pdist_joinR (Q : ℝ × PNet X) :
    ∀ O, pdist s (joinR O Q) = fUnion (pdistOpt s O) (pdist s Q)
  | none => (forestUnion_single_empty_left _).symm
  | some P => by
      simp only [joinR, pdist, pdistOpt, kingmanTransition_zero, vecMul_one, Phylogenetics.Net.forestDist]

theorem pdist_tree (ℓ₁ ℓ₂ e₁ e₂ : ℝ) (M₁ M₂ : PNet X) :
    pdist s (0, .tree (e₁ + ℓ₁) M₁ (e₂ + ℓ₂) M₂) =
      fUnion (pdist s (e₁, M₁) ᵥ* kT ℓ₁)
        (pdist s (e₂, M₂) ᵥ* kT ℓ₂) := by
  simp only [pdist, kingmanTransition_zero, vecMul_one, Phylogenetics.Net.forestDist,
    kingmanTransition_add_vecMul]

theorem pdist_displayed_noCycle (c : Bool) :
    ∀ N : PNet X, NoCycle N → pdist s (displayed c N) = N.forestDist s
  | .leaf _, _ => by simp only [displayed, pdist, kingmanTransition_zero, vecMul_one]
  | .tree ℓ₁ N₁ ℓ₂ N₂, ⟨h₁, h₂⟩ => by
      simp only [displayed]
      rw [pdist_tree, pdist_displayed_noCycle c N₁ h₁, pdist_displayed_noCycle c N₂ h₂]
      rfl

theorem pdist_displayed₂_noCycle (c₁ c₂ : Bool) :
    ∀ N : PNet X, NoCycle N → pdist s (displayed₂ c₁ c₂ N) = N.forestDist s
  | .leaf _, _ => by simp only [displayed₂, pdist, kingmanTransition_zero, vecMul_one]
  | .tree ℓ₁ N₁ ℓ₂ N₂, ⟨h₁, h₂⟩ => by
      simp only [displayed₂]
      rw [pdist_tree, pdist_displayed₂_noCycle c₁ c₂ N₁ h₁, pdist_displayed₂_noCycle c₁ c₂ N₂ h₂]
      rfl

/-- **One lineage through the hybrid node.** If at most one of the sampled lineages lies below the
hybrid node of a cycle, the forest at the top of the cycle is the mixture of the forests of the
two displayed trees, with the weights `γ` and `1 - γ`. -/
theorem forestDist_cycle_eq_displayed (γ ℓ : ℝ) (S₁ S₂ : PSide X)
    (N : PNet X) (h : #(univ.filter fun l => s l ∈ N.taxa) ≤ 1) :
    (Phylogenetics.Net.cycle γ S₁ S₂ ℓ N).forestDist s =
      γ • pdist s (displayed true (.cycle γ S₁ S₂ ℓ N)) +
        (1 - γ) • pdist s (displayed false (.cycle γ S₁ S₂ ℓ N)) := by
  set E := N.sampledForest s with hE
  have hNE : N.forestDist s = Pi.single E 1 := Net.forestDist_of_card_le_one N s h
  have hroots : #(Phylogenetics.roots E) ≤ 1 :=
    (card_le_card (roots_subset _)).trans (card_image_le.trans h)
  have hkT : N.forestDist s ᵥ* kT ℓ = Pi.single E 1 := by
    rw [hNE]
    exact single_vecMul_kingmanTransition (isGoodForest_singletons _).1 hroots ℓ
  have hE' : E = ∅ ∨ ∃ l, E = {{l}} := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
    · left
      rw [hE, Phylogenetics.Net.sampledForest, card_eq_zero.1 h0, image_empty]
    · right
      obtain ⟨l, hl⟩ := card_eq_one.1 h1
      exact ⟨l, by rw [hE, Phylogenetics.Net.sampledForest, hl, image_singleton]⟩
  rw [Net.forestDist_cycle_of_single s γ ℓ S₁ S₂ N E hE' hkT]
  simp only [displayed, Bool.cond_true, Bool.cond_false, pdist_joinL, pdist_joinR,
    ← forestDist_empty_eq_prune, ← vecMul_sideKernel_graft, hkT, single_vecMul_sideKernel]

/-- **The forest at the root is a mixture over the displayed trees** (main text, Fig 2): for a
network with one cycle, at most one of whose sampled lineages lies below the hybrid node, the
forest at the root is the mixture, with the weights `γ` and `1 - γ`, of the forests of the trees
displayed when that lineage takes the one or the other hybrid edge. -/
theorem forestDist_eq_displayed (γ : ℝ) :
    ∀ N : PNet X, OneCycle s γ N →
      N.forestDist s = γ • pdist s (displayed true N) + (1 - γ) • pdist s (displayed false N)
  | .leaf _, h => h.elim
  | .tree ℓ₁ N₁ ℓ₂ N₂, h => by
      simp only [displayed]
      rw [pdist_tree, pdist_tree]
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [pdist_displayed_noCycle s true N₂ h₂, pdist_displayed_noCycle s false N₂ h₂,
          Phylogenetics.Net.forestDist, forestDist_eq_displayed γ N₁ h₁]
        simp only [add_vecMul, smul_vecMul, forestUnion_add_left, forestUnion_smul_left]
      · rw [pdist_displayed_noCycle s true N₁ h₁, pdist_displayed_noCycle s false N₁ h₁,
          Phylogenetics.Net.forestDist, forestDist_eq_displayed γ N₂ h₂]
        simp only [add_vecMul, smul_vecMul, forestUnion_comm (N₁.forestDist s ᵥ* _),
          forestUnion_add_left, forestUnion_smul_left]
  | .cycle γ' S₁ S₂ ℓ N, ⟨hγ, h⟩ => by
      subst hγ
      exact forestDist_cycle_eq_displayed s γ' ℓ S₁ S₂ N h

end Dist

/-! ### Two lineages through the hybrid node -/

section Two

variable {X : Type u} [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L] (s : L → X)

/-- The forests at the leaves once the lineages sampled from `x` and from `y` have coalesced: the
leaf `x` holds the two lineages and their common cluster, the leaf `y` nothing, the other leaves
their sampled lineages. -/
def coalForest (x y z : X) : Finset (Finset L) :=
  if z = x then
    insert (univ.filter fun l => s l = x ∨ s l = y)
      (Phylogenetics.sampledAt s x ∪ Phylogenetics.sampledAt s y)
  else if z = y then ∅ else Phylogenetics.sampledAt s z

/-- The inputs at the leaves of `coalForest`. -/
def coalInput (x y z : X) : Finset (Finset L) → ℝ :=
  Pi.single (coalForest s x y z) 1

/-- The mixture of the four trees of `displayed₂`, with the weights of independent inheritance. -/
def mix₂ (γ : ℝ) (N : PNet X) : Finset (Finset L) → ℝ :=
  γ ^ 2 • pdist s (displayed₂ true true N) + (γ * (1 - γ)) • pdist s (displayed₂ true false N) +
    (γ * (1 - γ)) • pdist s (displayed₂ false true N) +
      (1 - γ) ^ 2 • pdist s (displayed₂ false false N)

theorem forestDistOf_coalInput (x y : X) (N : PNet X) (hx : x ∉ N.leaves) (hy : y ∉ N.leaves) :
    N.forestDistOf (coalInput s x y) = N.forestDist s := by
  rw [Net.forestDist_eq]
  refine Net.forestDistOf_congr N fun z hz => ?_
  have h₁ : z ≠ x := fun h => hx (h ▸ hz)
  have h₂ : z ≠ y := fun h => hy (h ▸ hz)
  simp only [coalInput, coalForest, h₁, h₂, ite_false, sampledInput]

theorem sideForestDistOf_coalInput (x y : X) (S : PSide X) (hx : x ∉ S.leaves)
    (hy : y ∉ S.leaves) :
    S.forestDistOf (coalInput s x y) = S.forestDist s := by
  rw [Side.forestDist_eq]
  refine Side.forestDistOf_congr S fun z hz => ?_
  have h₁ : z ≠ x := fun h => hx (h ▸ hz)
  have h₂ : z ≠ y := fun h => hy (h ▸ hz)
  simp only [coalInput, coalForest, h₁, h₂, ite_false, sampledInput]

theorem filter_eq_of_sampledAt {x : X} {l : L} (h : Phylogenetics.sampledAt s x = {{l}}) :
    univ.filter (fun l' => s l' = x) = {l} := by
  have := congrArg lineages h
  rwa [Phylogenetics.sampledAt, lineages_image_singleton, lineages_singleton] at this

omit [Fintype L] in
theorem isGoodForest_pair {lx ly : L} :
    IsGoodForest ({{lx}} ∪ {{ly}} : Finset (Finset L)) := by
  have := isGoodForest_singletons ({lx, ly} : Finset L)
  rwa [image_insert, image_singleton, insert_eq] at this

theorem roots_pair {lx ly : L} (hxy : lx ≠ ly) :
    Phylogenetics.roots ({{lx}} ∪ {{ly}} : Finset (Finset L)) = {{lx}, {ly}} := by
  ext A
  simp only [mem_roots, mem_union, mem_singleton, mem_insert]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun B hB hAB' => ?_⟩
      rcases hB with rfl | rfl
      · rfl
      · exact absurd (singleton_subset_singleton.1 hAB') hxy
    · refine ⟨Or.inr rfl, fun B hB hAB' => ?_⟩
      rcases hB with rfl | rfl
      · exact absurd (singleton_subset_singleton.1 hAB') (Ne.symm hxy)
      · rfl

/-- The forest of two lineages after their coalescence. -/
theorem isGoodForest_pair_merge {lx ly : L} (hxy : lx ≠ ly) :
    IsGoodForest (insert ({lx} ∪ {ly}) ({{lx}} ∪ {{ly}} : Finset (Finset L))) :=
  isGoodForest_pair.merge (by rw [roots_pair hxy]; simp) (by rw [roots_pair hxy]; simp)
    (fun h => hxy (singleton_injective h))

omit [Fintype L] in
theorem single_singleton_vecMul (l : L) (t : ℝ) [Fintype L] :
    Pi.single ({{l}} : Finset (Finset L)) 1 ᵥ* kT t = Pi.single {{l}} 1 := by
  refine single_vecMul_kingmanTransition ?_ ?_ t
  · simpa using (isGoodForest_singletons ({l} : Finset L)).1
  · exact (card_le_card (roots_subset _)).trans (by simp)

/-- **Two lineages through the hybrid node**, at a cycle whose hybrid node is the parent of a
cherry of `x` and `y`, from each of which one lineage is sampled. The two lineages coalesce on the
edge `ℓ` below the hybrid node with probability `1 - e^{-ℓ}`, and their common lineage takes one
of the hybrid edges; otherwise each takes a hybrid edge independently. -/
theorem forestDist_cycle_eq_displayed₂ (γ ℓ a b : ℝ) (S₁ S₂ : PSide X) (x y : X) {lx ly : L}
    (hx : Phylogenetics.sampledAt s x = {{lx}}) (hy : Phylogenetics.sampledAt s y = {{ly}})
    (hxy : lx ≠ ly) (hS₁ : x ∉ S₁.leaves ∧ y ∉ S₁.leaves) (hS₂ : x ∉ S₂.leaves ∧ y ∉ S₂.leaves) :
    (Phylogenetics.Net.cycle γ S₁ S₂ ℓ (.tree a (.leaf x) b (.leaf y))).forestDist s =
      (1 - Real.exp (-ℓ)) • (Phylogenetics.Net.cycle γ S₁ S₂ ℓ
          (.tree a (.leaf x) b (.leaf y))).forestDistOf (coalInput s x y) +
        Real.exp (-ℓ) • mix₂ s γ (.cycle γ S₁ S₂ ℓ (.tree a (.leaf x) b (.leaf y))) := by
  have hx' : x ≠ y := by
    rintro rfl
    rw [hx] at hy
    exact hxy (singleton_injective (singleton_injective hy))
  have hAB : ({lx} : Finset L) ≠ {ly} := fun h => hxy (singleton_injective h)
  set F₂ : Finset (Finset L) := {{lx}} ∪ {{ly}} with hF₂
  have hgood₂ : IsGoodForest F₂ := isGoodForest_pair
  have hroots₂ : Phylogenetics.roots F₂ = {{lx}, {ly}} := roots_pair hxy
  have hbelow₂ : Phylogenetics.forestBelow F₂ {{lx}, {ly}} = F₂ := by
    ext B
    simp only [Phylogenetics.forestBelow, mem_filter, hF₂, mem_union, mem_singleton, mem_insert]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, {lx}, Or.inl rfl, subset_rfl⟩
      · exact ⟨Or.inr rfl, {ly}, Or.inr rfl, subset_rfl⟩
  have hbelowx : Phylogenetics.forestBelow F₂ {{lx}} = {{lx}} := by
    ext B
    simp only [Phylogenetics.forestBelow, mem_filter, hF₂, mem_union, mem_singleton,
      exists_eq_left]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd (singleton_subset_singleton.1 h) (Ne.symm hxy)
    · rintro rfl
      exact ⟨Or.inl rfl, subset_rfl⟩
  have hbelowy : Phylogenetics.forestBelow F₂ {{ly}} = {{ly}} := by
    ext B
    simp only [Phylogenetics.forestBelow, mem_filter, hF₂, mem_union, mem_singleton,
      exists_eq_left]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact absurd (singleton_subset_singleton.1 h) hxy
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, subset_rfl⟩
  have hcherry : (Phylogenetics.Net.tree a (.leaf x) b (.leaf y)).forestDist s =
      Pi.single F₂ 1 := by
    rw [External.AllmanDegnanRhodes2011.forestDist_tree,
      External.AllmanDegnanRhodes2011.forestDist_leaf,
      External.AllmanDegnanRhodes2011.forestDist_leaf, hx, hy, single_singleton_vecMul,
      single_singleton_vecMul, forestUnion_single_single]
  -- the coalesced forest
  set Fc : Finset (Finset L) := insert ({lx} ∪ {ly}) F₂ with hFc
  have hmem₂ : ∀ A ∈ Phylogenetics.roots F₂, A = {lx} ∨ A = {ly} := by
    intro A hA
    rw [hroots₂] at hA
    simpa using hA
  have hgoodc : IsGoodForest Fc := isGoodForest_pair_merge hxy
  have hrootsc : #(Phylogenetics.roots Fc) = 1 := by
    have := hgood₂.1.card_roots_merge (A := {lx}) (B := {ly}) (by rw [hroots₂]; simp)
      (by rw [hroots₂]; simp) hAB
    rw [hroots₂, card_pair hAB, ← hFc] at this
    omega
  have hbelowc : Phylogenetics.forestBelow Fc (Phylogenetics.roots Fc) = Fc := by
    rw [roots_eq_singleton_lineages hrootsc]
    ext B
    simp only [Phylogenetics.forestBelow, mem_filter, mem_singleton, exists_eq_left,
      and_iff_left_iff_imp]
    intro hB
    exact Finset.le_sup (f := id) hB
  have hcx : coalForest s x y x = Fc := by
    simp only [coalForest, ite_true, hx, hy, hFc, hF₂, filter_or, filter_eq_of_sampledAt s hx,
      filter_eq_of_sampledAt s hy]
  have hcy : coalForest s x y y = ∅ := by
    simp only [coalForest, Ne.symm hx', ite_false, ite_true]
  have hcoal : (Phylogenetics.Net.cycle γ S₁ S₂ ℓ
      (.tree a (.leaf x) b (.leaf y))).forestDistOf (coalInput s x y) =
      External.AllmanDegnanRhodes2011.hybStep s γ S₁ S₂ Fc := by
    have hc : (Phylogenetics.Net.tree a (.leaf x) b (.leaf y)).forestDistOf (coalInput s x y) ᵥ*
        kT ℓ = Pi.single Fc 1 := by
      simp only [Net.forestDistOf, coalInput, hcx, hcy, single_empty_vecMul,
        forestUnion_single_empty]
      rw [single_vecMul_kingmanTransition hgoodc.1 hrootsc.le,
        single_vecMul_kingmanTransition hgoodc.1 hrootsc.le]
    rw [← External.AllmanDegnanRhodes2011.cycleStep_single, ← hc]
    ext G
    simp only [Net.forestDistOf, External.AllmanDegnanRhodes2011.cycleStep,
      External.AllmanDegnanRhodes2011.hybStep, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      sideForestDistOf_coalInput s x y S₁ hS₁.1 hS₁.2, sideForestDistOf_coalInput s x y S₂ hS₂.1 hS₂.2]
  -- the sides with a forest at their bottom
  have g₂ : ∀ S : PSide X,
      S.forestDist s F₂ = pdist s (graft S 0 (.tree a (.leaf x) b (.leaf y))) := fun S => by
    rw [← vecMul_sideKernel_graft, hcherry, kingmanTransition_zero, vecMul_one,
      single_vecMul_sideKernel]
  have gx : ∀ S : PSide X, S.forestDist s {{lx}} = pdist s (graft S a (.leaf x)) := fun S => by
    rw [← vecMul_sideKernel_graft, External.AllmanDegnanRhodes2011.forestDist_leaf, hx,
      single_singleton_vecMul, single_vecMul_sideKernel]
  have gy : ∀ S : PSide X, S.forestDist s {{ly}} = pdist s (graft S b (.leaf y)) := fun S => by
    rw [← vecMul_sideKernel_graft, External.AllmanDegnanRhodes2011.forestDist_leaf, hy,
      single_singleton_vecMul, single_vecMul_sideKernel]
  have hkT := single_vecMul_kingmanTransition_two hgood₂.1 hAB hroots₂ ℓ
  rw [External.AllmanDegnanRhodes2011.forestDist_cycle, hcherry, hkT,
    External.AllmanDegnanRhodes2011.cycleStep_add, External.AllmanDegnanRhodes2011.cycleStep_smul,
    External.AllmanDegnanRhodes2011.cycleStep_smul, External.AllmanDegnanRhodes2011.cycleStep_single,
    External.AllmanDegnanRhodes2011.cycleStep_single,
    External.AllmanDegnanRhodes2011.hybStep_two s γ S₁ S₂ hAB hroots₂ hbelow₂, hcoal, ← hFc]
  simp only [mix₂, displayed₂, cherryTree, pdist_joinL, pdist_joinR, pdistOpt_some,
    ← forestDist_empty_eq_prune, ← g₂, ← gx, ← gy, hbelowx, hbelowy]
  rw [add_comm]

omit [DecidableEq X] in
theorem mem_leaves_of_oneCycle₂ {γ ℓ : ℝ} {x y : X} :
    ∀ N : PNet X, OneCycle₂ γ ℓ x y N → x ∈ N.leaves ∧ y ∈ N.leaves
  | .leaf _, h => h.elim
  | .tree _ N₁ _ N₂, h => by
      simp only [Phylogenetics.Net.leaves, List.mem_append]
      rcases h with ⟨h₁, -⟩ | ⟨-, h₂⟩
      · exact ⟨Or.inl (mem_leaves_of_oneCycle₂ N₁ h₁).1, Or.inl (mem_leaves_of_oneCycle₂ N₁ h₁).2⟩
      · exact ⟨Or.inr (mem_leaves_of_oneCycle₂ N₂ h₂).1, Or.inr (mem_leaves_of_oneCycle₂ N₂ h₂).2⟩
  | .cycle _ _ _ _ (.tree _ (.leaf _) _ (.leaf _)), ⟨_, _, rfl, rfl⟩ => by
      simp [Phylogenetics.Net.leaves]
  | .cycle _ _ _ _ (.leaf _), h => h.elim
  | .cycle _ _ _ _ (.cycle ..), h => h.elim
  | .cycle _ _ _ _ (.tree _ (.tree ..) _ _), h => h.elim
  | .cycle _ _ _ _ (.tree _ (.cycle ..) _ _), h => h.elim
  | .cycle _ _ _ _ (.tree _ (.leaf _) _ (.tree ..)), h => h.elim
  | .cycle _ _ _ _ (.tree _ (.leaf _) _ (.cycle ..)), h => h.elim

theorem mix₂_tree_left (γ ℓ₁ ℓ₂ : ℝ) (N₁ N₂ : PNet X) (h₂ : NoCycle N₂) :
    mix₂ s γ (.tree ℓ₁ N₁ ℓ₂ N₂) =
      fUnion (mix₂ s γ N₁ ᵥ* kT ℓ₁) (N₂.forestDist s ᵥ* kT ℓ₂) := by
  simp only [mix₂, displayed₂, pdist_tree, pdist_displayed₂_noCycle s _ _ N₂ h₂, add_vecMul,
    smul_vecMul, forestUnion_add_left, forestUnion_smul_left]

theorem mix₂_tree_right (γ ℓ₁ ℓ₂ : ℝ) (N₁ N₂ : PNet X) (h₁ : NoCycle N₁) :
    mix₂ s γ (.tree ℓ₁ N₁ ℓ₂ N₂) =
      fUnion (N₁.forestDist s ᵥ* kT ℓ₁) (mix₂ s γ N₂ ᵥ* kT ℓ₂) := by
  simp only [mix₂, displayed₂, pdist_tree, pdist_displayed₂_noCycle s _ _ N₁ h₁, add_vecMul,
    smul_vecMul, forestUnion_comm (N₁.forestDist s ᵥ* _), forestUnion_add_left,
    forestUnion_smul_left]

/-- **The forest at the root, from two lineages through the hybrid node** (main text, Fig 3): for a
network with one cycle whose hybrid node is the parent of a cherry of `x` and `y`, from each of
which one lineage is sampled, the forest at the root is, with probability `1 - e^{-ℓ}`, that of
the network in which the two lineages have coalesced below the hybrid node, and otherwise the
mixture of the forests of the four trees of `displayed₂`. -/
theorem forestDist_eq_displayed₂ (γ ℓ : ℝ) (x y : X) {lx ly : L}
    (hx : Phylogenetics.sampledAt s x = {{lx}}) (hy : Phylogenetics.sampledAt s y = {{ly}})
    (hxy : lx ≠ ly) :
    ∀ N : PNet X, N.leaves.Nodup → OneCycle₂ γ ℓ x y N →
      N.forestDist s =
        (1 - Real.exp (-ℓ)) • N.forestDistOf (coalInput s x y) + Real.exp (-ℓ) • mix₂ s γ N
  | .leaf _, _, h => h.elim
  | .tree ℓ₁ N₁ ℓ₂ N₂, hN, h => by
      simp only [Phylogenetics.Net.leaves] at hN
      have hd := List.disjoint_of_nodup_append hN
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain ⟨hx₁, hy₁⟩ := mem_leaves_of_oneCycle₂ N₁ h₁
        rw [mix₂_tree_left s γ ℓ₁ ℓ₂ N₁ N₂ h₂, Phylogenetics.Net.forestDist,
          forestDist_eq_displayed₂ γ ℓ x y hx hy hxy N₁ (List.Nodup.of_append_left hN) h₁]
        simp only [Net.forestDistOf, forestDistOf_coalInput s x y N₂ (fun h => hd hx₁ h)
          (fun h => hd hy₁ h), add_vecMul, smul_vecMul, forestUnion_add_left,
          forestUnion_smul_left]
      · obtain ⟨hx₂, hy₂⟩ := mem_leaves_of_oneCycle₂ N₂ h₂
        rw [mix₂_tree_right s γ ℓ₁ ℓ₂ N₁ N₂ h₁, Phylogenetics.Net.forestDist,
          forestDist_eq_displayed₂ γ ℓ x y hx hy hxy N₂ (List.Nodup.of_append_right hN) h₂]
        simp only [Net.forestDistOf, forestDistOf_coalInput s x y N₁ (fun h => hd h hx₂)
          (fun h => hd h hy₂), add_vecMul, smul_vecMul, forestUnion_comm (N₁.forestDist s ᵥ* _),
          forestUnion_add_left, forestUnion_smul_left]
  | .cycle γ' S₁ S₂ ℓ' (.tree a (.leaf x') b (.leaf y')), hN, ⟨hγ, hℓ, hx', hy'⟩ => by
      subst hγ hℓ hx' hy'
      simp only [Phylogenetics.Net.leaves, List.append_assoc, List.nodup_append, List.mem_append,
        List.mem_cons, List.mem_nil_iff, or_false] at hN
      refine forestDist_cycle_eq_displayed₂ s γ' ℓ' a b S₁ S₂ x' y' hx hy hxy ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · exact fun h => hN.2.2 x' h x' (Or.inr (Or.inl rfl)) rfl
      · exact fun h => hN.2.2 y' h y' (Or.inr (Or.inr rfl)) rfl
      · exact fun h => hN.2.1.2.2 x' h x' (Or.inl rfl) rfl
      · exact fun h => hN.2.1.2.2 y' h y' (Or.inr rfl) rfl
  | .cycle _ _ _ _ (.leaf _), _, h => h.elim
  | .cycle _ _ _ _ (.cycle ..), _, h => h.elim
  | .cycle _ _ _ _ (.tree _ (.tree ..) _ _), _, h => h.elim
  | .cycle _ _ _ _ (.tree _ (.cycle ..) _ _), _, h => h.elim
  | .cycle _ _ _ _ (.tree _ (.leaf _) _ (.tree ..)), _, h => h.elim
  | .cycle _ _ _ _ (.tree _ (.leaf _) _ (.cycle ..)), _, h => h.elim

end Two

/-! ### Quartet CFs from the forest at the root -/

section CF

variable {X : Type u} [DecidableEq X]

/-- The quartet CF of the split `{0, 1} | {2, 3}` of four sampled lineages as a function of the
distribution `μ` of the forest at the root: the probability of the split in the gene tree, once the
forest has entered the population above the root (`Phylogenetics.Net.quartetCF`). -/
def cfOf (μ : Finset (Finset (Fin 4)) → ℝ) : ℝ :=
  ∑ G, if ({0, 1} : Finset (Fin 4)) ∈ Phylogenetics.unroot G then
    (μ ᵥ* Phylogenetics.kingmanAbsorption) G else 0

theorem quartetCF_eq_cfOf (N : PNet X) (a b c e : X) :
    N.quartetCF a b c e = cfOf (N.forestDist ![a, b, c, e]) := rfl

theorem cfOf_add (μ ν : Finset (Finset (Fin 4)) → ℝ) : cfOf (μ + ν) = cfOf μ + cfOf ν := by
  simp only [cfOf, add_vecMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun G _ => ?_
  split_ifs <;> simp

theorem cfOf_smul (c : ℝ) (μ : Finset (Finset (Fin 4)) → ℝ) : cfOf (c • μ) = c * cfOf μ := by
  simp only [cfOf, smul_vecMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ => ?_
  split_ifs <;> simp

/-- An edge above the root does not change the quartet CFs: its lineages enter the population
above the root anyway. -/
theorem cfOf_vecMul_kT {μ : Finset (Finset (Fin 4)) → ℝ} (hμ : ∀ F, μ F ≠ 0 → IsForest F)
    (t : ℝ) : cfOf (μ ᵥ* kT t) = cfOf μ := by
  have h : μ ᵥ* kT t ᵥ* Phylogenetics.kingmanAbsorption =
      μ ᵥ* Phylogenetics.kingmanAbsorption := by
    ext G
    simp only [vecMul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : μ F = 0
    · simp [hF]
    · simp only [mul_assoc, ← Finset.mul_sum]
      rw [kingmanTransition_mul_kingmanAbsorption (hμ F hF) t G]
  unfold cfOf
  rw [h]

theorem forestDist_isGoodForest {L : Type*} [Fintype L] [DecidableEq L] (N : PNet X)
    (hN : N.leaves.Nodup) (s : L → X) {G : Finset (Finset L)} (hG : N.forestDist s G ≠ 0) :
    IsGoodForest G ∧ lineages G = N.leaves.toFinset.biUnion fun x => univ.filter fun l => s l = x := by
  rw [Net.forestDist_eq] at hG
  obtain ⟨h₁, -, h₃⟩ := Net.forestDistOf_single_support N hN (Phylogenetics.sampledAt s)
    (fun x _ => isGoodForest_singletons _) (fun x _ y _ hxy => by
      rw [Phylogenetics.sampledAt, Phylogenetics.sampledAt, lineages_image_singleton,
        lineages_image_singleton]
      exact disjoint_filter.2 fun l _ h₁ h₂ => hxy (h₁.symm.trans h₂)) hG
  refine ⟨h₁, ?_⟩
  rw [h₃]
  simp only [Phylogenetics.sampledAt, lineages_image_singleton]

/-- The quartet CFs of a planted tree are those of its tree. -/
theorem cfOf_pdist (P : ℝ × PNet X) (hP : P.2.leaves.Nodup) (a b c e : X) :
    cfOf (pdist ![a, b, c, e] P) = P.2.quartetCF a b c e := by
  rw [pdist, cfOf_vecMul_kT (fun F hF => (forestDist_isGoodForest P.2 hP _ hF).1.1)]
  rfl

/-- **The quartet CFs of a network with one cycle, from its displayed trees** (main text, Fig 2):
if at most one of the four sampled lineages lies below the hybrid node, each quartet CF is the
weighted average, with the weights `γ` and `1 - γ`, of the quartet CFs of the two displayed
trees. -/
theorem quartetCF_eq_displayed {N : PNet X} {a b c e : X} (γ : ℝ) (hN : N.leaves.Nodup)
    (h : OneCycle ![a, b, c, e] γ N) :
    N.quartetCF a b c e = γ * (displayed true N).2.quartetCF a b c e +
      (1 - γ) * (displayed false N).2.quartetCF a b c e := by
  rw [quartetCF_eq_cfOf, forestDist_eq_displayed _ γ N h, cfOf_add, cfOf_smul, cfOf_smul,
    cfOf_pdist _ ((leaves_displayed true N).nodup_iff.2 hN),
    cfOf_pdist _ ((leaves_displayed false N).nodup_iff.2 hN)]

/-- A cluster of two of the lineages `0, 1, 2, 3` other than `{0, 1}` and `{2, 3}` meets both. -/
theorem cross_pair : ∀ C D : Finset (Fin 4), #C = 2 → C ≠ {0, 1} → C ≠ {2, 3} →
    (D = {0, 1} ∨ D = {2, 3}) → ¬(C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) := by
  decide

/-- **A gene tree with a cherry** (main text, Fig 3). If the forest at the root has the cluster `C`
of two lineages, the gene tree has it: the quartet CF of `{0, 1} | {2, 3}` is `1` if `C` is
`{0, 1}` or `{2, 3}`, and `0` otherwise. -/
theorem cfOf_coalesced {μ : Finset (Finset (Fin 4)) → ℝ} {C : Finset (Fin 4)} (hC : #C = 2)
    (hsupp : ∀ G, μ G ≠ 0 → IsGoodForest G ∧ C ∈ G ∧ lineages G = univ)
    (hsum : ∑ G, μ G = 1) :
    cfOf μ = if C = {0, 1} ∨ C = {2, 3} then 1 else 0 := by
  set v : ℝ := if C = {0, 1} ∨ C = {2, 3} then 1 else 0 with hv
  have hscore : ∀ G', IsGoodForest G' → C ∈ G' → quartetScore G' = v := by
    intro G' hG' hCG'
    by_cases h₀ : C = {0, 1}
    · subst h₀
      simp [v, quartetScore, hCG']
    by_cases h₁ : C = {2, 3}
    · subst h₁
      simp [v, quartetScore, hCG']
    have hn₀ : ({0, 1} : Finset (Fin 4)) ∉ G' := fun h =>
      cross_pair C {0, 1} hC h₀ h₁ (Or.inl rfl) (hG'.1.2 C hCG' _ h)
    have hn₁ : ({2, 3} : Finset (Fin 4)) ∉ G' := fun h =>
      cross_pair C {2, 3} hC h₀ h₁ (Or.inr rfl) (hG'.1.2 C hCG' _ h)
    simp only [quartetScore, hn₀, hn₁, or_self, ite_false, v, h₀, h₁]
    rw [ite_eq_left_iff.2 fun h => absurd ⟨C, hCG', hC⟩ h]
  have hrow : ∀ G, μ G ≠ 0 → ∑ G', (if ({0, 1} : Finset (Fin 4)) ∈ Phylogenetics.unroot G' then
      Phylogenetics.kingmanAbsorption G G' else 0) = v := by
    intro G hG
    obtain ⟨hGg, hCG, hGl⟩ := hsupp G hG
    calc ∑ G', (if ({0, 1} : Finset (Fin 4)) ∈ Phylogenetics.unroot G' then
          Phylogenetics.kingmanAbsorption G G' else 0) =
          ∑ G', Phylogenetics.kingmanAbsorption G G' * v := by
          refine Finset.sum_congr rfl fun G' _ => ?_
          by_cases hG' : Phylogenetics.kingmanAbsorption G G' = 0
          · simp [hG']
          obtain ⟨hG'g, hGG', hG'l, hroot⟩ := kingmanAbsorption_support_good hGg hG'
          have huniv : (univ : Finset (Fin 4)) ∈ G' := by
            have := lineages_mem_of_card_roots_eq_one (hroot ⟨C, hCG⟩)
            rwa [hG'l, hGl] at this
          rw [← hscore G' hG'g (hGG' hCG), quartetScore_eq_of_univ_mem hG'g huniv]
          split_ifs <;> simp
      _ = v := by rw [← Finset.sum_mul, kingmanAbsorption_sum hGg.1, one_mul]
  have hswap : ∀ G', (if ({0, 1} : Finset (Fin 4)) ∈ Phylogenetics.unroot G' then
      (μ ᵥ* Phylogenetics.kingmanAbsorption) G' else 0) =
        ∑ G, μ G * (if ({0, 1} : Finset (Fin 4)) ∈ Phylogenetics.unroot G' then
          Phylogenetics.kingmanAbsorption G G' else 0) := by
    intro G'
    split_ifs <;> simp [vecMul, dotProduct]
  unfold cfOf
  rw [Finset.sum_congr rfl fun G' _ => hswap G', Finset.sum_comm]
  calc ∑ G, ∑ G', μ G * (if ({0, 1} : Finset (Fin 4)) ∈ Phylogenetics.unroot G' then
        Phylogenetics.kingmanAbsorption G G' else 0) = ∑ G, μ G * v := by
        refine Finset.sum_congr rfl fun G _ => ?_
        by_cases hG : μ G = 0
        · simp [hG]
        · rw [← Finset.mul_sum, hrow G hG]
    _ = v := by rw [← Finset.sum_mul, hsum, one_mul]

theorem lineages_coalForest {L : Type*} [Fintype L] [DecidableEq L] (s : L → X) (x y z : X) :
    lineages (coalForest s x y z) = univ.filter fun l =>
      (z = x ∧ (s l = x ∨ s l = y)) ∨ (z ≠ x ∧ z ≠ y ∧ s l = z) := by
  unfold coalForest
  split_ifs with h₁ h₂
  · subst h₁
    ext l
    simp only [lineages_insert, lineages_union, Phylogenetics.sampledAt, lineages_image_singleton,
      mem_union, mem_filter, mem_univ, true_and]
    tauto
  · subst h₂
    ext l
    simp [h₁]
  · ext l
    simp only [Phylogenetics.sampledAt, lineages_image_singleton, mem_filter, mem_univ, true_and]
    tauto

/-- **The quartet CFs of a network with one cycle above a cherry, from its displayed trees** (main
text, Fig 3): if the hybrid node is the parent of a cherry of `x` and `y`, from each of which one
of the four lineages is sampled, a quartet CF is `1 - e^{-ℓ}` times `1` or `0` (the gene tree has
the cherry `xy`: `1` if `xy` is a side of the quartet, `0` otherwise), plus `e^{-ℓ}` times the
weighted average, with the weights `γ²`, `γ(1 - γ)`, `γ(1 - γ)`, `(1 - γ)²`, of the quartet CFs of
the four trees of `displayed₂`. -/
theorem quartetCF_eq_displayed₂ {N : PNet X} {a b c e : X} (γ ℓ : ℝ) (x y : X)
    (hN : N.leaves.Nodup) (h : OneCycle₂ γ ℓ x y N)
    (hx : #(univ.filter fun l => ![a, b, c, e] l = x) = 1)
    (hy : #(univ.filter fun l => ![a, b, c, e] l = y) = 1) (hxy : x ≠ y)
    (hall : ∀ l, ![a, b, c, e] l ∈ N.taxa) :
    N.quartetCF a b c e =
      (1 - Real.exp (-ℓ)) * (if (univ.filter fun l => ![a, b, c, e] l = x ∨ ![a, b, c, e] l = y) =
          {0, 1} ∨ (univ.filter fun l => ![a, b, c, e] l = x ∨ ![a, b, c, e] l = y) = {2, 3}
        then 1 else 0) +
      Real.exp (-ℓ) * (γ ^ 2 * (displayed₂ true true N).2.quartetCF a b c e +
        γ * (1 - γ) * (displayed₂ true false N).2.quartetCF a b c e +
        γ * (1 - γ) * (displayed₂ false true N).2.quartetCF a b c e +
        (1 - γ) ^ 2 * (displayed₂ false false N).2.quartetCF a b c e) := by
  set v : Fin 4 → X := ![a, b, c, e] with hv
  obtain ⟨lx, hlx⟩ := card_eq_one.1 hx
  obtain ⟨ly, hly⟩ := card_eq_one.1 hy
  have hsx : Phylogenetics.sampledAt v x = {{lx}} := by
    rw [Phylogenetics.sampledAt, hlx, image_singleton]
  have hsy : Phylogenetics.sampledAt v y = {{ly}} := by
    rw [Phylogenetics.sampledAt, hly, image_singleton]
  have hvx : v lx = x := by
    have : lx ∈ univ.filter fun l => v l = x := by rw [hlx]; exact mem_singleton_self _
    exact (mem_filter.1 this).2
  have hvy : v ly = y := by
    have : ly ∈ univ.filter fun l => v l = y := by rw [hly]; exact mem_singleton_self _
    exact (mem_filter.1 this).2
  have hlxy : lx ≠ ly := fun h => hxy (hvx.symm.trans (h ▸ hvy))
  obtain ⟨hxN, hyN⟩ := mem_leaves_of_oneCycle₂ N h
  set C : Finset (Fin 4) := univ.filter fun l => v l = x ∨ v l = y with hC
  have hCeq : C = {lx} ∪ {ly} := by rw [hC, filter_or, hlx, hly]
  -- the network with the coalesced lineages
  have hgood : ∀ z ∈ N.leaves, IsGoodForest (coalForest v x y z) := by
    intro z _
    unfold coalForest
    split_ifs
    · rw [← hC, hsx, hsy, hCeq]
      exact isGoodForest_pair_merge hlxy
    · exact isGoodForest_empty
    · exact isGoodForest_singletons _
  have hdisj : ∀ z ∈ N.leaves, ∀ z' ∈ N.leaves, z ≠ z' →
      Disjoint (lineages (coalForest v x y z)) (lineages (coalForest v x y z')) := by
    intro z _ z' _ hzz'
    rw [lineages_coalForest, lineages_coalForest]
    refine disjoint_filter.2 fun l _ h₁ h₂ => ?_
    rcases h₁ with ⟨rfl, h₁⟩ | ⟨h₁, h₁', rfl⟩ <;> rcases h₂ with ⟨rfl, h₂⟩ | ⟨h₂, h₂', h₂''⟩
    · exact hzz' rfl
    · rcases h₁ with h₁ | h₁
      · exact h₂ (h₂''.symm.trans h₁)
      · exact h₂' (h₂''.symm.trans h₁)
    · rcases h₂ with h₂ | h₂
      · exact h₁ h₂
      · exact h₁' h₂
    · exact hzz' h₂''
  have hsupp : ∀ G, N.forestDistOf (coalInput v x y) G ≠ 0 →
      IsGoodForest G ∧ C ∈ G ∧ lineages G = univ := by
    intro G hG
    obtain ⟨h₁, h₂, h₃⟩ := Net.forestDistOf_single_support N hN (coalForest v x y) hgood hdisj hG
    refine ⟨h₁, h₂ x hxN (by simp [coalForest, hC]), ?_⟩
    rw [h₃]
    refine eq_univ_of_forall fun l => mem_biUnion.2 ?_
    have hl : v l ∈ N.leaves := List.mem_toFinset.1 (hall l)
    by_cases hl' : v l = x ∨ v l = y
    · exact ⟨x, List.mem_toFinset.2 hxN, by rw [lineages_coalForest]; simp [hl']⟩
    · push Not at hl'
      exact ⟨v l, List.mem_toFinset.2 hl, by rw [lineages_coalForest]; simp [hl'.1, hl'.2]⟩
  have hsum : ∑ G, N.forestDistOf (coalInput v x y) G = 1 :=
    Net.forestDistOf_single_sum N hN (coalForest v x y) hgood hdisj
  have hcard : #C = 2 := by rw [hCeq, ← insert_eq, card_pair hlxy]
  rw [quartetCF_eq_cfOf, forestDist_eq_displayed₂ v γ ℓ x y hsx hsy hlxy N hN h, cfOf_add,
    cfOf_smul, cfOf_smul, cfOf_coalesced hcard hsupp hsum]
  simp only [mix₂, cfOf_add, cfOf_smul, hv,
    cfOf_pdist _ ((leaves_displayed₂ _ _ N).nodup_iff.2 hN)]

end CF

/-! ### The quartet CFs of the displayed trees

The forest of a displayed tree sampled at four taxa, once its single lineages are moved to the
leaves' parents (`single_singleton_vecMul`), its leaves without lineage deleted
(`single_empty_vecMul`, `forestUnion_single_empty`) and its consecutive edges merged
(`kingmanTransition_add_vecMul`), is that of one of the two rooted shapes of a quartet tree on the
four lineages: the root on the internal edge (`cfOf_balanced`), or on a pendant edge
(`cfOf_pendant` and the variants with exchanged children). Each is a rooting of
`Snaq.quartetTree`, with the taxa read through the lineages, and its CFs are those of
`Snaq.quartetTree_quartetCF_all`. -/

section TreeCF

/-- The quartet CF of the split `{0, 1} | {2, 3}` for a quartet tree on the four lineages with the
cherry `{i, j}` and the internal edge `t`: `1 - (2/3)e^{-t}` if `{i, j}` is a side of the split,
`(1/3)e^{-t}` otherwise. -/
def splitCF (i j : Fin 4) (t : ℝ) : ℝ :=
  if ({i, j} : Finset (Fin 4)) = {0, 1} ∨ ({i, j} : Finset (Fin 4)) = {2, 3} then
    1 - 2 / 3 * Real.exp (-t) else 1 / 3 * Real.exp (-t)

/-- **The quartet CFs of the quartet tree, for every quartet** (`Snaq.quartetTree_quartetCF_all`,
with the symmetries of a quartet CF). -/
theorem quartetTree_quartetCF_split (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) {a b c e : Fin 4}
    (h : [a, b, c, e].Nodup) : (quartetTree r s t p).quartetCF a b c e = splitCF a b t := by
  obtain ⟨h₁, h₂, h₃⟩ := quartetTree_quartetCF_all r s t p
  have hN := quartetTree_nodup r s t p
  have sl := fun {a b c e : Fin 4} => @Net.quartetCF_swap_left _ _ _ _ hN a b c e
  have sr := fun {a b c e : Fin 4} => @Net.quartetCF_swap_right _ _ _ _ hN a b c e
  have sp := fun {a b c e : Fin 4} => @Net.quartetCF_swap_pairs _ _ _ _ hN a b c e
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e
  all_goals try exact absurd h (by decide)
  all_goals simp (config := {decide := true}) only [splitCF, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.isValue, ite_true, ite_false]
  all_goals first
    | rw [h₁] | rw [h₂] | rw [h₃]
    | (rw [sl]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)
    | (rw [sr]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)
    | (rw [sl, sr]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)
    | (rw [sp]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)
    | (rw [sp, sl]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)
    | (rw [sp, sr]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)
    | (rw [sp, sl, sr]; (first | rw [h₁] | rw [h₂] | rw [h₃]); all_goals decide)

/-- The taxon of the quartet tree from which the lineage `m` is sampled, when the lineages `i, j, k`
and the last one are sampled from the taxa `0, 1, 2, 3`. -/
def invPerm (i j k : Fin 4) (m : Fin 4) : Fin 4 :=
  if m = i then 0 else if m = j then 1 else if m = k then 2 else 3

theorem invPerm_eq_iff : ∀ i j k l : Fin 4, [i, j, k, l].Nodup → ∀ m n : Fin 4,
    invPerm i j k m = n ↔ m = ![i, j, k, l] n := by
  decide

theorem invPerm_nodup : ∀ i j k l : Fin 4, [i, j, k, l].Nodup →
    [invPerm i j k 0, invPerm i j k 1, invPerm i j k 2, invPerm i j k 3].Nodup := by
  decide

theorem invPerm_split : ∀ i j k l : Fin 4, [i, j, k, l].Nodup →
    ((({invPerm i j k 0, invPerm i j k 1} : Finset (Fin 4)) = {0, 1} ∨
      ({invPerm i j k 0, invPerm i j k 1} : Finset (Fin 4)) = {2, 3}) ↔
      (({i, j} : Finset (Fin 4)) = {0, 1} ∨ ({i, j} : Finset (Fin 4)) = {2, 3})) := by
  decide

theorem split_compl : ∀ i j k l : Fin 4, [i, j, k, l].Nodup →
    ((({i, j} : Finset (Fin 4)) = {0, 1} ∨ ({i, j} : Finset (Fin 4)) = {2, 3}) ↔
      (({k, l} : Finset (Fin 4)) = {0, 1} ∨ ({k, l} : Finset (Fin 4)) = {2, 3})) := by
  decide

theorem sampledAt_invPerm {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (n : Fin 4) :
    Phylogenetics.sampledAt (invPerm i j k) n = {{![i, j, k, l] n}} := by
  have hf : (univ.filter fun m => invPerm i j k m = n) = {![i, j, k, l] n} := by
    ext m
    simp [invPerm_eq_iff i j k l h]
  rw [Phylogenetics.sampledAt, hf, image_singleton]

/-- The quartet CFs of the quartet tree, its lineages sampled from its taxa by `σ`. -/
theorem cfOf_quartetTree (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) (σ : Fin 4 → Fin 4) :
    cfOf ((quartetTree r s t p).toPhylo.forestDist σ) =
      (quartetTree r s t p).quartetCF (σ 0) (σ 1) (σ 2) (σ 3) := by
  rw [Net.quartetCF_toPhylo, quartetCF_eq_cfOf]
  congr 2
  funext m
  fin_cases m <;> rfl

theorem cfOf_quartetTree_vecMul (r : RootTree) (s t : ℝ) (p : Fin 4 → ℝ) (σ : Fin 4 → Fin 4)
    (e : ℝ) :
    cfOf ((quartetTree r s t p).toPhylo.forestDist σ ᵥ* kT e) =
      (quartetTree r s t p).quartetCF (σ 0) (σ 1) (σ 2) (σ 3) := by
  rw [cfOf_vecMul_kT fun F hF => (forestDist_isGoodForest _ (quartetTree_nodup r s t p) σ hF).1.1,
    cfOf_quartetTree]

/-- The quartet tree rooted on its internal edge, its lineages read as the taxa. -/
theorem balanced_eq {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (a b : ℝ) :
    fUnion (fUnion (Pi.single {{i}} 1) (Pi.single {{j}} 1) ᵥ* kT a)
      (fUnion (Pi.single {{k}} 1) (Pi.single {{l}} 1) ᵥ* kT b) =
      (quartetTree .internal a (a + b) 0).toPhylo.forestDist (invPerm i j k) := by
  have e₀ : (![i, j, k, l] : Fin 4 → Fin 4) 0 = i := rfl
  have e₁ : (![i, j, k, l] : Fin 4 → Fin 4) 1 = j := rfl
  have e₂ : (![i, j, k, l] : Fin 4 → Fin 4) 2 = k := rfl
  have e₃ : (![i, j, k, l] : Fin 4 → Fin 4) 3 = l := rfl
  simp only [quartetTree, Net.toPhylo, External.AllmanDegnanRhodes2011.forestDist_tree,
    External.AllmanDegnanRhodes2011.forestDist_leaf, sampledAt_invPerm h, e₀, e₁, e₂, e₃,
    single_singleton_vecMul, add_sub_cancel_left]

/-- The quartet tree rooted on the pendant edge of `i`, its lineages read as the taxa. -/
theorem pendant_eq {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (b c : ℝ) :
    fUnion (Pi.single {{i}} 1) (fUnion (Pi.single {{j}} 1)
      (fUnion (Pi.single {{k}} 1) (Pi.single {{l}} 1) ᵥ* kT c) ᵥ* kT b) =
      (quartetTree .pendantA 0 c fun _ => b).toPhylo.forestDist (invPerm i j k) := by
  have e₀ : (![i, j, k, l] : Fin 4 → Fin 4) 0 = i := rfl
  have e₁ : (![i, j, k, l] : Fin 4 → Fin 4) 1 = j := rfl
  have e₂ : (![i, j, k, l] : Fin 4 → Fin 4) 2 = k := rfl
  have e₃ : (![i, j, k, l] : Fin 4 → Fin 4) 3 = l := rfl
  simp only [quartetTree, Net.toPhylo, External.AllmanDegnanRhodes2011.forestDist_tree,
    External.AllmanDegnanRhodes2011.forestDist_leaf, sampledAt_invPerm h, e₀, e₁, e₂, e₃,
    single_singleton_vecMul, sub_zero]

theorem splitCF_balanced {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (a b : ℝ) :
    (quartetTree .internal a (a + b) 0).quartetCF (invPerm i j k 0) (invPerm i j k 1)
      (invPerm i j k 2) (invPerm i j k 3) = splitCF i j (a + b) := by
  rw [quartetTree_quartetCF_split _ _ _ _ (invPerm_nodup i j k l h), splitCF, splitCF,
    if_congr (invPerm_split i j k l h) rfl rfl]

theorem splitCF_pendant {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (b c : ℝ) :
    (quartetTree .pendantA 0 c fun _ => b).quartetCF (invPerm i j k 0) (invPerm i j k 1)
      (invPerm i j k 2) (invPerm i j k 3) = splitCF k l c := by
  rw [quartetTree_quartetCF_split _ _ _ _ (invPerm_nodup i j k l h), splitCF, splitCF,
    if_congr ((invPerm_split i j k l h).trans (split_compl i j k l h)) rfl rfl]

/-- **The quartet tree rooted on its internal edge** (`Snaq.quartetTree_quartetCF_all`): the root
joins the cherries `{i, j}` and `{k, l}`, by edges of lengths `a` and `b`. -/
theorem cfOf_balanced {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (a b : ℝ) :
    cfOf (fUnion (fUnion (Pi.single {{i}} 1) (Pi.single {{j}} 1) ᵥ* kT a)
      (fUnion (Pi.single {{k}} 1) (Pi.single {{l}} 1) ᵥ* kT b)) = splitCF i j (a + b) := by
  rw [balanced_eq h, cfOf_quartetTree, splitCF_balanced h]

theorem cfOf_balanced_vecMul {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (a b e : ℝ) :
    cfOf (fUnion (fUnion (Pi.single {{i}} 1) (Pi.single {{j}} 1) ᵥ* kT a)
      (fUnion (Pi.single {{k}} 1) (Pi.single {{l}} 1) ᵥ* kT b) ᵥ* kT e) = splitCF i j (a + b) := by
  rw [balanced_eq h, cfOf_quartetTree_vecMul, splitCF_balanced h]

/-- **The quartet tree rooted on a pendant edge** (`Snaq.quartetTree_quartetCF_all`): the root
joins the leaf `i` and, by an edge of length `b`, the node of `j`, joined by the internal edge `c`
to the cherry `{k, l}`. -/
theorem cfOf_pendant {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (b c : ℝ) :
    cfOf (fUnion (Pi.single {{i}} 1) (fUnion (Pi.single {{j}} 1)
      (fUnion (Pi.single {{k}} 1) (Pi.single {{l}} 1) ᵥ* kT c) ᵥ* kT b)) = splitCF k l c := by
  rw [pendant_eq h, cfOf_quartetTree, splitCF_pendant h]

theorem cfOf_pendant_vecMul {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (b c e : ℝ) :
    cfOf (fUnion (Pi.single {{i}} 1) (fUnion (Pi.single {{j}} 1)
      (fUnion (Pi.single {{k}} 1) (Pi.single {{l}} 1) ᵥ* kT c) ᵥ* kT b) ᵥ* kT e) =
        splitCF k l c := by
  rw [pendant_eq h, cfOf_quartetTree_vecMul, splitCF_pendant h]

theorem cfOf_pendant₂ {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (b c : ℝ) :
    cfOf (fUnion (fUnion (Pi.single {{j}} 1)
      (fUnion (Pi.single {{k}} 1) (Pi.single {{l}} 1) ᵥ* kT c) ᵥ* kT b) (Pi.single {{i}} 1)) =
        splitCF k l c := by
  rw [forestUnion_comm, cfOf_pendant h]

theorem cfOf_pendant₃ {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (b c : ℝ) :
    cfOf (fUnion (Pi.single {{i}} 1) (fUnion
      (fUnion (Pi.single {{k}} 1) (Pi.single {{l}} 1) ᵥ* kT c) (Pi.single {{j}} 1) ᵥ* kT b)) =
        splitCF k l c := by
  rw [forestUnion_comm _ (Pi.single {{j}} 1), cfOf_pendant h]

theorem cfOf_pendant₄ {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (b c : ℝ) :
    cfOf (fUnion (fUnion (fUnion (Pi.single {{k}} 1) (Pi.single {{l}} 1) ᵥ* kT c)
      (Pi.single {{j}} 1) ᵥ* kT b) (Pi.single {{i}} 1)) = splitCF k l c := by
  rw [forestUnion_comm _ (Pi.single {{j}} 1), forestUnion_comm, cfOf_pendant h]

theorem cfOf_pendant₂_vecMul {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (b c e : ℝ) :
    cfOf (fUnion (fUnion (Pi.single {{j}} 1)
      (fUnion (Pi.single {{k}} 1) (Pi.single {{l}} 1) ᵥ* kT c) ᵥ* kT b) (Pi.single {{i}} 1) ᵥ*
        kT e) = splitCF k l c := by
  rw [forestUnion_comm, cfOf_pendant_vecMul h]

theorem cfOf_pendant₃_vecMul {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (b c e : ℝ) :
    cfOf (fUnion (Pi.single {{i}} 1) (fUnion
      (fUnion (Pi.single {{k}} 1) (Pi.single {{l}} 1) ᵥ* kT c) (Pi.single {{j}} 1) ᵥ* kT b) ᵥ*
        kT e) = splitCF k l c := by
  rw [forestUnion_comm _ (Pi.single {{j}} 1), cfOf_pendant_vecMul h]

theorem cfOf_pendant₄_vecMul {i j k l : Fin 4} (h : [i, j, k, l].Nodup) (b c e : ℝ) :
    cfOf (fUnion (fUnion (fUnion (Pi.single {{k}} 1) (Pi.single {{l}} 1) ᵥ* kT c)
      (Pi.single {{j}} 1) ᵥ* kT b) (Pi.single {{i}} 1) ᵥ* kT e) = splitCF k l c := by
  rw [forestUnion_comm _ (Pi.single {{j}} 1), forestUnion_comm, cfOf_pendant_vecMul h]

/-- The quartet CFs of explicit tree terms: their forests at the root, sampled at four taxa,
reduced to the two rooted shapes of a quartet tree, and the CFs of these. -/
macro "tree_cf" : tactic => `(tactic|
  simp (config := {decide := true}) (disch := decide) only [Snaq.quartetCF_eq_cfOf,
    External.AllmanDegnanRhodes2011.forestDist_tree,
    External.AllmanDegnanRhodes2011.forestDist_leaf, External.AllmanDegnanRhodes2011.sampledAt_vec,
    ite_true, ite_false, Finset.union_empty, Finset.empty_union, Snaq.single_singleton_vecMul,
    Snaq.single_empty_vecMul, Phylogenetics.forestUnion_single_empty,
    Snaq.forestUnion_single_empty_left, Phylogenetics.kingmanTransition_add_vecMul,
    Snaq.cfOf_balanced, Snaq.cfOf_balanced_vecMul, Snaq.cfOf_pendant, Snaq.cfOf_pendant_vecMul,
    Snaq.cfOf_pendant₂, Snaq.cfOf_pendant₂_vecMul, Snaq.cfOf_pendant₃, Snaq.cfOf_pendant₃_vecMul,
    Snaq.cfOf_pendant₄, Snaq.cfOf_pendant₄_vecMul, Snaq.splitCF])

/-- The displayed trees of an explicit network term, as explicit tree terms. -/
macro "displayed_trees" : tactic => `(tactic|
  simp only [Snaq.displayed, Snaq.displayed₂, Snaq.cherryTree, Snaq.graft, Snaq.prune, Snaq.joinL,
    Snaq.joinR, Bool.cond_true, Bool.cond_false, zero_add, add_zero])

/-! ### The quartet CFs of explicit networks with one cycle -/

/-- The leaves of an explicit network term are distinct. -/
macro "leaves_nodup" : tactic => `(tactic|
  (simp only [Phylogenetics.Net.leaves, Phylogenetics.Side.leaves, List.append_nil,
    List.cons_append, List.nil_append]; decide))

/-- The shape hypotheses `Snaq.OneCycle` and `Snaq.OneCycle₂`, and the membership of a taxon, for
an explicit network term. -/
macro "one_cycle" : tactic => `(tactic|
  simp +decide [Snaq.OneCycle, Snaq.OneCycle₂, Snaq.NoCycle, Phylogenetics.Net.taxa,
    Phylogenetics.Net.leaves, Phylogenetics.Side.leaves])

/-- An identity between real expressions in the exponentials of edge lengths: `exp` of sums and
differences as products and quotients, then `field_simp` and `ring`. -/
macro "exp_ring" : tactic => `(tactic|
  all_goals ((try simp only [neg_add, neg_sub, neg_neg, sub_eq_add_neg, Real.exp_add,
    Real.exp_neg]) <;> (try field_simp) <;> ring))

/-- **A quartet CF of an explicit network with one cycle, from its two displayed trees** (main
text, Fig 2): at most one of the four sampled lineages lies below the hybrid node of the cycle, of
inheritance `γ`. The CF is the weighted average of the CFs of the two displayed trees
(`quartetCF_eq_displayed`), which are the CFs of the quartet tree (`tree_cf`, from
`Snaq.quartetTree_quartetCF_all`); `exp_ring` compares the result with the given formula. -/
macro "displayed_cf " γ:term:max : tactic => `(tactic|
  (rw [Snaq.quartetCF_eq_displayed $γ (by leaves_nodup) (by one_cycle)]
   displayed_trees
   tree_cf
   exp_ring))

/-- **A quartet CF of an explicit network with one cycle above a cherry, from its four displayed
trees** (main text, Fig 3): the hybrid node of the cycle, of inheritance `γ`, is the parent, by an
edge of length `ℓ`, of the cherry of the taxa `x` and `y`, each sampled once. The lineages of `x`
and `y` coalesce on that edge, or each takes a hybrid edge independently, and the CF is then the
weighted average of the CFs of the four displayed trees (`quartetCF_eq_displayed₂`), which are the
CFs of the quartet tree (`tree_cf`, from `Snaq.quartetTree_quartetCF_all`); `exp_ring` compares
the result with the given formula. -/
macro "displayed₂_cf " γ:term:max ℓ:term:max x:term:max y:term:max : tactic => `(tactic|
  (rw [Snaq.quartetCF_eq_displayed₂ $γ $ℓ $x $y (by leaves_nodup) (by one_cycle) (by decide)
     (by decide) (by decide) (by intro l; fin_cases l <;> one_cycle)]
   displayed_trees
   tree_cf
   exp_ring))

end TreeCF

end Snaq
