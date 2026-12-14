module

public import Allman2011.FourTaxa.Formulas
public import Allman2011.Rootings.Statements
public import Phylogenetics.Computation.FourTaxa
public import Phylogenetics.NMSC.Level1.Displays

/-! # Allman, Degnan, Rhodes 2011, Section 4.1: the unrooted gene trees of a 4-taxon species tree

E. S. Allman, J. H. Degnan, J. A. Rhodes, *Identifying the rooted species tree from the
distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011) 833–862
(arXiv:0912.4472v2, Section 4.1, "4-taxon trees", and Proposition 1).

Section 4.1 computes the distribution of the unrooted gene tree of one lineage from each of the
taxa `a, b, c, d` under the multispecies coalescent: for the balanced species tree
`((a,b):x,(c,d):y)`, `P(AB|CD) = 1 - (2/3) e^{-(x+y)}` and
`P(AC|BD) = P(AD|BC) = (1/3) e^{-(x+y)}`; for the caterpillar `(((a,b):x,c):y,d)`,
`P(AB|CD) = 1 - (2/3) e^{-x}` and `P(AC|BD) = P(AD|BC) = (1/3) e^{-x}`. Proposition 1 observes
that the five rooted species trees `(((a,b):x,c):y₁,d)`, `(((a,b):x,d):y₂,c)`,
`(((c,d):x,a):y₃,b)`, `(((c,d):x,b):y₄,a)` and `((a,b):z,(c,d):x−z)`, the rootings of the
unrooted species tree `ab|cd` with internal edge `x`, give the same distribution.

Here the species trees are network terms of `Phylogenetics` without cycles, on the taxa `Fin 4`
(`a = 0`, `b = 1`, `c = 2`, `d = 3`, as the source computes "for a single labeling"), with pendant
edges `p`; the order of the two children of a node carries no meaning. `proposition1` gives the
distribution for each of the five rooted trees, with positive edge lengths.

The source is formalized in the package `Allman2011` (lean4-allman2011), on the species trees of
`Phylogenetics` (`Phylogenetics.SpeciesTree`, a hierarchy of clusters with the length of the edge
above each cluster, and the multispecies coalescent `Phylogenetics.SpeciesTree.unrootedDist`).
Its theorems for Section 4.1 give the distribution of each of the five species trees
(`unrootedDist_speciesTree`): `Allman2011.fourTaxa_caterpillar` for the caterpillar
`(((a,b):x,c):y,d)`, `Allman2011.fourTaxa_sameDistribution` for the three other caterpillars,
which have its distribution, `Allman2011.fourTaxa_balanced` for the balanced tree, and
`Allman2011.unrootedDist_eq_zero_four` for the unrooted trees other than the three quartets.
`proposition1` is proved from them, through a bridge from network terms to species trees:

* `SubtreeAt H len A N`: the tree term `N` is the part below the cluster `A` of the species tree
  with clusters `H` and edge lengths `len`;
* `rootedDist_eq_geneTreeDist_of_subtreeAt`: the coalescent on the tree term of a species tree
  (`Phylogenetics.Net.geneTreeDist`) is the multispecies coalescent on the species tree
  (`Phylogenetics.SpeciesTree.rootedDist`). Both run Kingman's coalescent along each edge and
  join the independent forests of the two children at each node; the multispecies coalescent
  also adds the lineages sampled from a cluster at its node, which at an internal node already
  belong to the forests of its children (`enteringDist_eq_forestDist`);
* `quartetCF_of_subtreeAt`: the quartet CFs of the term are given by the unrooted gene tree
  distribution of the species tree, through `Phylogenetics.quartetCF_eq_displays`;
* `speciesTree r x y p`: the species tree of `rootedQuartet r x y p`. -/

@[expose] public noncomputable section

namespace External.AllmanDegnanRhodes2011

open Phylogenetics Finset Matrix

/-- The five rooted species trees of Proposition 1. -/
inductive RootedQuartet
  /-- `(((a,b):x,c):y₁,d)`: rooted on the pendant edge of `d` -/
  | catD
  /-- `(((a,b):x,d):y₂,c)`: rooted on the pendant edge of `c` -/
  | catC
  /-- `(((c,d):x,a):y₃,b)`: rooted on the pendant edge of `b` -/
  | catB
  /-- `(((c,d):x,b):y₄,a)`: rooted on the pendant edge of `a` -/
  | catA
  /-- `((a,b):z,(c,d):x−z)`: rooted on the internal edge -/
  | balanced

/-- The rooted species tree `r` with internal edge `x` of the unrooted tree, root edge `y` (`y₁`,
…, `y₄`, or `z` for the balanced tree) and pendant edges `p`. The root's own pendant edge, in a
caterpillar, is the edge from the root to the leaf of the outgroup, of length `p` of that leaf. -/
def rootedQuartet (r : RootedQuartet) (x y : ℝ) (p : Fin 4 → ℝ) : Net (Fin 4) :=
  let AB : Net (Fin 4) := .tree (p 0) (.leaf 0) (p 1) (.leaf 1)
  let CD : Net (Fin 4) := .tree (p 2) (.leaf 2) (p 3) (.leaf 3)
  match r with
  | .catD => .tree (p 3) (.leaf 3) y (.tree (p 2) (.leaf 2) x AB)
  | .catC => .tree (p 2) (.leaf 2) y (.tree (p 3) (.leaf 3) x AB)
  | .catB => .tree (p 1) (.leaf 1) y (.tree (p 0) (.leaf 0) x CD)
  | .catA => .tree (p 0) (.leaf 0) y (.tree (p 1) (.leaf 1) x CD)
  | .balanced => .tree y AB (x - y) CD

/-! ### Tree terms of species trees -/

section Bridge

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-- `SubtreeAt H len A N`: the tree term `N` is the part below the cluster `A` of the species
tree with clusters `H` and edge lengths `len`. It is the leaf `x` for `A = {x}`, or a tree node
whose two subterms are the parts below two disjoint clusters `B`, `C` of `H` with `B ∪ C = A`,
along edges of lengths `len B` and `len C`. -/
inductive SubtreeAt (H : Finset (Finset X)) (len : Finset X → ℝ) : Finset X → Net X → Prop
  | leaf (x : X) : SubtreeAt H len {x} (.leaf x)
  | tree {A B C : Finset X} {ℓ₁ ℓ₂ : ℝ} {N₁ N₂ : Net X} (hB : B ∈ H) (hC : C ∈ H)
      (hBC : Disjoint B C) (hA : B ∪ C = A) (h₁ : ℓ₁ = len B) (h₂ : ℓ₂ = len C)
      (hN₁ : SubtreeAt H len B N₁) (hN₂ : SubtreeAt H len C N₂) :
      SubtreeAt H len A (.tree ℓ₁ N₁ ℓ₂ N₂)

omit [Fintype X] in
/-- The lineages sampled from `B ∪ C` are those sampled from `B` and those sampled from `C`. -/
theorem sampledForest_union (s : L → X) (B C : Finset X) :
    sampledForest s (B ∪ C) = sampledForest s B ∪ sampledForest s C := by
  ext D
  simp only [mem_union, mem_sampledForest, or_and_right, exists_or]

/-- The forest entering the population above a cluster `A` of a hierarchy, under the multispecies
coalescent, is the forest at the root of the subtree below `A` under the coalescent on network
terms. -/
theorem enteringDist_eq_forestDist {H : Finset (Finset X)} (hH : IsHierarchy H)
    (len : Finset X → ℝ) (s : L → X) {A : Finset X} {N : Net X} (h : SubtreeAt H len A N) :
    enteringDist H len s A = N.forestDist s := by
  induction h with
  | leaf x =>
    funext F
    rw [enteringDist_of_childClusters_eq_empty (hH.childClusters_singleton x)]
    simp only [Net.forestDist, sampledAt_eq_sampledForest]
  | @tree A B C ℓ₁ ℓ₂ N₁ N₂ hB hC hBC hA h₁ h₂ _ _ ih₁ ih₂ =>
    obtain ⟨b, hb⟩ := hH.2.2.1 B hB
    obtain ⟨c, hc⟩ := hH.2.2.1 C hC
    have hne : B ≠ C := fun e => disjoint_left.1 hBC hb (e ▸ hb)
    have hu : ∀ {D E : Finset X}, Disjoint D E → ∀ e ∈ E, D ≠ univ := fun hDE e he hD =>
      disjoint_left.1 hDE (hD ▸ mem_univ e) he
    -- the forest leaving the population above a child: Kingman's coalescent along its edge
    have key : ∀ {D : Finset X} {ℓ : ℝ} {M : Net X}, D ≠ univ → ℓ = len D →
        enteringDist H len s D = M.forestDist s →
        ∀ F, forestDist H len s D F = (M.forestDist s ᵥ* kingmanTransition ℓ) F := by
      intro D ℓ M hD hℓ ih F
      rw [forestDist_eq_sum_entering, ih, populationKernel, ite_eq_right hD, hℓ]
      rfl
    have k₁ := key (hu hBC c hc) h₁ ih₁
    have k₂ := key (hu hBC.symm b hb) h₂ ih₂
    funext F
    rw [enteringDist_of_childClusters_eq_pair (hH.childClusters_eq_pair hB hC hBC hA) hne]
    simp only [Net.forestDist, forestUnion]
    refine sum_congr rfl fun F₁ _ => sum_congr rfl fun F₂ _ => ?_
    by_cases hp : forestDist H len s B F₁ * forestDist H len s C F₂ = 0
    · rw [← k₁, ← k₂, hp, ite_self, ite_self]
    · -- the lineages sampled from `A` already belong to the forests of the children
      have s₁ := (forestDist_support hH len s hB (left_ne_zero_of_mul hp)).2.1
      have s₂ := (forestDist_support hH len s hC (right_ne_zero_of_mul hp)).2.1
      have : F₁ ∪ F₂ ∪ sampledForest s A = F₁ ∪ F₂ := by
        rw [← hA, sampledForest_union]
        exact union_eq_left.2 (union_subset_union s₁ s₂)
      rw [this, k₁, k₂]

/-- **The coalescent on the tree term of a species tree is the multispecies coalescent.** If the
tree term `N` is the species tree `σ` (the part below its root), the distribution of rooted gene
trees under the coalescent on `N` is that under the multispecies coalescent on `σ`, for every
sampling of lineages. -/
theorem rootedDist_eq_geneTreeDist_of_subtreeAt (σ : SpeciesTree X) {N : Net X}
    (h : SubtreeAt σ.clusters σ.length univ N) (s : L → X) :
    σ.rootedDist s = N.geneTreeDist s := by
  funext G
  rw [SpeciesTree.rootedDist, forestDist_eq_sum_entering,
    enteringDist_eq_forestDist σ.isHierarchy σ.length s h, populationKernel, ite_eq_left rfl]
  rfl

end Bridge

/-! ### Quartet CFs from the unrooted gene tree distribution -/

/-- On `Fin 4`, a gene tree displays the quartet `ab|ce` exactly when its unrooted tree has the
split `{a, b} | {c, e}`. -/
theorem geneTreeDisplays_iff_mem_unroot (G : Finset (Finset (Fin 4))) {a b c e : Fin 4}
    (h₁ : ∀ C : Finset (Fin 4), (a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ e ∉ C) ↔ C = {a, b})
    (h₂ : ∀ C : Finset (Fin 4), (c ∈ C ∧ e ∈ C ∧ a ∉ C ∧ b ∉ C) ↔ C = {a, b}ᶜ)
    (hu : ({a, b} : Finset (Fin 4)) ≠ univ) (hu' : ({a, b} : Finset (Fin 4))ᶜ ≠ univ) :
    geneTreeDisplays G a b c e = true ↔ {a, b} ∈ unroot G := by
  rw [geneTreeDisplays, decide_eq_true_iff, mem_unroot]
  simp only [h₁, h₂]
  constructor
  · rintro ⟨C, hC, rfl | rfl⟩
    · exact Or.inl ⟨hC, hu⟩
    · exact Or.inr ⟨hC, hu'⟩
  · rintro (⟨hC, -⟩ | ⟨hC, -⟩)
    · exact ⟨_, hC, Or.inl rfl⟩
    · exact ⟨_, hC, Or.inr rfl⟩

/-- The probability that the rooted gene tree of a species tree on `Fin 4` has the split
`D | Dᶜ`, from the unrooted gene tree distribution, which is carried by the three quartets. -/
theorem sum_mem_unroot (σ : SpeciesTree (Fin 4)) (D : Finset (Fin 4)) {v₁ v₂ v₃ : ℝ}
    (hσ : ∀ U, σ.unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then v₁ else if U = treeOfClusters {{0, 2}} then v₂
      else if U = treeOfClusters {{0, 3}} then v₃ else 0) :
    ∑ G, (if D ∈ unroot G then σ.rootedDist id G else 0) =
      (if D ∈ treeOfClusters {{0, 1}} then v₁ else 0) +
        (if D ∈ treeOfClusters {{0, 2}} then v₂ else 0) +
        (if D ∈ treeOfClusters {{0, 3}} then v₃ else 0) := by
  have hne₁₂ := Computation.quartet_ne_01_02
  have hne₁₃ := Computation.quartet_ne_01_03
  have hne₂₃ := Computation.quartet_ne_02_03
  calc ∑ G, (if D ∈ unroot G then σ.rootedDist id G else 0)
      = ∑ G, ∑ U, if unroot G = U then (if D ∈ U then σ.rootedDist id G else 0) else 0 :=
        sum_congr rfl fun G _ =>
          (Fintype.sum_ite_eq (unroot G) fun U => if D ∈ U then σ.rootedDist id G else 0).symm
    _ = ∑ U, ∑ G, if unroot G = U then (if D ∈ U then σ.rootedDist id G else 0) else 0 :=
        sum_comm
    _ = ∑ U, if D ∈ U then σ.unrootedDist id U else 0 := by
        refine sum_congr rfl fun U _ => ?_
        rw [SpeciesTree.unrootedDist]
        split_ifs with hD
        · rfl
        · simp
    _ = ∑ U : Finset (Finset (Fin 4)), ((if U = treeOfClusters {{0, 1}} then
            (if D ∈ treeOfClusters {{0, 1}} then v₁ else 0) else 0) +
          (if U = treeOfClusters {{0, 2}} then
            (if D ∈ treeOfClusters {{0, 2}} then v₂ else 0) else 0) +
          (if U = treeOfClusters {{0, 3}} then
            (if D ∈ treeOfClusters {{0, 3}} then v₃ else 0) else 0)) := by
        refine sum_congr rfl fun U _ => ?_
        rw [hσ U]
        by_cases h₁ : U = treeOfClusters {{0, 1}}
        · subst h₁
          simp [hne₁₂, hne₁₃]
        by_cases h₂ : U = treeOfClusters {{0, 2}}
        · subst h₂
          simp [hne₁₂.symm, hne₂₃]
        by_cases h₃ : U = treeOfClusters {{0, 3}}
        · subst h₃
          simp [hne₁₃.symm, hne₂₃.symm]
        simp [h₁, h₂, h₃]
    _ = _ := by simp only [sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]

/-- The quartet CFs of the tree term of a species tree on `Fin 4` are the probabilities of the
three unrooted gene trees `AB|CD`, `AC|BD`, `AD|BC` under the multispecies coalescent. -/
theorem quartetCF_of_subtreeAt {N : Net (Fin 4)} {σ : SpeciesTree (Fin 4)}
    (hN : SubtreeAt σ.clusters σ.length univ N) (hnd : N.leaves.Nodup) {v₁ v₂ v₃ : ℝ}
    (hσ : ∀ U, σ.unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then v₁ else if U = treeOfClusters {{0, 2}} then v₂
      else if U = treeOfClusters {{0, 3}} then v₃ else 0) :
    N.quartetCF 0 1 2 3 = v₁ ∧ N.quartetCF 0 2 1 3 = v₂ ∧ N.quartetCF 0 3 1 2 = v₃ := by
  have hG := (rootedDist_eq_geneTreeDist_of_subtreeAt σ hN id).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [quartetCF_eq_displays N hnd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    simp only [hG]
    rw [sum_congr rfl fun G _ => if_congr (geneTreeDisplays_iff_mem_unroot G (by decide)
      (by decide) (by decide) (by decide)) rfl rfl, sum_mem_unroot σ _ hσ,
      ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide), add_zero,
      add_zero]
  · rw [quartetCF_eq_displays N hnd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    simp only [hG]
    rw [sum_congr rfl fun G _ => if_congr (geneTreeDisplays_iff_mem_unroot G (by decide)
      (by decide) (by decide) (by decide)) rfl rfl, sum_mem_unroot σ _ hσ,
      ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide), zero_add,
      add_zero]
  · rw [quartetCF_eq_displays N hnd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    simp only [hG]
    rw [sum_congr rfl fun G _ => if_congr (geneTreeDisplays_iff_mem_unroot G (by decide)
      (by decide) (by decide) (by decide)) rfl rfl, sum_mem_unroot σ _ hσ,
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), zero_add,
      zero_add]

/-! ### The species trees of Proposition 1 -/

/-- The clusters of the rooted species tree `r`. -/
def quartetClusters : RootedQuartet → Finset (Finset (Fin 4))
  | .catD => caterpillar4
  | .catC => hierarchyOf {{0, 1}, {0, 1, 3}}
  | .catB => hierarchyOf {{2, 3}, {0, 2, 3}}
  | .catA => hierarchyOf {{2, 3}, {1, 2, 3}}
  | .balanced => balanced4

/-- The length of the edge above the cluster `A` of the rooted species tree `r`, as in
`rootedQuartet r x y p`: `p i` above the leaf `i`; in a caterpillar, `x` above the cherry and `y`
above the cluster of three taxa; in the balanced tree, `y` above `{a, b}` and `x - y` above
`{c, d}`. -/
def quartetLength (r : RootedQuartet) (x y : ℝ) (p : Fin 4 → ℝ) (A : Finset (Fin 4)) : ℝ :=
  if #A = 1 then ∑ i ∈ A, p i
  else match r with
    | .balanced => if A = {0, 1} then y else x - y
    | _ => if #A = 2 then x else y

theorem quartetLength_singleton (r : RootedQuartet) (x y : ℝ) (p : Fin 4 → ℝ) (i : Fin 4) :
    quartetLength r x y p {i} = p i := by
  simp [quartetLength]

/-- The rooted species tree `r` with internal edge `x`, root edge `y` and pendant edges `p`, as a
species tree of `Phylogenetics`. -/
def speciesTree (r : RootedQuartet) (x y : ℝ) (p : Fin 4 → ℝ) (hx : 0 < x) (hy : 0 < y)
    (hxy : r = .balanced → y < x) (hp : ∀ i, 0 < p i) : SpeciesTree (Fin 4) where
  clusters := quartetClusters r
  univ_mem := by cases r <;> decide
  singleton_mem := by cases r <;> decide
  nonempty_of_mem := by cases r <;> decide
  laminar := by cases r <;> decide
  length := quartetLength r x y p
  length_pos := by
    intro A hA hAu
    by_cases h1 : #A = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
      rw [quartetLength_singleton]
      exact hp i
    have h23 : ({2, 3} : Finset (Fin 4)) ≠ {0, 1} := by decide
    cases r
    · obtain rfl | rfl : A = {0, 1} ∨ A = {0, 1, 2} := by revert A; decide
      · simpa [quartetLength] using hx
      · simpa [quartetLength] using hy
    · obtain rfl | rfl : A = {0, 1} ∨ A = {0, 1, 3} := by revert A; decide
      · simpa [quartetLength] using hx
      · simpa [quartetLength] using hy
    · obtain rfl | rfl : A = {2, 3} ∨ A = {0, 2, 3} := by revert A; decide
      · simpa [quartetLength] using hx
      · simpa [quartetLength] using hy
    · obtain rfl | rfl : A = {2, 3} ∨ A = {1, 2, 3} := by revert A; decide
      · simpa [quartetLength] using hx
      · simpa [quartetLength] using hy
    · obtain rfl | rfl : A = {0, 1} ∨ A = {2, 3} := by revert A; decide
      · simpa [quartetLength] using hy
      · simpa [quartetLength, h23] using hxy rfl

/-- `rootedQuartet r x y p` is the tree term of the species tree `speciesTree r x y p`. -/
theorem subtreeAt_rootedQuartet (r : RootedQuartet) (x y : ℝ) (p : Fin 4 → ℝ) :
    SubtreeAt (quartetClusters r) (quartetLength r x y p) univ (rootedQuartet r x y p) := by
  have hl := fun i => (quartetLength_singleton r x y p i).symm
  have h23 : ({2, 3} : Finset (Fin 4)) ≠ {0, 1} := by decide
  cases r
  · exact .tree (B := {3}) (C := {0, 1, 2}) (by decide) (by decide) (by decide) (by decide) (hl 3)
      (by simp [quartetLength]) (.leaf 3)
      (.tree (B := {2}) (C := {0, 1}) (by decide) (by decide) (by decide) (by decide) (hl 2)
        (by simp [quartetLength]) (.leaf 2)
        (.tree (B := {0}) (C := {1}) (by decide) (by decide) (by decide) (by decide) (hl 0) (hl 1)
          (.leaf 0) (.leaf 1)))
  · exact .tree (B := {2}) (C := {0, 1, 3}) (by decide) (by decide) (by decide) (by decide) (hl 2)
      (by simp [quartetLength]) (.leaf 2)
      (.tree (B := {3}) (C := {0, 1}) (by decide) (by decide) (by decide) (by decide) (hl 3)
        (by simp [quartetLength]) (.leaf 3)
        (.tree (B := {0}) (C := {1}) (by decide) (by decide) (by decide) (by decide) (hl 0) (hl 1)
          (.leaf 0) (.leaf 1)))
  · exact .tree (B := {1}) (C := {0, 2, 3}) (by decide) (by decide) (by decide) (by decide) (hl 1)
      (by simp [quartetLength]) (.leaf 1)
      (.tree (B := {0}) (C := {2, 3}) (by decide) (by decide) (by decide) (by decide) (hl 0)
        (by simp [quartetLength]) (.leaf 0)
        (.tree (B := {2}) (C := {3}) (by decide) (by decide) (by decide) (by decide) (hl 2) (hl 3)
          (.leaf 2) (.leaf 3)))
  · exact .tree (B := {0}) (C := {1, 2, 3}) (by decide) (by decide) (by decide) (by decide) (hl 0)
      (by simp [quartetLength]) (.leaf 0)
      (.tree (B := {1}) (C := {2, 3}) (by decide) (by decide) (by decide) (by decide) (hl 1)
        (by simp [quartetLength]) (.leaf 1)
        (.tree (B := {2}) (C := {3}) (by decide) (by decide) (by decide) (by decide) (hl 2) (hl 3)
          (.leaf 2) (.leaf 3)))
  · exact .tree (B := {0, 1}) (C := {2, 3}) (by decide) (by decide) (by decide) (by decide)
      (by simp [quartetLength]) (by simp [quartetLength, h23])
      (.tree (B := {0}) (C := {1}) (by decide) (by decide) (by decide) (by decide) (hl 0) (hl 1)
        (.leaf 0) (.leaf 1))
      (.tree (B := {2}) (C := {3}) (by decide) (by decide) (by decide) (by decide) (hl 2) (hl 3)
        (.leaf 2) (.leaf 3))

/-- The unrooted gene tree distribution of a species tree on `Fin 4` from the probabilities of
the three quartets `AB|CD`, `AC|BD`, `AD|BC`: every other unrooted tree has probability `0`
(`Allman2011.unrootedDist_eq_zero_four`). -/
theorem unrootedDist_eq_of_quartets (σ : SpeciesTree (Fin 4)) {v₁ v₂ v₃ : ℝ}
    (h₁ : σ.unrootedDist id (treeOfClusters {{0, 1}}) = v₁)
    (h₂ : σ.unrootedDist id (treeOfClusters {{0, 2}}) = v₂)
    (h₃ : σ.unrootedDist id (treeOfClusters {{0, 3}}) = v₃) (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then v₁ else if U = treeOfClusters {{0, 2}} then v₂
      else if U = treeOfClusters {{0, 3}} then v₃ else 0 := by
  split_ifs with e₁ e₂ e₃
  · rw [e₁, h₁]
  · rw [e₂, h₂]
  · rw [e₃, h₃]
  · exact Allman2011.unrootedDist_eq_zero_four σ U ⟨e₁, e₂, e₃⟩

/-- The unrooted gene tree distribution of each of the five species trees, by Section 4.1 of the
source: the formula for the caterpillar `(((a,b):x,c):y,d)` (`Allman2011.fourTaxa_caterpillar`);
the three other caterpillars have its distribution (`Allman2011.fourTaxa_sameDistribution`, whose
list of five rooted trees takes here, besides the four caterpillars, the balanced tree
`((a,b):x/2,(c,d):x/2)`); the formula for the balanced tree `((a,b):y,(c,d):x−y)`, whose two root
edges add up to `x` (`Allman2011.fourTaxa_balanced`); and the other unrooted trees have
probability `0` (`unrootedDist_eq_of_quartets`). -/
theorem unrootedDist_speciesTree (r : RootedQuartet) (x y : ℝ) (p : Fin 4 → ℝ) (hx : 0 < x)
    (hy : 0 < y) (hxy : r = .balanced → y < x) (hp : ∀ i, 0 < p i)
    (U : Finset (Finset (Fin 4))) :
    (speciesTree r x y p hx hy hxy hp).unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then 1 - 2 / 3 * Real.exp (-x)
      else if U = treeOfClusters {{0, 2}} then 1 / 3 * Real.exp (-x)
      else if U = treeOfClusters {{0, 3}} then 1 / 3 * Real.exp (-x) else 0 := by
  have h23 : ({2, 3} : Finset (Fin 4)) ≠ {0, 1} := by decide
  -- the caterpillar `(((a,b):x,c):y,d)`
  obtain ⟨hD₁, hD₂, hD₃⟩ :=
    Allman2011.fourTaxa_caterpillar (speciesTree .catD x y p hx hy nofun hp) rfl
  have hlD : (speciesTree .catD x y p hx hy nofun hp).length {0, 1} = x := by
    simp [speciesTree, quartetLength]
  rw [hlD] at hD₁ hD₂ hD₃
  -- the four caterpillars with internal edge `x` and the balanced tree `((a,b):x/2,(c,d):x/2)`
  -- have one distribution
  have hS := Allman2011.fourTaxa_sameDistribution (speciesTree .catD x y p hx hy nofun hp)
    (speciesTree .catC x y p hx hy nofun hp) (speciesTree .catB x y p hx hy nofun hp)
    (speciesTree .catA x y p hx hy nofun hp)
    (speciesTree .balanced x (x / 2) p hx (half_pos hx) (fun _ => half_lt_self hx) hp)
    rfl rfl rfl rfl rfl (by simp [speciesTree, quartetLength])
    (by simp [speciesTree, quartetLength]) (by simp [speciesTree, quartetLength])
    (by simp [speciesTree, quartetLength, h23])
  cases r
  · exact unrootedDist_eq_of_quartets _ hD₁ hD₂ hD₃ U
  · rw [hS.1]
    exact unrootedDist_eq_of_quartets _ hD₁ hD₂ hD₃ U
  · rw [hS.2.1]
    exact unrootedDist_eq_of_quartets _ hD₁ hD₂ hD₃ U
  · rw [hS.2.2.1]
    exact unrootedDist_eq_of_quartets _ hD₁ hD₂ hD₃ U
  · -- the balanced tree `((a,b):y,(c,d):x−y)`
    obtain ⟨hB₁, hB₂, hB₃⟩ :=
      Allman2011.fourTaxa_balanced (speciesTree .balanced x y p hx hy hxy hp) rfl
    have hlB : (speciesTree .balanced x y p hx hy hxy hp).length {0, 1} +
        (speciesTree .balanced x y p hx hy hxy hp).length {2, 3} = x := by
      simp [speciesTree, quartetLength, h23]
    rw [hlB] at hB₁ hB₂ hB₃
    exact unrootedDist_eq_of_quartets _ hB₁ hB₂ hB₃ U

/-- **Allman, Degnan, Rhodes 2011, Section 4.1 and Proposition 1** (`adr11:4taxa`). For each of
the five rooted species trees whose unrooted tree is `ab|cd` with internal edge `x`, the unrooted
gene tree of one lineage per taxon is `AB|CD` with probability `1 - (2/3) e^{-x}`, and `AC|BD`,
`AD|BC` with probability `(1/3) e^{-x}` each: the distribution does not depend on the root. The
edge lengths are positive: the internal edge `x`, the root edge `y` (and, in the balanced tree,
the other root edge `x - y`), and the pendant edges `p`.

The proof is that of lean4-allman2011 for the species trees of `Phylogenetics`
(`unrootedDist_speciesTree`, from `Allman2011.fourTaxa_caterpillar`,
`Allman2011.fourTaxa_sameDistribution` and `Allman2011.fourTaxa_balanced`), through the bridge
from network terms to species trees (`quartetCF_of_subtreeAt`). -/
theorem proposition1 (r : RootedQuartet) (x y : ℝ) (p : Fin 4 → ℝ) (hx : 0 < x) (hy : 0 < y)
    (hxy : r = .balanced → y < x) (hp : ∀ i, 0 < p i) :
    (rootedQuartet r x y p).quartetCF 0 1 2 3 = 1 - 2 / 3 * Real.exp (-x) ∧
    (rootedQuartet r x y p).quartetCF 0 2 1 3 = 1 / 3 * Real.exp (-x) ∧
    (rootedQuartet r x y p).quartetCF 0 3 1 2 = 1 / 3 * Real.exp (-x) :=
  quartetCF_of_subtreeAt (σ := speciesTree r x y p hx hy hxy hp) (subtreeAt_rootedQuartet r x y p)
    (by cases r <;> simp [rootedQuartet, Net.leaves])
    (unrootedDist_speciesTree r x y p hx hy hxy hp)

end External.AllmanDegnanRhodes2011
