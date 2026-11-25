module

public import Snaq.External.AllmanDegnanRhodes2011.Score

/-! # Computing the forest of gene lineages at a node

Rules that compute, step by step from the leaves, the distribution of the forest of the four
sampled lineages at a node of a network term, as a combination of point masses
`Pi.single F 1`: a leaf holds its sampled lineages; a forest of at most one root does not change
along an edge; two roots stay apart along an edge of length `t` with probability `e^{-t}`;
independent forests form their union at a node; at a hybrid node the roots of the arriving forest
take the two hybrid edges independently. Together with `quartetCF_eq_escore`, they compute a
quartet CF as the expected score of a forest of the four lineages, which is how Allman, Degnan and
Rhodes (2011, Section 4.1) compute it on a quartet tree. -/

@[expose] public noncomputable section

namespace External.AllmanDegnanRhodes2011

open Phylogenetics Finset Matrix

universe u

/-- A forest of the four sampled lineages `0, 1, 2, 3`. -/
abbrev Forest4 := Finset (Finset (Fin 4))

/-- A network is one of its own subnetworks. -/
theorem self_mem_subnets {X : Type u} : (N : Net X) → N ∈ N.subnets
  | .leaf _ => by simp [Net.subnets]
  | .tree _ _ _ _ => by simp [Net.subnets]
  | .cycle _ _ _ _ _ => by simp [Net.subnets]

/-! ### The expected score -/

theorem escore_add (μ ν : Forest4 → ℝ) : escore (μ + ν) = escore μ + escore ν := by
  simp only [escore, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem escore_smul (c : ℝ) (μ : Forest4 → ℝ) : escore (c • μ) = c * escore μ := by
  simp only [escore, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem escore_single (F : Forest4) : escore (Pi.single F 1) = quartetScore F := by
  unfold escore
  rw [Finset.sum_eq_single F (fun G _ hG => by rw [Pi.single_eq_of_ne hG, zero_mul])
    (fun h => absurd (mem_univ F) h), Pi.single_eq_same, one_mul]

/-! ### Forest unions are bilinear -/

section Union

variable {L : Type*} [Fintype L] [DecidableEq L]

theorem forestUnion_add_right' (μ ν ν' : Finset (Finset L) → ℝ) :
    forestUnion μ (ν + ν') = forestUnion μ ν + forestUnion μ ν' := by
  rw [forestUnion_comm, forestUnion_add_left, forestUnion_comm ν, forestUnion_comm ν']

theorem forestUnion_smul_right' (c : ℝ) (μ ν : Finset (Finset L) → ℝ) :
    forestUnion μ (c • ν) = c • forestUnion μ ν := by
  rw [forestUnion_comm, forestUnion_smul_left, forestUnion_comm ν]

theorem forestUnion_zero_left (ν : Finset (Finset L) → ℝ) : forestUnion 0 ν = 0 := by
  ext G
  simp [forestUnion]

end Union


/-! ### Forests of explicit lineages

The hypotheses below are decidable for explicit forests, so that `decide` discharges them. -/

section Explicit

variable {L : Type*} [Fintype L] [DecidableEq L]

theorem isForest_of_decide {F : Finset (Finset L)}
    (h : (∀ A ∈ F, A.Nonempty) ∧ ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) : IsForest F := h

theorem isGoodForest_of_decide {F : Finset (Finset L)}
    (h : ((∀ A ∈ F, A.Nonempty) ∧ ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
      ∀ A ∈ F, 2 ≤ #A → ∃ B ∈ F, ∃ C ∈ F, Disjoint B C ∧ B ∪ C = A) : IsGoodForest F := h

/-- A forest of at most one root does not change along an edge. -/
theorem single_kT_of_le_one (F : Finset (Finset L))
    (hF : (∀ A ∈ F, A.Nonempty) ∧ ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (h : #(roots F) ≤ 1) (t : ℝ) :
    Pi.single F 1 ᵥ* kingmanTransition t = Pi.single F 1 :=
  single_vecMul_kingmanTransition (isForest_of_decide hF) h t

/-- A forest of two roots keeps them apart along an edge of length `t` with probability
`e^{-t}`, and otherwise merges them into one cluster of all its lineages. -/
theorem single_kT_of_two (F : Finset (Finset L))
    (hF : (∀ A ∈ F, A.Nonempty) ∧ ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (h : #(roots F) = 2) (t : ℝ) :
    Pi.single F 1 ᵥ* kingmanTransition t =
      Real.exp (-t) • Pi.single F 1 + (1 - Real.exp (-t)) • Pi.single (insert (lineages F) F) 1 := by
  obtain ⟨A, B, hAB, hR⟩ := Finset.card_eq_two.1 h
  rw [single_vecMul_kingmanTransition_two (isForest_of_decide hF) hAB hR t]
  have hlin : A ∪ B = lineages F := by
    have := lineages_roots (F := F)
    rw [hR] at this
    rw [← this]
    simp [lineages]
  rw [hlin]

end Explicit

/-! ### The network coalescent, constructor by constructor -/

section Rules

variable {X : Type u} [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L] (s : L → X)

theorem forestDist_leaf (x : X) : (Net.leaf x).forestDist s = Pi.single (sampledAt s x) 1 := by
  ext G
  simp only [Net.forestDist, Pi.single_apply]

theorem forestDist_tree (ℓ₁ ℓ₂ : ℝ) (N₁ N₂ : Net X) :
    (Net.tree ℓ₁ N₁ ℓ₂ N₂).forestDist s =
      forestUnion (N₁.forestDist s ᵥ* kingmanTransition ℓ₁)
        (N₂.forestDist s ᵥ* kingmanTransition ℓ₂) := by
  simp only [Net.forestDist]

theorem sideForestDist_hyb (ℓ : ℝ) (F : Finset (Finset L)) :
    (Side.hyb ℓ : Side X).forestDist s F = Pi.single F 1 ᵥ* kingmanTransition ℓ := by
  simp only [Side.forestDist]
  rw [single_one_vecMul]
  rfl

theorem sideForestDist_node (ℓ b : ℝ) (N : Net X) (S : Side X) (F : Finset (Finset L)) :
    (Side.node ℓ b N S).forestDist s F =
      forestUnion (S.forestDist s F) (N.forestDist s ᵥ* kingmanTransition b) ᵥ*
        kingmanTransition ℓ := by
  simp only [Side.forestDist]

/-- The step at the hybrid node of a cycle with sides `S₁` (of `γ`) and `S₂`, from a forest `F`
arriving at the hybrid node: each root of `F` takes `S₁` with probability `γ`. -/
def hybStep (γ : ℝ) (S₁ S₂ : Side X) (F : Finset (Finset L)) : Finset (Finset L) → ℝ :=
  ∑ A ∈ (roots F).powerset, (γ ^ #A * (1 - γ) ^ #(roots F \ A)) •
    forestUnion (S₁.forestDist s (forestBelow F A)) (S₂.forestDist s (forestBelow F (roots F \ A)))

/-- The cycle, from the distribution `ν` of the forest arriving at its hybrid node. -/
def cycleStep (γ : ℝ) (S₁ S₂ : Side X) (ν : Finset (Finset L) → ℝ) : Finset (Finset L) → ℝ :=
  ∑ F, ν F • hybStep s γ S₁ S₂ F

theorem forestDist_cycle (γ ℓ : ℝ) (S₁ S₂ : Side X) (N : Net X) :
    (Net.cycle γ S₁ S₂ ℓ N).forestDist s =
      cycleStep s γ S₁ S₂ (N.forestDist s ᵥ* kingmanTransition ℓ) := by
  ext G
  simp only [Net.forestDist, cycleStep, hybStep, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem cycleStep_add (γ : ℝ) (S₁ S₂ : Side X) (ν ν' : Finset (Finset L) → ℝ) :
    cycleStep s γ S₁ S₂ (ν + ν') = cycleStep s γ S₁ S₂ ν + cycleStep s γ S₁ S₂ ν' := by
  simp only [cycleStep, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem cycleStep_smul (γ c : ℝ) (S₁ S₂ : Side X) (ν : Finset (Finset L) → ℝ) :
    cycleStep s γ S₁ S₂ (c • ν) = c • cycleStep s γ S₁ S₂ ν := by
  simp only [cycleStep, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem cycleStep_single (γ : ℝ) (S₁ S₂ : Side X) (F : Finset (Finset L)) :
    cycleStep s γ S₁ S₂ (Pi.single F 1) = hybStep s γ S₁ S₂ F := by
  unfold cycleStep
  rw [Finset.sum_eq_single F (fun G _ hG => by rw [Pi.single_eq_of_ne hG, zero_smul])
    (fun h => absurd (mem_univ F) h), Pi.single_eq_same, one_smul]

/-- One root at the hybrid node. -/
theorem hybStep_one (γ : ℝ) (S₁ S₂ : Side X) {F : Finset (Finset L)} {A : Finset L}
    (hF : roots F = {A}) (hb : forestBelow F {A} = F) :
    hybStep s γ S₁ S₂ F =
      γ • forestUnion (S₁.forestDist s F) (S₂.forestDist s ∅) +
        (1 - γ) • forestUnion (S₁.forestDist s ∅) (S₂.forestDist s F) := by
  have h0 : forestBelow F ∅ = ∅ := by
    ext B
    simp [forestBelow]
  have hpow : ({A} : Finset (Finset L)).powerset = {∅, {A}} := by
    ext S
    simp [subset_singleton_iff]
  unfold hybStep
  rw [hF, hpow, Finset.sum_pair (singleton_nonempty A).ne_empty.symm]
  simp only [card_singleton, sdiff_self, bot_eq_empty, card_empty, pow_one, pow_zero, mul_one,
    one_mul, Finset.sdiff_empty, hb, h0]
  rw [add_comm]

/-- Two roots at the hybrid node. -/
theorem hybStep_two (γ : ℝ) (S₁ S₂ : Side X) {F : Finset (Finset L)} {A B : Finset L}
    (hAB : A ≠ B) (hF : roots F = {A, B}) (hb : forestBelow F {A, B} = F) :
    hybStep s γ S₁ S₂ F =
      (γ ^ 2) • forestUnion (S₁.forestDist s F) (S₂.forestDist s ∅) +
      (γ * (1 - γ)) • forestUnion (S₁.forestDist s (forestBelow F {A}))
        (S₂.forestDist s (forestBelow F {B})) +
      (γ * (1 - γ)) • forestUnion (S₁.forestDist s (forestBelow F {B}))
        (S₂.forestDist s (forestBelow F {A})) +
      ((1 - γ) ^ 2) • forestUnion (S₁.forestDist s ∅) (S₂.forestDist s F) := by
  have h0 : forestBelow F ∅ = ∅ := by
    ext C
    simp [forestBelow]
  have hpow : ({A, B} : Finset (Finset L)).powerset = {∅, {A}, {B}, {A, B}} := by
    ext S
    simp only [mem_powerset, mem_insert, mem_singleton]
    constructor
    · intro hS
      by_cases ha : A ∈ S <;> by_cases hb' : B ∈ S
      · right; right; right
        exact Subset.antisymm hS (insert_subset ha (singleton_subset_iff.2 hb'))
      · right; left
        ext C
        constructor
        · intro hC
          rcases mem_insert.1 (hS hC) with rfl | h
          · simp
          · rw [mem_singleton] at h
            exact absurd (h ▸ hC) hb'
        · intro hC
          rw [mem_singleton] at hC
          exact hC ▸ ha
      · right; right; left
        ext C
        constructor
        · intro hC
          rcases mem_insert.1 (hS hC) with rfl | h
          · exact absurd hC ha
          · exact h
        · intro hC
          rw [mem_singleton] at hC
          exact hC ▸ hb'
      · left
        ext C
        simp only [notMem_empty, iff_false]
        intro hC
        rcases mem_insert.1 (hS hC) with rfl | h
        · exact ha hC
        · rw [mem_singleton] at h
          exact hb' (h ▸ hC)
    · rintro (rfl | rfl | rfl | rfl)
      · exact empty_subset _
      · exact singleton_subset_iff.2 (mem_insert_self _ _)
      · exact singleton_subset_iff.2 (mem_insert_of_mem (mem_singleton_self _))
      · exact Subset.rfl
  have hA1 : ({A, B} : Finset (Finset L)) \ {A} = {B} := by
    ext C; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · rintro rfl; exact ⟨Or.inr rfl, fun h => hAB h.symm⟩
  have hB1 : ({A, B} : Finset (Finset L)) \ {B} = {A} := by
    ext C; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · rintro rfl; exact ⟨Or.inl rfl, hAB⟩
  have hne1 : (∅ : Finset (Finset L)) ∉ ({{A}, {B}, {A, B}} : Finset (Finset (Finset L))) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(singleton_nonempty A).ne_empty.symm, (singleton_nonempty B).ne_empty.symm,
      (insert_nonempty A {B}).ne_empty.symm⟩
  have hne2 : ({A} : Finset (Finset L)) ∉ ({{B}, {A, B}} : Finset (Finset (Finset L))) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => hAB (singleton_injective h), fun h => ?_⟩
    have : B ∈ ({A} : Finset (Finset L)) := h ▸ mem_insert_of_mem (mem_singleton_self B)
    exact hAB (mem_singleton.1 this).symm
  have hne3 : ({B} : Finset (Finset L)) ≠ {A, B} := by
    intro h
    have : A ∈ ({B} : Finset (Finset L)) := h ▸ mem_insert_self A {B}
    exact hAB (mem_singleton.1 this)
  unfold hybStep
  rw [hF, hpow, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
  simp only [card_empty, card_singleton, sdiff_empty, sdiff_self, bot_eq_empty, pow_zero, pow_one,
    one_mul, mul_one, h0, hb, hA1, hB1, card_pair hAB]
  abel

end Rules

/-- `hybStep_one` with a decidable hypothesis. -/
theorem hybStep_of_one {X : Type u} [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]
    (s : L → X) (γ : ℝ) (S₁ S₂ : Side X) (F : Finset (Finset L))
    (h : #(roots F) = 1) (hb : forestBelow F (roots F) = F) :
    hybStep s γ S₁ S₂ F =
      γ • forestUnion (S₁.forestDist s F) (S₂.forestDist s ∅) +
        (1 - γ) • forestUnion (S₁.forestDist s ∅) (S₂.forestDist s F) := by
  obtain ⟨A, hA⟩ := Finset.card_eq_one.1 h
  rw [hA] at hb
  exact hybStep_one s γ S₁ S₂ hA hb

/-- `hybStep_two` for a forest of two roots, with decidable hypotheses. -/
theorem hybStep_pair {X : Type u} [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]
    (s : L → X) (γ : ℝ) (S₁ S₂ : Side X) (A B : Finset L)
    (hAB : A ≠ B) (hF : roots ({A, B} : Finset (Finset L)) = {A, B})
    (hb : forestBelow ({A, B} : Finset (Finset L)) {A, B} = {A, B}) :
    hybStep s γ S₁ S₂ {A, B} =
      (γ ^ 2) • forestUnion (S₁.forestDist s {A, B}) (S₂.forestDist s ∅) +
      (γ * (1 - γ)) • forestUnion (S₁.forestDist s (forestBelow {A, B} {A}))
        (S₂.forestDist s (forestBelow {A, B} {B})) +
      (γ * (1 - γ)) • forestUnion (S₁.forestDist s (forestBelow {A, B} {B}))
        (S₂.forestDist s (forestBelow {A, B} {A})) +
      ((1 - γ) ^ 2) • forestUnion (S₁.forestDist s ∅) (S₂.forestDist s {A, B}) :=
  hybStep_two s γ S₁ S₂ hAB hF hb

/-- No lineage at the hybrid node. -/
theorem hybStep_empty {X : Type u} [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]
    (s : L → X) (γ : ℝ) (S₁ S₂ : Side X) :
    hybStep s γ S₁ S₂ (∅ : Finset (Finset L)) =
      forestUnion (S₁.forestDist s ∅) (S₂.forestDist s ∅) := by
  have h0 : forestBelow (∅ : Finset (Finset L)) ∅ = ∅ := by
    ext C
    simp [forestBelow]
  simp [hybStep, roots_empty, h0]

/-- The lineages sampled from a taxon, for four taxa `a, b, c, e`. -/
theorem sampledAt_vec {X : Type*} [DecidableEq X] (a b c e x : X) :
    sampledAt ![a, b, c, e] x =
      (if a = x then {{0}} else ∅) ∪ (if b = x then {{1}} else ∅) ∪
        (if c = x then {{2}} else ∅) ∪ (if e = x then {{3}} else ∅) := by
  ext C
  simp only [sampledAt, mem_image, mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨l, hl, rfl⟩
    fin_cases l <;> simp_all
  · intro h
    rcases h with ((h | h) | h) | h <;> split_ifs at h with hx <;> simp at h <;> subst h
    · exact ⟨0, by simpa using hx, rfl⟩
    · exact ⟨1, by simpa using hx, rfl⟩
    · exact ⟨2, by simpa using hx, rfl⟩
    · exact ⟨3, by simpa using hx, rfl⟩

/-! ### Three lineages together

Once three of the four lineages are together and uncoalesced, the rest of the process treats them
alike (`Phylogenetics.NiceKernel.score`). A forest of at least three roots is therefore followed,
in the computations, as a chain: the point mass at it, followed by edges and by unions with
independent forests of the other lineages, whose expected score is the score of the forest. -/

/-- A step after three lineages are together: an edge of length `t`, or the union with the
forest `E` of other lineages. -/
inductive Step
  | edge (t : ℝ)
  | union (E : Forest4)

/-- The kernel of a step. -/
def Step.kernel : Step → Matrix Forest4 Forest4 ℝ
  | .edge t => kingmanTransition t
  | .union E => unionKernel (Pi.single E 1)

/-- The lineages that a step adds. -/
def Step.added : Step → Finset (Fin 4)
  | .edge _ => ∅
  | .union E => lineages E

/-- The point mass at `F`, followed by the steps `l`. -/
def chainOf (F : Forest4) (l : List Step) : Forest4 → ℝ :=
  Pi.single F 1 ᵥ* (l.map Step.kernel).prod

/-- The steps of a chain are allowed: each union adds a good forest of lineages that are not yet
there. -/
def ChainOK (seen : Finset (Fin 4)) : List Step → Prop
  | [] => True
  | .edge _ :: l => ChainOK seen l
  | .union E :: l => IsGoodForest E ∧ Disjoint (lineages E) seen ∧ ChainOK (seen ∪ lineages E) l

theorem chainOf_nil (F : Forest4) : chainOf F [] = Pi.single F 1 := by
  simp [chainOf]

theorem chainOf_append (F : Forest4) (l : List Step) (x : Step) :
    chainOf F (l ++ [x]) = chainOf F l ᵥ* x.kernel := by
  simp only [chainOf, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, vecMul_vecMul]

/-- A forest of at least three roots, along an edge, starts a chain. -/
theorem single_kT_of_three (F : Forest4) (_h : 3 ≤ #(roots F)) (t : ℝ) :
    Pi.single F 1 ᵥ* kingmanTransition t = chainOf F [.edge t] := by
  simp [chainOf, Step.kernel]

theorem chainOf_kT (F : Forest4) (l : List Step) (t : ℝ) :
    chainOf F l ᵥ* kingmanTransition t = chainOf F (l ++ [.edge t]) := by
  rw [chainOf_append]
  rfl

theorem forestUnion_chainOf_single (F : Forest4) (l : List Step) (E : Forest4) :
    forestUnion (chainOf F l) (Pi.single E 1) = chainOf F (l ++ [.union E]) := by
  rw [chainOf_append, forestUnion_eq_vecMul]
  rfl

theorem forestUnion_single_chainOf (F : Forest4) (l : List Step) (E : Forest4) :
    forestUnion (Pi.single E 1) (chainOf F l) = chainOf F (l ++ [.union E]) := by
  rw [forestUnion_comm, forestUnion_chainOf_single]

private theorem chain_nice (seen : Finset (Fin 4)) :
    ∀ l : List Step, ChainOK seen l →
      ∃ S, NiceKernel S (l.map Step.kernel).prod ∧ Disjoint S seen
  | [], _ => ⟨∅, by simpa using niceKernel_one, disjoint_empty_left _⟩
  | .edge t :: l, h => by
      obtain ⟨S, hS, hd⟩ := chain_nice seen l h
      refine ⟨∅ ∪ S, ?_, by simpa using hd⟩
      simp only [List.map_cons, List.prod_cons]
      exact (niceKernel_kingmanTransition t).mul hS (disjoint_empty_left _)
  | .union E :: l, ⟨hE, hdE, h⟩ => by
      obtain ⟨S, hS, hd⟩ := chain_nice (seen ∪ lineages E) l h
      refine ⟨lineages E ∪ S, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons]
        refine (niceKernel_unionKernel (by simp) fun E' hE' => ?_).mul hS ?_
        · have : E' = E := by
            by_contra hne
            exact hE' (Pi.single_eq_of_ne hne _)
          subst this
          exact ⟨hE, rfl⟩
        · exact (disjoint_union_right.1 hd).2.symm
      · exact disjoint_union_left.2 ⟨hdE, (disjoint_union_right.1 hd).1⟩

/-- The expected score of a chain started by a good forest of at least three lineages is the score
of that forest. -/
theorem escore_chainOf (F : Forest4) (l : List Step) (hF : IsGoodForest F)
    (h3 : 3 ≤ #(lineages F)) (hl : ChainOK (lineages F) l) :
    escore (chainOf F l) = quartetScore F := by
  obtain ⟨S, hS, hd⟩ := chain_nice (lineages F) l hl
  unfold escore chainOf
  simp only [single_one_vecMul]
  exact hS.score hF hd.symm h3

/-! ### Decidability of the conditions on explicit forests -/

section Decide

variable {L : Type*} [Fintype L] [DecidableEq L]

instance decIsForest (F : Finset (Finset L)) : Decidable (IsForest F) := by
  unfold IsForest; infer_instance

instance decIsBinaryForest (F : Finset (Finset L)) : Decidable (IsBinaryForest F) := by
  unfold IsBinaryForest; infer_instance

instance decIsGoodForest (F : Finset (Finset L)) : Decidable (IsGoodForest F) := by
  unfold IsGoodForest; infer_instance

end Decide

theorem chainOK_nil (seen : Finset (Fin 4)) : ChainOK seen [] ↔ True := Iff.rfl

theorem chainOK_edge (seen : Finset (Fin 4)) (t : ℝ) (l : List Step) :
    ChainOK seen (.edge t :: l) ↔ ChainOK seen l := Iff.rfl

theorem chainOK_union (seen : Finset (Fin 4)) (E : Forest4) (l : List Step) :
    ChainOK seen (.union E :: l) ↔
      IsGoodForest E ∧ Disjoint (lineages E) seen ∧ ChainOK (seen ∪ lineages E) l := Iff.rfl

/-- The rules of this module, as a `simp` call: the forest at the root of a network term, as a
combination of point masses and chains, and then its expected score. -/
macro "cf_compute" : tactic => `(tactic|
  simp +decide (disch := first
      | decide
      | (simp only [chainOK_nil, chainOK_edge, chainOK_union, and_true]; decide)) only
    [forestDist_tree, forestDist_leaf, forestDist_cycle, sideForestDist_node, sideForestDist_hyb,
    sampledAt_vec, Matrix.add_vecMul, Matrix.smul_vecMul, forestUnion_add_left,
    forestUnion_add_right', forestUnion_smul_left, forestUnion_smul_right',
    forestUnion_single_single, single_kT_of_le_one, single_kT_of_two, single_kT_of_three,
    chainOf_kT, forestUnion_chainOf_single, forestUnion_single_chainOf, cycleStep_add,
    cycleStep_smul, cycleStep_single, hybStep_of_one, hybStep_pair, hybStep_empty, escore_add,
    escore_smul, escore_single, escore_chainOf, List.nil_append, List.cons_append, ite_true,
    ite_false, Finset.singleton_union, Finset.insert_union, Finset.union_empty,
    Finset.empty_union])

/-- Evaluates the scores of explicit forests. -/
macro "cf_scores" : tactic => `(tactic|
  simp +decide only [quartetScore, lineages, Finset.sup_insert, Finset.sup_singleton, id,
    Finset.sup_empty, Finset.bot_eq_empty, Finset.union_empty, ite_true, ite_false])

/-- Clears the exponentials: `exp` of sums and differences as products and quotients, then
`field_simp` and `ring`. -/
macro "cf_algebra" : tactic => `(tactic|
  (simp only [neg_add, neg_sub, neg_neg, sub_eq_add_neg, Real.exp_add, Real.exp_neg]
   field_simp
   ring))

/-- Proves `N.quartetCF a b c e = f` for an explicit network term `N` of `Phylogenetics` with
distinct leaves, by `quartetCF_eq_escore'` at the root of `N`, `cf_compute`, `cf_scores` and
`cf_algebra`. -/
macro "cf_prove" : tactic => `(tactic|
  (rw [quartetCF_eq_escore' _ (by simp [Phylogenetics.Net.leaves, Phylogenetics.Side.leaves]) _
      (self_mem_subnets _) _ _ _ _
      (by intro l; fin_cases l <;>
        simp [Phylogenetics.Net.taxa, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves])
      (by simp [Phylogenetics.Net.taxa, Phylogenetics.Net.leaves, Phylogenetics.Side.leaves]
          decide)]
   cf_compute
   cf_scores
   cf_algebra))

end External.AllmanDegnanRhodes2011
