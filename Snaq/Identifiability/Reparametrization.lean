module

public import Snaq.Identifiability.Defs
public import Snaq.Components.Pairs
public import Snaq.Identifiability.GoodTriangle

/-! # The quantities that the quartet CFs of a cycle depend on (S1 Text, §3.1-3.2)

S1 Text counts "algebraically independent equations" with Macaulay2: for a good triangle "6
algebraically independent equations and 7 parameters" (§3.2), for a bad diamond II "6 parameters
are needed around the hybridization and we found only 5 algebraically independent equations" (§3.2;
§3.2 also says, for `k = 5`, that a bad diamond II "originally provided 6 algebraically independent
equations", which contradicts the count of 5). The informative quartet CFs of these cycles are
functions of six, respectively five, explicit quantities of the parameters
(`Snaq.threeCycle_reparam`, `Snaq.badDiamond2_reparam`); with one parameter fixed the parameters are
determined up to finitely many choices (`Snaq.goodTriangle_two_to_one`) or uniquely
(`Snaq.badDiamond2_identifiable`), so these quantities are independent and the counts are six and
five. S1 Text, §3.2, also says that in a bad diamond I the edges to the components of one taxon and
the hybrid edges are "irrelevant and obviously non-identifiable" (`Snaq.badDiamond1_irrelevant`). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real

universe u

local notation "PNet" => Phylogenetics.Net

variable {X : Type u} [DecidableEq X]

/-! ### Cycles of the same components -/

/-- Two cycles of the same components have the same size. -/
theorem reparam_size_eq {N N₂ : PNet X} {Ω : N.Cycle} {Ω₂ : N₂.Cycle}
    (hc : Ω₂.components = Ω.components) : Ω₂.size = Ω.size := by
  simp only [Net.Cycle.size, hc]

/-- Two cycles of the same components have the same component at each position. -/
theorem reparam_component_eq {N N₂ : PNet X} {Ω : N.Cycle} {Ω₂ : N₂.Cycle}
    (hc : Ω₂.components = Ω.components) (i : ℕ) : Ω₂.component i = Ω.component i := by
  simp only [Net.Cycle.component, hc]

/-- **A pair of taxa in a component.** If the component at position `i` of `Ω` has two taxa or
more, it has two distinct taxa `a, b` such that, if two of the four distinct taxa `x l`, `x l'`
(`l < l'`) lie at position `i`, then `a = x l` and `b = x l'`. -/
theorem reparam_exists_pair {N : PNet X} (Ω : N.Cycle) (x : Fin 4 → X)
    (hx : Function.Injective x) (pos : Fin 4 → ℕ) (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) (i : ℕ) (hn : 2 ≤ #(Ω.component i)) :
    ∃ a b, a ∈ Ω.component i ∧ b ∈ Ω.component i ∧ a ≠ b ∧
      ∀ l l', l < l' → pos l = i → pos l' = i → a = x l ∧ b = x l' := by
  by_cases h2 : #(univ.filter fun l => pos l = i) = 2
  · obtain ⟨u, u', huu, hT⟩ := exists_lt_of_card_eq_two h2
    have hat : ∀ l, pos l = i ↔ l = u ∨ l = u' := fun l => by
      have : l ∈ (univ.filter fun l => pos l = i) ↔ l ∈ ({u, u'} : Finset (Fin 4)) := by rw [hT]
      simpa using this
    have hu := (hat u).2 (Or.inl rfl)
    have hu' := (hat u').2 (Or.inr rfl)
    refine ⟨x u, x u', hu ▸ hmem u, hu' ▸ hmem u', hx.ne huu.ne, fun l l' hll hl hl' => ?_⟩
    rcases (hat l).1 hl with rfl | rfl <;> rcases (hat l').1 hl' with rfl | rfl
    · exact absurd hll (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd (hll.trans huu) (lt_irrefl _)
    · exact absurd hll (lt_irrefl _)
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hn
    refine ⟨a, b, ha, hb, hab, fun l l' hll hl hl' => absurd ?_ h2⟩
    have hsub : ({l, l'} : Finset (Fin 4)) ⊆ univ.filter fun l => pos l = i := by
      intro m hm
      rcases mem_insert.1 hm with rfl | hm
      · exact mem_filter.2 ⟨mem_univ _, hl⟩
      · rw [mem_singleton.1 hm]
        exact mem_filter.2 ⟨mem_univ _, hl'⟩
    have := card_le_card hsub
    rw [card_pair hll.ne] at this
    exact le_antisymm (htwo i) this

/-! ### A 3-cycle -/

/-- **A 3-cycle: the CFs are functions of six quantities** (`snaq:parK`; S1 Text, §3.2, "If `n ≥ 6`
and `nᵢ ≥ 2` for all `i = 0, 1, 2` ... we have 6 algebraically independent equations and 7
parameters"). Two networks with 3-cycles of the same components, each with two taxa or more, whose
quantities `Snaq.threeCycleE` (the six informative quantities of a 3-cycle) agree for every choice of
a pair of distinct taxa in each component, have
the same CF on every set of four taxa with at most two in each component. -/
theorem threeCycle_reparam (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup) (N₂ : PNet X)
    (Ω₂ : N₂.Cycle) (hN₂ : N₂.leaves.Nodup) (hk : Ω.size = 3) (hc : Ω₂.components = Ω.components)
    (hn : ∀ i < 3, 2 ≤ #(Ω.component i))
    (hE : ∀ h ∈ Ω.component 0, ∀ h' ∈ Ω.component 0, ∀ u ∈ Ω.component 1, ∀ u' ∈ Ω.component 1,
      ∀ w ∈ Ω.component 2, ∀ w' ∈ Ω.component 2, h ≠ h' → u ≠ u' → w ≠ w' →
      threeCycleE Ω₂.γ (exp (-Ω₂.edgeLen 0)) (exp (-Ω₂.edgeLen 1)) (exp (-Ω₂.edgeLen 2))
          (cyclePairSep Ω₂ 0 h h') (cyclePairSep Ω₂ 1 u u') (cyclePairSep Ω₂ 2 w w') =
        threeCycleE Ω.γ (exp (-Ω.edgeLen 0)) (exp (-Ω.edgeLen 1)) (exp (-Ω.edgeLen 2))
          (cyclePairSep Ω 0 h h') (cyclePairSep Ω 1 u u') (cyclePairSep Ω 2 w w'))
    (x : Fin 4 → X) (hx : Function.Injective x) (pos : Fin 4 → ℕ) (hpos : ∀ l, pos l < 3)
    (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = N₂.quartetCF (x 0) (x 1) (x 2) (x 3) := by
  -- a pair of distinct taxa `a i, b i` in each component, the pair of `x` where there is one
  have hpair : ∀ i, ∃ a b : X, i < 3 → a ∈ Ω.component i ∧ b ∈ Ω.component i ∧ a ≠ b ∧
      ∀ l l', l < l' → pos l = i → pos l' = i → a = x l ∧ b = x l' := fun i => by
    by_cases hi : i < 3
    · obtain ⟨a, b, h⟩ := reparam_exists_pair Ω x hx pos hmem htwo i (hn i hi)
      exact ⟨a, b, fun _ => h⟩
    · exact ⟨x 0, x 0, fun h => absurd h hi⟩
  choose a b hab using hpair
  have hπ : ∀ (M : PNet X) (Θ : M.Cycle), ∀ l l', l < l' → pos l = pos l' →
      (fun i => cyclePairSep Θ i (a i) (b i)) (pos l) = cyclePairSep Θ (pos l) (x l) (x l') := by
    intro M Θ l l' hll hpp
    obtain ⟨e, e'⟩ := (hab (pos l) (hpos l)).2.2.2 l l' hll rfl hpp.symm
    show cyclePairSep Θ (pos l) (a (pos l)) (b (pos l)) = _
    rw [e, e']
  have hsz := reparam_size_eq hc
  rw [quartetCF_eq_pairCycleCF N hN Ω x hx pos (fun l => hk ▸ hpos l) hmem htwo
      (fun i => cyclePairSep Ω i (a i) (b i)) (hπ N Ω),
    quartetCF_eq_pairCycleCF N₂ hN₂ Ω₂ x hx pos (fun l => hsz ▸ hk ▸ hpos l)
      (fun l => reparam_component_eq hc _ ▸ hmem l) htwo
      (fun i => cyclePairSep Ω₂ i (a i) (b i)) (hπ N₂ Ω₂), hsz, hk,
    pairCycleCF_three _ _ _ _ hpos htwo, pairCycleCF_three _ _ _ _ hpos htwo]
  obtain ⟨ha₀, hb₀, hab₀, -⟩ := hab 0 (by norm_num)
  obtain ⟨ha₁, hb₁, hab₁, -⟩ := hab 1 (by norm_num)
  obtain ⟨ha₂, hb₂, hab₂, -⟩ := hab 2 (by norm_num)
  exact congrArg (threePairCF pos)
    (hE _ ha₀ _ hb₀ _ ha₁ _ hb₁ _ ha₂ _ hb₂ hab₀ hab₁ hab₂).symm

/-- The five quantities of a bad diamond II (S1 Text, §3.2): with one taxon at each of the positions
`1, 2, 3` and the separation `p₀` of a pair of taxa below the hybrid node, the composites
`γ(1 - x₁)`, `(1-γ)(1 - x₂)` of the single-taxon quartets (`x m = e^{-w_m}`) and `(3/2)(1 - CF)` of
the split `h h' | i j` for the pairs of positions `(i, j) = (1, 2), (1, 3), (2, 3)`. -/
def badDiamond2E (γ : ℝ) (x : ℕ → ℝ) (p₀ : ℝ) : Fin 5 → ℝ :=
  ![γ * (1 - x 1), (1 - γ) * (1 - x 2),
    p₀ * (γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 2 * x 3 + γ * (1 - γ) * (3 - x 1)),
    p₀ * (γ ^ 2 * x 0 + (1 - γ) ^ 2 * x 3 + γ * (1 - γ) * (3 - x 1 * x 2)),
    p₀ * (γ ^ 2 * x 0 * x 1 + (1 - γ) ^ 2 * x 3 + γ * (1 - γ) * (3 - x 2))]

/-- **A bad diamond II: the CFs are functions of five quantities** (`snaq:parK`; S1 Text, §3.2, "6
parameters are needed around the hybridization and we found only 5 algebraically independent
equations"). Two bad diamonds II with cycles of the same components whose quantities
`badDiamond2E` agree for every pair of taxa below the hybrid node have the same CF on every set of
four taxa with at most two in each component. -/
theorem badDiamond2_reparam (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup) (N₂ : PNet X)
    (Ω₂ : N₂.Cycle) (hN₂ : N₂.leaves.Nodup) (hk : Ω.size = 4) (h1 : #(Ω.component 1) = 1)
    (h2 : #(Ω.component 2) = 1) (h3 : #(Ω.component 3) = 1)
    (hc : Ω₂.components = Ω.components)
    (hE : ∀ h ∈ Ω.component 0, ∀ h' ∈ Ω.component 0, h ≠ h' →
      badDiamond2E Ω₂.γ (fun m => exp (-Ω₂.edgeLen m)) (cyclePairSep Ω₂ 0 h h') =
        badDiamond2E Ω.γ (fun m => exp (-Ω.edgeLen m)) (cyclePairSep Ω 0 h h'))
    (x : Fin 4 → X) (hx : Function.Injective x) (pos : Fin 4 → ℕ) (hpos : ∀ l, pos l < 4)
    (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) = N₂.quartetCF (x 0) (x 1) (x 2) (x 3) := by
  sorry

/-- **A bad diamond I: the irrelevant lengths are not identifiable** (`snaq:irrelevant`; S1 Text,
§3.2, "For a bad diamond I ... `t₁₀`, `t₁₂` and `t₁₃` are irrelevant and obviously non-identifiable
... the hybrid branch lengths `t₂` and `t₃` are also irrelevant"). For a bad diamond I under A1,
changing the child edge of the hybrid node (`t₁₃`) or the hybrid edges (`t₂`, `t₃`) gives a network
of the same shape under A1 with the same quartet CFs. -/
theorem badDiamond1_irrelevant (N : PNet X) (Ω : N.Cycle) (hA : A1 N) (hk : Ω.size = 4)
    (h0 : #(Ω.component 0) = 1) (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1) :
    (∃ (N₂ : PNet X) (Ω₂ : N₂.Cycle), Net.SameShape N N₂ ∧ A1 N₂ ∧
      Ω₂.components = Ω.components ∧ SameCFs N N₂ ∧ Ω₂.ℓ ≠ Ω.ℓ) ∧
    ∃ (N₂ : PNet X) (Ω₂ : N₂.Cycle), Net.SameShape N N₂ ∧ A1 N₂ ∧
      Ω₂.components = Ω.components ∧ SameCFs N N₂ ∧ Ω₂.edgeLen 0 ≠ Ω.edgeLen 0 ∧
      Ω₂.edgeLen 3 ≠ Ω.edgeLen 3 := by
  sorry

end Snaq
