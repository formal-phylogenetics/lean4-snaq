module

public import Snaq.Bridge.Cycles
public import Snaq.Identifiability.Defs

/-! # A1, detection and identifiability on the Challenge's networks

The Challenge restates on `Snaq.Net` the assumption A1 and the notions of detectable and
identifiable hybridizations, which `Snaq.Identifiability.Defs` defines on `Phylogenetics.Net`. This
module proves that `Snaq.Net.toPhylo` and `Snaq.Net.Cycle.toPhylo` carry each to its counterpart:
`Snaq.Net.a1_toPhylo`, `Snaq.Net.a1Pos_toPhylo`, `Snaq.Net.stochastic_toPhylo`,
`Snaq.Net.a1Without_toPhylo`, `Snaq.Net.sameShape_toPhylo`, `Snaq.Net.sameCFs_toPhylo`,
`Snaq.Net.detectable_toPhylo`, `Snaq.Net.undetectable_toPhylo` and
`Snaq.Net.notIdentifiable_toPhylo`. The quantifiers over networks and cycles of the definitions
correspond because both maps are bijections. -/

@[expose] public noncomputable section

namespace Snaq

universe u

variable {X : Type u}

/-! ### Edge lengths -/

mutual
theorem Net.edgesA1_toPhylo : ∀ N : Net X, Net.EdgesA1 N.toPhylo ↔ N.Lengths (0 < ·) (0 ≤ ·)
  | .leaf _ => Iff.rfl
  | .tree _ N₁ _ N₂ => by
      simp only [Net.toPhylo, Net.EdgesA1, Net.Lengths, Net.edgesA1_toPhylo N₁,
        Net.edgesA1_toPhylo N₂]
  | .cycle _ S₁ S₂ _ N => by
      simp only [Net.toPhylo, Net.EdgesA1, Net.Lengths, Side.edgesA1_toPhylo S₁,
        Side.edgesA1_toPhylo S₂, Net.edgesA1_toPhylo N]

theorem Side.edgesA1_toPhylo : ∀ S : Side X, Side.EdgesA1 S.toPhylo ↔ S.Lengths (0 < ·) (0 ≤ ·)
  | .hyb _ => Iff.rfl
  | .node _ _ N S => by
      simp only [Side.toPhylo, Side.EdgesA1, Side.Lengths, Net.edgesA1_toPhylo N,
        Side.edgesA1_toPhylo S]
end

mutual
theorem Net.edgesPos_toPhylo : ∀ N : Net X, Net.EdgesPos N.toPhylo ↔ N.Lengths (0 < ·) (0 < ·)
  | .leaf _ => Iff.rfl
  | .tree _ N₁ _ N₂ => by
      simp only [Net.toPhylo, Net.EdgesPos, Net.Lengths, Net.edgesPos_toPhylo N₁,
        Net.edgesPos_toPhylo N₂]
  | .cycle _ S₁ S₂ _ N => by
      simp only [Net.toPhylo, Net.EdgesPos, Net.Lengths, Side.edgesPos_toPhylo S₁,
        Side.edgesPos_toPhylo S₂, Net.edgesPos_toPhylo N]

theorem Side.edgesPos_toPhylo : ∀ S : Side X, Side.EdgesPos S.toPhylo ↔ S.Lengths (0 < ·) (0 < ·)
  | .hyb _ => Iff.rfl
  | .node _ _ N S => by
      simp only [Side.toPhylo, Side.EdgesPos, Side.Lengths, Net.edgesPos_toPhylo N,
        Side.edgesPos_toPhylo S]
end

mutual
theorem Net.edgesNonneg_toPhylo :
    ∀ N : Net X, Net.EdgesNonneg N.toPhylo ↔ N.Lengths (0 ≤ ·) (0 ≤ ·)
  | .leaf _ => Iff.rfl
  | .tree _ N₁ _ N₂ => by
      simp only [Net.toPhylo, Net.EdgesNonneg, Net.Lengths, Net.edgesNonneg_toPhylo N₁,
        Net.edgesNonneg_toPhylo N₂]
  | .cycle _ S₁ S₂ _ N => by
      simp only [Net.toPhylo, Net.EdgesNonneg, Net.Lengths, Side.edgesNonneg_toPhylo S₁,
        Side.edgesNonneg_toPhylo S₂, Net.edgesNonneg_toPhylo N]

theorem Side.edgesNonneg_toPhylo :
    ∀ S : Side X, Side.EdgesNonneg S.toPhylo ↔ S.Lengths (0 ≤ ·) (0 ≤ ·)
  | .hyb _ => Iff.rfl
  | .node _ _ N S => by
      simp only [Side.toPhylo, Side.EdgesNonneg, Side.Lengths, Net.edgesNonneg_toPhylo N,
        Side.edgesNonneg_toPhylo S]
end

/-! ### The root and the cycles of a network -/

theorem Net.noRootTwoCycle_toPhylo (N : Net X) :
    Snaq.NoRootTwoCycle N.toPhylo ↔ N.NoRootTwoCycle := by
  constructor
  · intro h γ a b ℓ B e
    exact h γ a b ℓ B.toPhylo (congrArg Net.toPhylo e)
  · intro h γ a b ℓ B e
    obtain ⟨B, rfl⟩ := Net.toPhylo_surjective B
    exact h γ a b ℓ B
      (Net.toPhylo_injective (show N.toPhylo = (Net.cycle γ (.hyb a) (.hyb b) ℓ B).toPhylo from e))

/-- A property of the inheritance probabilities of the cycles of `N` holds for those of its network
of `Phylogenetics`, and conversely. -/
theorem Net.forall_cycle_toPhylo (N : Net X) (P : ℝ → Prop) :
    (∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.toPhylo.subnets → P γ) ↔
      ∀ γ S₁ S₂ ℓ B, Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → P γ := by
  constructor
  · intro h γ S₁ S₂ ℓ B hm
    exact h γ S₁.toPhylo S₂.toPhylo ℓ B.toPhylo ((Net.mem_subnets_toPhylo _ N).2 hm)
  · intro h γ S₁ S₂ ℓ B hm
    obtain ⟨S₁, rfl⟩ := Side.toPhylo_surjective S₁
    obtain ⟨S₂, rfl⟩ := Side.toPhylo_surjective S₂
    obtain ⟨B, rfl⟩ := Net.toPhylo_surjective B
    exact h γ S₁ S₂ ℓ B ((Net.mem_subnets_toPhylo (Net.cycle γ S₁ S₂ ℓ B) N).1 hm)

theorem Net.a1_toPhylo (N : Net X) : Snaq.A1 N.toPhylo ↔ N.A1 := by
  unfold Snaq.A1 Net.A1
  rw [Net.leaves_toPhylo, Net.noRootTwoCycle_toPhylo, Net.edgesA1_toPhylo,
    Net.forall_cycle_toPhylo N fun γ => 0 < γ ∧ γ < 1]

theorem Net.a1Pos_toPhylo (N : Net X) : Snaq.A1Pos N.toPhylo ↔ N.A1Pos := by
  unfold Snaq.A1Pos Net.A1Pos
  rw [Net.leaves_toPhylo, Net.noRootTwoCycle_toPhylo, Net.edgesPos_toPhylo,
    Net.forall_cycle_toPhylo N fun γ => 0 < γ ∧ γ < 1]

theorem Net.stochastic_toPhylo (N : Net X) : Snaq.Stochastic N.toPhylo ↔ N.Stochastic := by
  unfold Snaq.Stochastic Net.Stochastic
  rw [Net.leaves_toPhylo, Net.noRootTwoCycle_toPhylo, Net.edgesNonneg_toPhylo,
    Net.forall_cycle_toPhylo N fun γ => 0 ≤ γ ∧ γ ≤ 1]

theorem Net.a1Without_toPhylo (N : Net X) (Ω : N.Cycle) :
    Snaq.A1Without N.toPhylo Ω.toPhylo ↔ N.A1Without Ω := by
  unfold Snaq.A1Without Net.A1Without
  rw [Net.leaves_toPhylo, Net.noRootTwoCycle_toPhylo, Net.edgesA1_toPhylo, Net.Cycle.γ_toPhylo]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  constructor
  · intro h γ S₁ S₂ ℓ B hm hne
    exact h γ S₁.toPhylo S₂.toPhylo ℓ B.toPhylo ((Net.mem_subnets_toPhylo _ N).2 hm)
      fun e => hne (Net.toPhylo_injective
        (show (Net.cycle γ S₁ S₂ ℓ B).toPhylo = Ω.top.toPhylo from e))
  · intro h γ S₁ S₂ ℓ B hm hne
    obtain ⟨S₁, rfl⟩ := Side.toPhylo_surjective S₁
    obtain ⟨S₂, rfl⟩ := Side.toPhylo_surjective S₂
    obtain ⟨B, rfl⟩ := Net.toPhylo_surjective B
    exact h γ S₁ S₂ ℓ B ((Net.mem_subnets_toPhylo (Net.cycle γ S₁ S₂ ℓ B) N).1 hm)
      fun e => hne (congrArg Net.toPhylo e)

/-! ### Topologies -/

mutual
theorem Net.sameShape_toPhylo :
    ∀ N N₂ : Net X, Net.SameShape N.toPhylo N₂.toPhylo ↔ N.SameTopology N₂
  | .leaf x, N₂ => by
      cases N₂ <;> simp only [Net.toPhylo] <;> constructor <;> intro h <;> cases h <;>
        constructor
  | .tree ℓ₁ N₁ ℓ₂ N₂, M => by
      cases M with
      | tree ℓ₁' M₁ ℓ₂' M₂ =>
          simp only [Net.toPhylo]
          constructor
          · intro h
            cases h with
            | tree h₁ h₂ =>
                exact .tree ((Net.sameShape_toPhylo N₁ M₁).1 h₁)
                  ((Net.sameShape_toPhylo N₂ M₂).1 h₂)
          · intro h
            cases h with
            | tree h₁ h₂ =>
                exact .tree ((Net.sameShape_toPhylo N₁ M₁).2 h₁)
                  ((Net.sameShape_toPhylo N₂ M₂).2 h₂)
      | leaf _ => simp only [Net.toPhylo]; constructor <;> intro h <;> cases h
      | cycle _ _ _ _ _ => simp only [Net.toPhylo]; constructor <;> intro h <;> cases h
  | .cycle γ S₁ S₂ ℓ N, M => by
      cases M with
      | cycle γ' S₁' S₂' ℓ' M =>
          simp only [Net.toPhylo]
          constructor
          · intro h
            cases h with
            | cycle h₁ h₂ h₃ =>
                exact .cycle ((Side.sameShape_toPhylo S₁ S₁').1 h₁)
                  ((Side.sameShape_toPhylo S₂ S₂').1 h₂) ((Net.sameShape_toPhylo N M).1 h₃)
          · intro h
            cases h with
            | cycle h₁ h₂ h₃ =>
                exact .cycle ((Side.sameShape_toPhylo S₁ S₁').2 h₁)
                  ((Side.sameShape_toPhylo S₂ S₂').2 h₂) ((Net.sameShape_toPhylo N M).2 h₃)
      | leaf _ => simp only [Net.toPhylo]; constructor <;> intro h <;> cases h
      | tree _ _ _ _ => simp only [Net.toPhylo]; constructor <;> intro h <;> cases h

theorem Side.sameShape_toPhylo :
    ∀ S S₂ : Side X, Side.SameShape S.toPhylo S₂.toPhylo ↔ S.SameTopology S₂
  | .hyb ℓ, S₂ => by
      cases S₂ <;> simp only [Side.toPhylo] <;> constructor <;> intro h <;> cases h <;>
        constructor
  | .node ℓ b N S, S' => by
      cases S' with
      | node ℓ' b' N' S' =>
          simp only [Side.toPhylo]
          constructor
          · intro h
            cases h with
            | node h₁ h₂ =>
                exact .node ((Net.sameShape_toPhylo N N').1 h₁) ((Side.sameShape_toPhylo S S').1 h₂)
          · intro h
            cases h with
            | node h₁ h₂ =>
                exact .node ((Net.sameShape_toPhylo N N').2 h₁) ((Side.sameShape_toPhylo S S').2 h₂)
      | hyb _ => simp only [Side.toPhylo]; constructor <;> intro h <;> cases h
end

/-! ### Quartet CFs, detection and identifiability -/

variable [DecidableEq X]

theorem Net.sameCFs_toPhylo (N N₂ : Net X) : Snaq.SameCFs N.toPhylo N₂.toPhylo ↔ N.SameCFs N₂ := by
  simp only [Snaq.SameCFs, Net.SameCFs, Net.taxa_toPhylo, Net.quartetCF_toPhylo]

theorem Net.detectable_toPhylo (N : Net X) (Ω : N.Cycle) :
    Snaq.Detectable N.toPhylo Ω.toPhylo ↔ N.Detectable Ω := by
  constructor
  · intro h N₂ Ω₂ hc hA hs
    exact h N₂.toPhylo Ω₂.toPhylo
      (by rw [Net.Cycle.components_toPhylo, Net.Cycle.components_toPhylo, hc])
      ((Net.a1Without_toPhylo N₂ Ω₂).2 hA) ((Net.sameCFs_toPhylo N N₂).2 hs)
  · intro h P₂ Ω₂ hc hA hs
    obtain ⟨N₂, rfl⟩ := Net.toPhylo_surjective P₂
    obtain ⟨Ω₂, rfl⟩ := Net.Cycle.toPhylo_surjective Ω₂
    rw [Net.Cycle.components_toPhylo, Net.Cycle.components_toPhylo] at hc
    exact h N₂ Ω₂ hc ((Net.a1Without_toPhylo N₂ Ω₂).1 hA) ((Net.sameCFs_toPhylo N N₂).1 hs)

theorem Net.undetectable_toPhylo (N : Net X) (Ω : N.Cycle) :
    Snaq.Undetectable N.toPhylo Ω.toPhylo ↔ N.Undetectable Ω := by
  constructor
  · rintro ⟨P₂, Ω₂, hsh, hc, hA, hs⟩
    obtain ⟨N₂, rfl⟩ := Net.toPhylo_surjective P₂
    obtain ⟨Ω₂, rfl⟩ := Net.Cycle.toPhylo_surjective Ω₂
    rw [Net.Cycle.components_toPhylo, Net.Cycle.components_toPhylo] at hc
    exact ⟨N₂, Ω₂, (Net.sameShape_toPhylo N N₂).1 hsh, hc, (Net.a1Without_toPhylo N₂ Ω₂).1 hA,
      (Net.sameCFs_toPhylo N N₂).1 hs⟩
  · rintro ⟨N₂, Ω₂, hsh, hc, hA, hs⟩
    exact ⟨N₂.toPhylo, Ω₂.toPhylo, (Net.sameShape_toPhylo N N₂).2 hsh,
      by rw [Net.Cycle.components_toPhylo, Net.Cycle.components_toPhylo, hc],
      (Net.a1Without_toPhylo N₂ Ω₂).2 hA, (Net.sameCFs_toPhylo N N₂).2 hs⟩

theorem Net.notIdentifiable_toPhylo (N : Net X) (Ω : N.Cycle) :
    Snaq.NotIdentifiable N.toPhylo Ω.toPhylo ↔ N.NotIdentifiable Ω := by
  constructor
  · rintro ⟨P₂, Ω₂, hsh, hA, hc, hs, hγ⟩
    obtain ⟨N₂, rfl⟩ := Net.toPhylo_surjective P₂
    obtain ⟨Ω₂, rfl⟩ := Net.Cycle.toPhylo_surjective Ω₂
    rw [Net.Cycle.components_toPhylo, Net.Cycle.components_toPhylo] at hc
    exact ⟨N₂, Ω₂, (Net.sameShape_toPhylo N N₂).1 hsh, (Net.a1_toPhylo N₂).1 hA, hc,
      (Net.sameCFs_toPhylo N N₂).1 hs, hγ⟩
  · rintro ⟨N₂, Ω₂, hsh, hA, hc, hs, hγ⟩
    exact ⟨N₂.toPhylo, Ω₂.toPhylo, (Net.sameShape_toPhylo N N₂).2 hsh, (Net.a1_toPhylo N₂).2 hA,
      by rw [Net.Cycle.components_toPhylo, Net.Cycle.components_toPhylo, hc],
      (Net.sameCFs_toPhylo N N₂).2 hs, hγ⟩

end Snaq
