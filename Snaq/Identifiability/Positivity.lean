module

public import Snaq.Identifiability.Defs
public import Snaq.Components.Root
public import Phylogenetics.NMSC.Level1.GeneTrees
public import Snaq.External.AllmanDegnanRhodes2011.Compute

/-! # Probabilities under A1: nonnegative, and positive where nothing coalesces

Under A1 (`Snaq.A1`), edge lengths are nonnegative and inheritance probabilities lie in `(0, 1)`, so
the network coalescent gives nonnegative weights (`Snaq.Net.forestDist_nonneg_of`), and the
lineages reach the root of the network without coalescing with positive probability
(`Snaq.Net.forestDist_sampled_pos`): each edge keeps its lineages apart with a positive probability
`e^{-(k choose 2) t}`, and all the lineages arriving at a hybrid node can take the same hybrid edge.

Every split of four taxa of a network under A1 then has a positive probability
(`Snaq.splitProb_pos_of_A1`). For two taxa, the separation `Snaq.pairSep M b a a'` is the
probability `p` that their lineages reach the root of `M` apart, times `e^{-b}`
(`Snaq.pairSep_eq_mul_exp`), with `0 < p ≤ 1` under A1. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix Real

universe u

local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side
local notation "Forest" => Finset (Finset (Fin 4))

variable {X : Type u}

mutual
/-- The edge lengths of A1 are nonnegative. -/
theorem Net.edgesNonneg_of_edgesA1 : ∀ {N : PNet X}, Net.EdgesA1 N → Net.EdgesNonneg N
  | .leaf _, _ => trivial
  | .tree _ _ _ _, h => by
      obtain ⟨h₁, h₂, hN₁, hN₂⟩ := h
      exact ⟨h₁.le, h₂.le, Net.edgesNonneg_of_edgesA1 hN₁, Net.edgesNonneg_of_edgesA1 hN₂⟩
  | .cycle _ _ _ _ _, h => by
      obtain ⟨hℓ, hS₁, hS₂, hN⟩ := h
      exact ⟨hℓ.le, Side.edgesNonneg_of_edgesA1 hS₁, Side.edgesNonneg_of_edgesA1 hS₂,
        Net.edgesNonneg_of_edgesA1 hN⟩

/-- The edge lengths of A1 along a side are nonnegative. -/
theorem Side.edgesNonneg_of_edgesA1 : ∀ {S : PSide X}, Side.EdgesA1 S → Side.EdgesNonneg S
  | .hyb _, h => h
  | .node _ _ _ _, h => by
      obtain ⟨hℓ, hb, hN, hS⟩ := h
      exact ⟨hℓ.le, hb.le, Net.edgesNonneg_of_edgesA1 hN, Side.edgesNonneg_of_edgesA1 hS⟩
end

variable [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-! ### Nonnegative weights -/

mutual
/-- With nonnegative edge lengths and inheritance probabilities in `[0, 1]`, the forest at the root
of a network has nonnegative weights. -/
theorem Net.forestDist_nonneg_of (s : L → X) :
    ∀ N : PNet X, Net.EdgesNonneg N →
      (∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 ≤ γ ∧ γ ≤ 1) →
        ∀ G, 0 ≤ N.forestDist s G
  | .leaf x, _, _, G => by
      simp only [Phylogenetics.Net.forestDist]
      split_ifs <;> norm_num
  | .tree ℓ₁ N₁ ℓ₂ N₂, h, hγ, G => by
      obtain ⟨h₁, h₂, hN₁, hN₂⟩ := h
      simp only [Phylogenetics.Net.forestDist]
      exact forestUnion_nonneg
        (vecMul_kingmanTransition_nonneg (Net.forestDist_nonneg_of s N₁ hN₁
          fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Net.subnets, hm])) h₁)
        (vecMul_kingmanTransition_nonneg (Net.forestDist_nonneg_of s N₂ hN₂
          fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Net.subnets, hm])) h₂) G
  | .cycle γ S₁ S₂ ℓ N, h, hγ, G => by
      obtain ⟨hℓ, hS₁, hS₂, hN⟩ := h
      obtain ⟨hγ₀, hγ₁⟩ := hγ γ S₁ S₂ ℓ N (by simp [Phylogenetics.Net.subnets])
      simp only [Phylogenetics.Net.forestDist]
      refine Finset.sum_nonneg fun F _ => mul_nonneg
        (vecMul_kingmanTransition_nonneg (Net.forestDist_nonneg_of s N hN
          fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Net.subnets, hm])) hℓ F)
        (Finset.sum_nonneg fun A _ => mul_nonneg
          (mul_nonneg (pow_nonneg hγ₀ _) (pow_nonneg (by linarith) _))
          (forestUnion_nonneg
            (Side.forestDist_nonneg_of s S₁ hS₁
              (fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Net.subnets, hm])) _)
            (Side.forestDist_nonneg_of s S₂ hS₂
              (fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Net.subnets, hm])) _)
            G))

/-- The same along a side. -/
theorem Side.forestDist_nonneg_of (s : L → X) :
    ∀ S : PSide X, Side.EdgesNonneg S →
      (∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ S.subnets → 0 ≤ γ ∧ γ ≤ 1) →
        ∀ F G, 0 ≤ S.forestDist s F G
  | .hyb ℓ, h, _, F, G => by
      simp only [Phylogenetics.Side.forestDist]
      exact kingmanTransition_nonneg h F G
  | .node ℓ b N S, h, hγ, F, G => by
      obtain ⟨hℓ, hb, hN, hS⟩ := h
      simp only [Phylogenetics.Side.forestDist]
      exact vecMul_kingmanTransition_nonneg (forestUnion_nonneg
        (Side.forestDist_nonneg_of s S hS
          (fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Side.subnets, hm])) F)
        (vecMul_kingmanTransition_nonneg (Net.forestDist_nonneg_of s N hN
          fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Side.subnets, hm])) hb))
        hℓ G
end

/-! ### Positive weight where nothing coalesces -/

theorem sampledForest_union (s : L → X) (A B : Finset X) :
    sampledForest s (A ∪ B) = sampledForest s A ∪ sampledForest s B := by
  unfold sampledForest
  rw [← image_union, ← filter_or]
  simp only [mem_union]

/-- A lower bound for the union of independent forests. -/
theorem le_forestUnion {μ ν : Finset (Finset L) → ℝ} (hμ : ∀ F, 0 ≤ μ F) (hν : ∀ F, 0 ≤ ν F)
    (F F' : Finset (Finset L)) : μ F * ν F' ≤ forestUnion μ ν (F ∪ F') := by
  unfold forestUnion
  have hterm : ∀ F₀ F₁ : Finset (Finset L),
      0 ≤ if F₀ ∪ F₁ = F ∪ F' then μ F₀ * ν F₁ else 0 := fun F₀ F₁ => by
    split_ifs
    · exact mul_nonneg (hμ _) (hν _)
    · exact le_rfl
  calc μ F * ν F' = if F ∪ F' = F ∪ F' then μ F * ν F' else 0 := by simp
    _ ≤ ∑ F₁, if F ∪ F₁ = F ∪ F' then μ F * ν F₁ else 0 :=
        single_le_sum (f := fun F₁ => if F ∪ F₁ = F ∪ F' then μ F * ν F₁ else 0)
          (fun F₁ _ => hterm F F₁) (mem_univ F')
    _ ≤ ∑ F₀, ∑ F₁, if F₀ ∪ F₁ = F ∪ F' then μ F₀ * ν F₁ else 0 :=
        single_le_sum (f := fun F₀ => ∑ F₁, if F₀ ∪ F₁ = F ∪ F' then μ F₀ * ν F₁ else 0)
          (fun F₀ _ => sum_nonneg fun F₁ _ => hterm F₀ F₁) (mem_univ F)

/-- A lower bound for a forest after an edge: it may stay as it is. -/
theorem le_vecMul_kingmanTransition {μ : Finset (Finset L) → ℝ} (hμ : ∀ F, 0 ≤ μ F) {t : ℝ}
    (ht : 0 ≤ t) (F : Finset (Finset L)) :
    μ F * kingmanTransition t F F ≤ (μ ᵥ* kingmanTransition t) F :=
  single_le_sum (f := fun F' => μ F' * kingmanTransition t F' F)
    (fun F' _ => mul_nonneg (hμ F') (kingmanTransition_nonneg ht F' F)) (mem_univ F)

/-- A forest of sampled singletons stays as it is along an edge with positive probability. -/
theorem kingmanTransition_sampledForest_pos (s : L → X) (T : Finset X) (t : ℝ) :
    0 < kingmanTransition t (sampledForest s T) (sampledForest s T) := by
  rw [kingmanTransition_apply_self (isForest_sampledForest s T)]
  exact exp_pos _

omit [DecidableEq X] in
private theorem cycle_hyp {γ' : ℝ} {S₁' S₂' : PSide X} {ℓ' : ℝ} {B' : PNet X}
    {P : ℝ → Prop} (hγ : ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈
      (Phylogenetics.Net.cycle γ' S₁' S₂' ℓ' B').subnets → P γ) :
    (∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ S₁'.subnets → P γ) ∧
      (∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ S₂'.subnets → P γ) ∧
        (∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ B'.subnets → P γ) ∧ P γ' :=
  ⟨fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Net.subnets, hm]),
    fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Net.subnets, hm]),
    fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Net.subnets, hm]),
    hγ γ' S₁' S₂' ℓ' B' (by simp [Phylogenetics.Net.subnets])⟩

mutual
/-- **The lineages reach the root apart with positive probability**: with nonnegative edge lengths
and inheritance probabilities in `(0, 1]`, the forest of the singletons of all the sampled lineages
has positive weight at the root of a network. -/
theorem Net.forestDist_sampled_pos (s : L → X) :
    ∀ N : PNet X, Net.EdgesNonneg N →
      (∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 < γ ∧ γ ≤ 1) →
        0 < N.forestDist s (sampledForest s N.taxa)
  | .leaf x, _, _ => by
      have h : sampledForest s (Phylogenetics.Net.leaf x).taxa = sampledAt s x := by
        simp [sampledForest, sampledAt, Phylogenetics.Net.taxa, Phylogenetics.Net.leaves]
      simp only [Phylogenetics.Net.forestDist, h]
      norm_num
  | .tree ℓ₁ N₁ ℓ₂ N₂, h, hγ => by
      obtain ⟨h₁, h₂, hN₁, hN₂⟩ := h
      have hγ₁ : ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N₁.subnets → 0 < γ ∧ γ ≤ 1 :=
        fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Net.subnets, hm])
      have hγ₂ : ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N₂.subnets → 0 < γ ∧ γ ≤ 1 :=
        fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Net.subnets, hm])
      have hn₁ := Net.forestDist_nonneg_of s N₁ hN₁ fun γ S₁ S₂ ℓ B hm =>
        ⟨(hγ₁ γ S₁ S₂ ℓ B hm).1.le, (hγ₁ γ S₁ S₂ ℓ B hm).2⟩
      have hn₂ := Net.forestDist_nonneg_of s N₂ hN₂ fun γ S₁ S₂ ℓ B hm =>
        ⟨(hγ₂ γ S₁ S₂ ℓ B hm).1.le, (hγ₂ γ S₁ S₂ ℓ B hm).2⟩
      have ht : (Phylogenetics.Net.tree ℓ₁ N₁ ℓ₂ N₂).taxa = N₁.taxa ∪ N₂.taxa := by
        simp [Phylogenetics.Net.taxa, Phylogenetics.Net.leaves, List.toFinset_append]
      rw [ht, sampledForest_union]
      simp only [Phylogenetics.Net.forestDist]
      refine lt_of_lt_of_le ?_ (le_forestUnion (vecMul_kingmanTransition_nonneg hn₁ h₁)
        (vecMul_kingmanTransition_nonneg hn₂ h₂) _ _)
      refine mul_pos (lt_of_lt_of_le ?_ (le_vecMul_kingmanTransition hn₁ h₁ _))
        (lt_of_lt_of_le ?_ (le_vecMul_kingmanTransition hn₂ h₂ _))
      · exact mul_pos (Net.forestDist_sampled_pos s N₁ hN₁ hγ₁)
          (kingmanTransition_sampledForest_pos s _ _)
      · exact mul_pos (Net.forestDist_sampled_pos s N₂ hN₂ hγ₂)
          (kingmanTransition_sampledForest_pos s _ _)
  | .cycle γ S₁ S₂ ℓ B, h, hγ => by
      obtain ⟨hℓ, hS₁, hS₂, hB⟩ := h
      obtain ⟨hγS₁, hγS₂, hγB, hγ₀, hγ₁⟩ := cycle_hyp hγ
      have hle : ∀ {P : PSide X}, (∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ P.subnets →
          0 < γ ∧ γ ≤ 1) → ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ P.subnets →
            0 ≤ γ ∧ γ ≤ 1 :=
        fun h γ S₁ S₂ ℓ B hm => ⟨(h γ S₁ S₂ ℓ B hm).1.le, (h γ S₁ S₂ ℓ B hm).2⟩
      have hnB := Net.forestDist_nonneg_of s B hB fun γ S₁ S₂ ℓ B hm =>
        ⟨(hγB γ S₁ S₂ ℓ B hm).1.le, (hγB γ S₁ S₂ ℓ B hm).2⟩
      have hn₁ := Side.forestDist_nonneg_of s S₁ hS₁ (hle hγS₁)
      have hn₂ := Side.forestDist_nonneg_of s S₂ hS₂ (hle hγS₂)
      set FB := sampledForest s B.taxa with hFB
      have hroots : roots FB = FB := roots_sampledForest s B.taxa
      have hbelow : forestBelow FB FB = FB := by
        ext C
        simp only [forestBelow, mem_filter, and_iff_left_iff_imp]
        exact fun hC => ⟨C, hC, Subset.rfl⟩
      have hbelow0 : forestBelow FB ∅ = sampledForest s ∅ := by
        simp [forestBelow, sampledForest]
      have hG : sampledForest s (Phylogenetics.Net.cycle γ S₁ S₂ ℓ B).taxa =
          sampledForest s (B.taxa ∪ S₁.leaves.toFinset) ∪
            sampledForest s (∅ ∪ S₂.leaves.toFinset) := by
        rw [← sampledForest_union]
        congr 1
        ext y
        simp only [Phylogenetics.Net.taxa, Phylogenetics.Net.leaves, List.toFinset_append,
          mem_union, List.mem_toFinset, notMem_empty, false_or]
        tauto
      have hterm : ∀ F A, 0 ≤ γ ^ #A * (1 - γ) ^ #(roots F \ A) *
          forestUnion (S₁.forestDist s (forestBelow F A))
            (S₂.forestDist s (forestBelow F (roots F \ A)))
            (sampledForest s (Phylogenetics.Net.cycle γ S₁ S₂ ℓ B).taxa) := fun F A =>
        mul_nonneg (mul_nonneg (pow_nonneg hγ₀.le _) (pow_nonneg (by linarith) _))
          (forestUnion_nonneg (hn₁ _) (hn₂ _) _)
      have hinner : 0 < ∑ A ∈ (roots FB).powerset, γ ^ #A * (1 - γ) ^ #(roots FB \ A) *
          forestUnion (S₁.forestDist s (forestBelow FB A))
            (S₂.forestDist s (forestBelow FB (roots FB \ A)))
            (sampledForest s (Phylogenetics.Net.cycle γ S₁ S₂ ℓ B).taxa) := by
        refine lt_of_lt_of_le ?_ (single_le_sum (fun A _ => hterm FB A)
          (mem_powerset_self (roots FB)))
        simp only [sdiff_self, bot_eq_empty, card_empty, pow_zero, mul_one]
        rw [hroots, hbelow, hbelow0, hG]
        refine mul_pos (pow_pos hγ₀ _) (lt_of_lt_of_le (mul_pos ?_ ?_)
          (le_forestUnion (hn₁ _) (hn₂ _) _ _))
        · exact Side.forestDist_sampled_pos s S₁ hS₁ hγS₁ B.taxa
        · exact Side.forestDist_sampled_pos s S₂ hS₂ hγS₂ ∅
      have houter : 0 < (B.forestDist s ᵥ* kingmanTransition ℓ) FB :=
        lt_of_lt_of_le (mul_pos (Net.forestDist_sampled_pos s B hB hγB)
          (kingmanTransition_sampledForest_pos s _ _)) (le_vecMul_kingmanTransition hnB hℓ _)
      simp only [Phylogenetics.Net.forestDist]
      refine lt_of_lt_of_le (mul_pos houter hinner) (single_le_sum (f := fun F =>
        (B.forestDist s ᵥ* kingmanTransition ℓ) F *
          ∑ A ∈ (roots F).powerset, γ ^ #A * (1 - γ) ^ #(roots F \ A) *
            forestUnion (S₁.forestDist s (forestBelow F A))
              (S₂.forestDist s (forestBelow F (roots F \ A)))
              (sampledForest s (Phylogenetics.Net.cycle γ S₁ S₂ ℓ B).taxa))
        (fun F _ => ?_) (mem_univ FB))
      exact mul_nonneg (vecMul_kingmanTransition_nonneg hnB hℓ F)
        (sum_nonneg fun A _ => hterm F A)

/-- The same along a side: the forest of the singletons of the lineages sampled from `T` taking
the hybrid edge at the bottom of the side reaches its top with the singletons of the lineages
sampled from the side, uncoalesced, with positive probability. -/
theorem Side.forestDist_sampled_pos (s : L → X) :
    ∀ S : PSide X, Side.EdgesNonneg S →
      (∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ S.subnets → 0 < γ ∧ γ ≤ 1) →
        ∀ T : Finset X,
          0 < S.forestDist s (sampledForest s T) (sampledForest s (T ∪ S.leaves.toFinset))
  | .hyb ℓ, _, _, T => by
      simp only [Phylogenetics.Side.forestDist, Phylogenetics.Side.leaves, List.toFinset_nil,
        union_empty]
      exact kingmanTransition_sampledForest_pos s T ℓ
  | .node ℓ b N S, h, hγ, T => by
      obtain ⟨hℓ, hb, hN, hS⟩ := h
      have hγN : ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 < γ ∧ γ ≤ 1 :=
        fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Side.subnets, hm])
      have hγS : ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ S.subnets → 0 < γ ∧ γ ≤ 1 :=
        fun γ S₁ S₂ ℓ B hm => hγ γ S₁ S₂ ℓ B (by simp [Phylogenetics.Side.subnets, hm])
      have hnN := Net.forestDist_nonneg_of s N hN fun γ S₁ S₂ ℓ B hm =>
        ⟨(hγN γ S₁ S₂ ℓ B hm).1.le, (hγN γ S₁ S₂ ℓ B hm).2⟩
      have hnS := Side.forestDist_nonneg_of s S hS fun γ S₁ S₂ ℓ B hm =>
        ⟨(hγS γ S₁ S₂ ℓ B hm).1.le, (hγS γ S₁ S₂ ℓ B hm).2⟩
      have hG : sampledForest s (T ∪ (Phylogenetics.Side.node ℓ b N S).leaves.toFinset) =
          sampledForest s ((T ∪ S.leaves.toFinset) ∪ N.taxa) := by
        congr 1
        ext y
        simp only [Phylogenetics.Side.leaves, Phylogenetics.Net.taxa, List.toFinset_append,
          mem_union, List.mem_toFinset]
        tauto
      have hU := vecMul_kingmanTransition_nonneg hnN hb
      simp only [Phylogenetics.Side.forestDist]
      rw [hG]
      refine lt_of_lt_of_le (mul_pos ?_ (kingmanTransition_sampledForest_pos s _ ℓ))
        (le_vecMul_kingmanTransition (forestUnion_nonneg (hnS _) hU) hℓ _)
      rw [sampledForest_union]
      refine lt_of_lt_of_le (mul_pos (Side.forestDist_sampled_pos s S hS hγS T) ?_)
        (le_forestUnion (hnS _) hU _ _)
      exact lt_of_lt_of_le (mul_pos (Net.forestDist_sampled_pos s N hN hγN)
        (kingmanTransition_sampledForest_pos s _ _)) (le_vecMul_kingmanTransition hnN hb _)
end

/-! ### Under A1 -/

omit [DecidableEq X] in
/-- Under A1, the inheritance probabilities lie in `(0, 1]`. -/
theorem A1.gamma {N : PNet X} (hA : A1 N) :
    ∀ γ S₁ S₂ ℓ B, Phylogenetics.Net.cycle γ S₁ S₂ ℓ B ∈ N.subnets → 0 < γ ∧ γ ≤ 1 :=
  fun γ S₁ S₂ ℓ B hm => ⟨(hA.2.2.2 γ S₁ S₂ ℓ B hm).1, (hA.2.2.2 γ S₁ S₂ ℓ B hm).2.le⟩

/-- Under A1, the forest at the root has nonnegative weights. -/
theorem A1.forestDist_nonneg {N : PNet X} (hA : A1 N) (s : L → X) (G : Finset (Finset L)) :
    0 ≤ N.forestDist s G :=
  Net.forestDist_nonneg_of s N (Net.edgesNonneg_of_edgesA1 hA.2.2.1)
    (fun γ S₁ S₂ ℓ B hm => ⟨(hA.gamma γ S₁ S₂ ℓ B hm).1.le, (hA.gamma γ S₁ S₂ ℓ B hm).2⟩) G

/-- Under A1, the lineages reach the root uncoalesced with positive probability. -/
theorem A1.forestDist_sampled_pos {N : PNet X} (hA : A1 N) (s : L → X) :
    0 < N.forestDist s (sampledForest s N.taxa) :=
  Net.forestDist_sampled_pos s N (Net.edgesNonneg_of_edgesA1 hA.2.2.1) hA.gamma

/-! ### The splits of four taxa -/

/-- A split has positive probability if a binary tree with that split has positive probability
from the forest of four uncoalesced lineages. -/
theorem splitProb_pos_of {μ : Forest → ℝ} (hμ : ∀ F, 0 ≤ μ F)
    (hsupp : ∀ G, μ G ≠ 0 → IsGoodForest G ∧ lineages G = univ)
    (hpos : 0 < μ (univ.image fun l => {l})) (S : Finset (Fin 4)) (G : Forest)
    (hG : IsGoodForest G) (hlin : lineages G = univ) (hone : #(roots G) = 1)
    (hSG : S ∈ unroot G) : 0 < splitProb S μ := by
  have h1 : 0 < kingmanAbsorption (univ.image fun l => ({l} : Finset (Fin 4))) G :=
    kingmanAbsorption_singletons_pos hG hlin hone
  have hterm : ∀ F G', 0 ≤ μ F * kingmanAbsorption F G' := fun F G' => by
    by_cases hF : μ F = 0
    · rw [hF, zero_mul]
    · exact mul_nonneg (hμ F) (kingmanAbsorption_nonneg (hsupp F hF).1.1 G')
  have h2 : μ (univ.image fun l => {l}) * kingmanAbsorption (univ.image fun l => {l}) G ≤
      (μ ᵥ* kingmanAbsorption) G :=
    single_le_sum (f := fun F => μ F * kingmanAbsorption F G) (fun F _ => hterm F G) (mem_univ _)
  have h3 : (μ ᵥ* kingmanAbsorption) G ≤ splitProb S μ := by
    unfold splitProb
    have hnn : ∀ G', 0 ≤ if S ∈ unroot G' then (μ ᵥ* kingmanAbsorption) G' else 0 := fun G' => by
      split_ifs
      · show 0 ≤ ∑ F, μ F * kingmanAbsorption F G'
        exact sum_nonneg fun F _ => hterm F G'
      · exact le_rfl
    calc (μ ᵥ* kingmanAbsorption) G = if S ∈ unroot G then (μ ᵥ* kingmanAbsorption) G else 0 :=
          (ite_eq_left hSG).symm
      _ ≤ _ := single_le_sum (f := fun G' => if S ∈ unroot G' then (μ ᵥ* kingmanAbsorption) G'
          else 0) (fun G' _ => hnn G') (mem_univ G)
  linarith [mul_pos hpos h1]

/-- The splits `{0, 1}`, `{0, 2}`, `{0, 3}` (with their complements) have positive probability if
the four lineages may reach the population above the root uncoalesced. -/
theorem splitProb_pos {μ : Forest → ℝ} (hμ : ∀ F, 0 ≤ μ F)
    (hsupp : ∀ G, μ G ≠ 0 → IsGoodForest G ∧ lineages G = univ)
    (hpos : 0 < μ (univ.image fun l => {l})) {S : Finset (Fin 4)}
    (hS : S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3}) : 0 < splitProb S μ := by
  rcases hS with rfl | rfl | rfl
  · exact splitProb_pos_of hμ hsupp hpos _ {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ}
      (by decide) (by decide) (by decide) (by decide)
  · exact splitProb_pos_of hμ hsupp hpos _ {{0}, {1}, {2}, {3}, {0, 2}, {1, 3}, univ}
      (by decide) (by decide) (by decide) (by decide)
  · exact splitProb_pos_of hμ hsupp hpos _ {{0}, {1}, {2}, {3}, {0, 3}, {1, 2}, univ}
      (by decide) (by decide) (by decide) (by decide)

/-- The forest at the root of a network with distinct leaves, from which four lineages are
sampled: good forests of the four lineages, of total weight `1`. -/
theorem forestDist_supp_four {N : PNet X} (hN : N.leaves.Nodup) (x : Fin 4 → X)
    (hxN : ∀ l, x l ∈ N.taxa) :
    (∀ G, N.forestDist x G ≠ 0 → IsGoodForest G ∧ lineages G = univ) ∧
      ∑ G, N.forestDist x G = 1 := by
  have hT : (univ.filter fun l => x l ∈ N.taxa) = univ := filter_true_of_mem fun l _ => hxN l
  have h0 : N.forestDist x = N.forestDist x ᵥ* kingmanTransition 0 := by
    rw [kingmanTransition_zero, vecMul_one]
  refine ⟨fun G hG => ?_, ?_⟩
  · rw [h0] at hG
    obtain ⟨g1, -, g3⟩ := forestDist_vecMul_supp N hN x 0 hG
    exact ⟨g1, g3.trans hT⟩
  · rw [h0]
    exact forestDist_vecMul_sum N hN x 0

/-- **Under A1, every split of four taxa has positive probability.** -/
theorem splitProb_pos_of_A1 {N : PNet X} (hA : A1 N) (x : Fin 4 → X) (hxN : ∀ l, x l ∈ N.taxa)
    {S : Finset (Fin 4)} (hS : S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3}) :
    0 < splitProb S (N.forestDist x) := by
  have hSF : sampledForest x N.taxa = univ.image fun l => {l} := by
    unfold sampledForest
    rw [filter_true_of_mem fun l _ => hxN l]
  refine splitProb_pos (hA.forestDist_nonneg x) (forestDist_supp_four hA.1 x hxN).1 ?_ hS
  rw [← hSF]
  exact hA.forestDist_sampled_pos x

/-! ### Two taxa -/

/-- The lineages sampled from two distinct taxa `a, a'` (lineage `0` from `a`, `1` from `a'`). -/
theorem sampledAt_pair (a a' z : X) :
    sampledAt ![a, a'] z = (if a = z then {{0}} else ∅) ∪ (if a' = z then {{1}} else ∅) := by
  ext C
  simp only [sampledAt, mem_image, mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨l, hl, rfl⟩
    fin_cases l
    · left
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at hl
      simp [hl]
    · right
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hl
      simp [hl]
  · rintro (h | h)
    · split_ifs at h with h1
      · exact ⟨0, by simpa using h1, (mem_singleton.1 h).symm⟩
      · exact absurd h (notMem_empty _)
    · split_ifs at h with h1
      · exact ⟨1, by simpa using h1, (mem_singleton.1 h).symm⟩
      · exact absurd h (notMem_empty _)

/-- The forest of two lineages apart. -/
abbrev pairApart : Finset (Finset (Fin 2)) := {{0}, {1}}

/-- **The separation of two taxa through an edge**: the probability `p` that their lineages reach
the root of `M` apart, times `e^{-b}`. -/
theorem pairSep_eq_mul_exp (M : PNet X) (hM : M.leaves.Nodup) {a a' : X} (ha : a ∈ M.taxa)
    (ha' : a' ∈ M.taxa) (hne : a ≠ a') (b : ℝ) :
    pairSep M b a a' = M.forestDist ![a, a'] pairApart * exp (-b) := by
  unfold pairSep
  have hsupp : ∀ F, M.forestDist ![a, a'] F ≠ 0 → IsForest F ∧ pairApart ⊆ F := by
    intro F hF
    rw [Phylogenetics.Net.forestDist_eq] at hF
    obtain ⟨f1, f2, -⟩ := Net.forestDistOf_single_support M hM (sampledAt ![a, a'])
      (fun z _ => isGoodForest_singletons _)
      (fun z _ y _ hzy => disjoint_lineages_sampledAt ![a, a'] hzy) hF
    refine ⟨f1.1, ?_⟩
    have h0 := f2 a (by simpa [Phylogenetics.Net.taxa] using ha)
    have h1 := f2 a' (by simpa [Phylogenetics.Net.taxa] using ha')
    rw [sampledAt_pair] at h0 h1
    simp only [hne, Ne.symm hne, ite_true, ite_false, union_empty, empty_union] at h0 h1
    intro C hC
    simp only [pairApart, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact h0 (mem_singleton_self _)
    · exact h1 (mem_singleton_self _)
  show ∑ F, M.forestDist ![a, a'] F * kingmanTransition b F pairApart = _
  rw [Fintype.sum_eq_single pairApart fun F hF => ?_]
  · rw [kingmanTransition_apply_self (by decide)]
    congr 2
    have : #(roots pairApart) = 2 := by decide
    rw [this]
    norm_num
  · by_cases h0 : M.forestDist ![a, a'] F = 0
    · rw [h0, zero_mul]
    obtain ⟨hFf, hsub⟩ := hsupp F h0
    by_cases hk : kingmanTransition b F pairApart = 0
    · rw [hk, mul_zero]
    exact absurd (Subset.antisymm (kingmanTransition_support hFf hk).2.1 hsub) hF

/-- Under A1, two taxa of `M` reach the root of `M` apart with a probability in `(0, 1]`. -/
theorem A1.pairApart_pos_le {M : PNet X} (hA : A1 M) {a a' : X} (ha : a ∈ M.taxa)
    (ha' : a' ∈ M.taxa) :
    0 < M.forestDist ![a, a'] pairApart ∧ M.forestDist ![a, a'] pairApart ≤ 1 := by
  have hSF : sampledForest ![a, a'] M.taxa = pairApart := by
    unfold sampledForest
    rw [filter_true_of_mem fun l _ => by fin_cases l <;> simpa]
    decide
  refine ⟨hSF ▸ hA.forestDist_sampled_pos _, ?_⟩
  have hsum : ∑ F, M.forestDist ![a, a'] F = 1 := by
    rw [Phylogenetics.Net.forestDist_eq]
    exact Net.forestDistOf_single_sum M hA.1 _ (fun z _ => isGoodForest_singletons _)
      fun z _ y _ hzy => disjoint_lineages_sampledAt ![a, a'] hzy
  rw [← hsum]
  exact single_le_sum (fun F _ => hA.forestDist_nonneg _ F) (mem_univ _)

end Snaq
