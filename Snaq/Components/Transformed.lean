module

public import Snaq.Identifiability.Positivity
public import Snaq.External.AllmanDegnanRhodes2011.Compute

/-! # Two taxa below cycles of type 1: transformed lengths

S1 Text, §1.2 replaces a subnetwork of a 4-taxon network that holds two of the taxa by a cherry
whose edge has a transformed length `t̃` ("subnetwork equivalence"). For two taxa `a, a'` of a
subnetwork `M` at the top of an edge of length `b`, the forest that `M` sends to the rest of the
network has the two lineages apart with probability `pairSep M b a a'` and coalesced otherwise
(`Snaq.forestDist_pair_eq`), as for a cherry on `a, a'` at the top of an edge of length `t̃` with
`e^{-t̃} = pairSep M b a a'` (`Snaq.forestDist_replace_cherry`). The separation is computed
through the cycles of type 1 of Fig. S1:

* along an edge, `pairSep M b a a' = pairSep M 0 a a' · e^{-b}` (`Snaq.pairSep_eq_mul_exp`);
* a cherry: `pairSep = 1` at its node (`Snaq.pairSep_cherry`);
* a 2-cycle above a subnetwork holding `a, a'`: the factor `γ² e^{-h₁} + 2γ(1-γ) + (1-γ)² e^{-h₂}`
  (`Snaq.pairSep_twoCycle`; Subnetwork 4 of S1 Text, `e^{-t̃₁} = e^{-t₂}[1 - γ²z₄ - (1-γ)²z₃]`);
* a 3-cycle whose hybrid node is the parent of `a` and whose other parent is on the pendant edge of
  `a'`: `(1 - γ) + γ e^{-e}`, `e` the edge from the node of `a'` to the top node
  (`Snaq.pairSep_hybridLeaf`; Subnetwork 2 of S1 Text, `e^{-t̃₁} = 1 - γz₂`). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix Real External.AllmanDegnanRhodes2011

universe u

local notation "PNet" => Phylogenetics.Net
local notation "PSide" => Phylogenetics.Side
local notation "Forest" => Finset (Finset (Fin 4))

variable {X : Type u} [DecidableEq X]

/-- The forest of two lineages that have coalesced. -/
abbrev pairMerged : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}

/-- The forests of two lineages that contain their singletons: apart or coalesced. -/
private theorem pair_forests : ∀ G : Finset (Finset (Fin 2)), IsGoodForest G → pairApart ⊆ G →
    G = pairApart ∨ G = pairMerged := by
  decide

/-- **Two taxa of a subnetwork, at the top of an edge**: apart with probability `pairSep`,
coalesced otherwise. -/
theorem forestDist_pair_eq (M : PNet X) (hM : M.leaves.Nodup) {a a' : X} (ha : a ∈ M.taxa)
    (ha' : a' ∈ M.taxa) (hne : a ≠ a') (b : ℝ) :
    M.forestDist ![a, a'] ᵥ* kingmanTransition b =
      pairSep M b a a' • Pi.single pairApart 1 +
        (1 - pairSep M b a a') • Pi.single pairMerged 1 := by
  set μ := M.forestDist ![a, a'] with hμ
  have hsupp : ∀ F, μ F ≠ 0 → IsGoodForest F ∧ pairApart ⊆ F := by
    intro F hF
    rw [hμ, Phylogenetics.Net.forestDist_eq] at hF
    obtain ⟨f1, f2, -⟩ := Net.forestDistOf_single_support M hM (sampledAt ![a, a'])
      (fun z _ => isGoodForest_singletons _)
      (fun z _ y _ hzy => disjoint_lineages_sampledAt ![a, a'] hzy) hF
    refine ⟨f1, ?_⟩
    have h0 := f2 a (by simpa [Phylogenetics.Net.taxa] using ha)
    have h1 := f2 a' (by simpa [Phylogenetics.Net.taxa] using ha')
    rw [sampledAt_pair] at h0 h1
    simp only [hne, Ne.symm hne, ite_true, ite_false, union_empty, empty_union] at h0 h1
    intro C hC
    simp only [pairApart, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact h0 (mem_singleton_self _)
    · exact h1 (mem_singleton_self _)
  have hsuppG : ∀ G, (μ ᵥ* kingmanTransition b) G ≠ 0 → G = pairApart ∨ G = pairMerged := by
    intro G hG
    have hG' : ∑ F, μ F * kingmanTransition b F G ≠ 0 := hG
    obtain ⟨F, -, hF⟩ := Finset.exists_ne_zero_of_sum_ne_zero hG'
    obtain ⟨hFg, hFs⟩ := hsupp F (left_ne_zero_of_mul hF)
    obtain ⟨g1, g2, -⟩ := kingmanTransition_support_good hFg (right_ne_zero_of_mul hF)
    exact pair_forests G g1 (hFs.trans g2)
  have hsum : ∑ G, (μ ᵥ* kingmanTransition b) G = 1 := by
    have hsum0 : ∑ F, μ F = 1 := by
      rw [hμ, Phylogenetics.Net.forestDist_eq]
      exact Net.forestDistOf_single_sum M hM _ (fun z _ => isGoodForest_singletons _)
        fun z _ y _ hzy => disjoint_lineages_sampledAt ![a, a'] hzy
    simp only [vecMul, dotProduct]
    rw [Finset.sum_comm, ← hsum0]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [← Finset.mul_sum]
    by_cases hF : μ F = 0
    · rw [hF, zero_mul]
    · rw [kingmanTransition_sum (hsupp F hF).1.1, mul_one]
  have hne' : pairApart ≠ pairMerged := by decide
  have hm : (μ ᵥ* kingmanTransition b) pairMerged = 1 - pairSep M b a a' := by
    have : (μ ᵥ* kingmanTransition b) pairApart + (μ ᵥ* kingmanTransition b) pairMerged = 1 := by
      rw [← hsum, Fintype.sum_eq_add _ _ hne' fun G ⟨h1, h2⟩ => by
        by_contra h
        rcases hsuppG G h with h' | h' <;> simp_all]
    have hp : pairSep M b a a' = (μ ᵥ* kingmanTransition b) pairApart := rfl
    linarith
  funext G
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h1 : G = pairApart
  · subst h1
    simp only [ite_true, mul_one, hne', ite_false, mul_zero, add_zero]
    rfl
  by_cases h2 : G = pairMerged
  · subst h2
    simp only [Ne.symm hne', ite_false, mul_zero, ite_true, mul_one, zero_add]
    exact hm
  simp only [h1, h2, ite_false, mul_zero, add_zero]
  by_contra h
  rcases hsuppG G h with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- **The separation along an edge**: `pairSep M b a a' = pairSep M 0 a a' · e^{-b}`. -/
theorem pairSep_eq_mul_exp' (M : PNet X) (hM : M.leaves.Nodup) {a a' : X} (ha : a ∈ M.taxa)
    (ha' : a' ∈ M.taxa) (hne : a ≠ a') (b : ℝ) :
    pairSep M b a a' = pairSep M 0 a a' * exp (-b) := by
  rw [pairSep_eq_mul_exp M hM ha ha' hne b, pairSep_eq_mul_exp M hM ha ha' hne 0, neg_zero,
    exp_zero, mul_one]

/-- A cherry on `a, a'`: the two lineages are apart at its node. -/
theorem pairSep_cherry (p p' : ℝ) {a a' : X} (hne : a ≠ a') (t : ℝ) :
    pairSep (.tree p (.leaf a) p' (.leaf a')) t a a' = exp (-t) := by
  have hnd : (Phylogenetics.Net.tree p (.leaf a) p' (.leaf a')).leaves.Nodup := by
    simp [Phylogenetics.Net.leaves, hne]
  rw [pairSep_eq_mul_exp _ hnd (by simp [Phylogenetics.Net.taxa, Phylogenetics.Net.leaves])
    (by simp [Phylogenetics.Net.taxa, Phylogenetics.Net.leaves]) hne]
  have h0 : sampledAt ![a, a'] a = {{0}} := by rw [sampledAt_pair]; simp [Ne.symm hne]
  have h1 : sampledAt ![a, a'] a' = {{1}} := by rw [sampledAt_pair]; simp [hne]
  simp +decide (disch := decide) only [forestDist_tree, forestDist_leaf, h0, h1,
    single_kT_of_le_one, forestUnion_single_single, Finset.singleton_union, Pi.single_apply,
    ite_true, one_mul]

/-- **A 2-cycle above two taxa** (`snaq:sub4`; S1 Text, §1.2, Subnetwork 4 used inside a larger
network): the two lineages that arrive apart at
the hybrid node stay apart if they take different hybrid edges, and otherwise with probability
`e^{-h}` along the hybrid edge `h` that they take. -/
theorem pairSep_twoCycle (γ h₁ h₂ ℓ : ℝ) (B : PNet X) (hB : B.leaves.Nodup) {a a' : X}
    (ha : a ∈ B.taxa) (ha' : a' ∈ B.taxa) (hne : a ≠ a') :
    pairSep (.cycle γ (.hyb h₁) (.hyb h₂) ℓ B) 0 a a' =
      pairSep B ℓ a a' * (γ ^ 2 * exp (-h₁) + 2 * γ * (1 - γ) + (1 - γ) ^ 2 * exp (-h₂)) := by
  unfold pairSep
  rw [kingmanTransition_zero, vecMul_one, forestDist_cycle,
    forestDist_pair_eq B hB ha ha' hne ℓ]
  simp +decide (disch := decide) only [pairApart, pairMerged, cycleStep_add, cycleStep_smul,
    cycleStep_single, hybStep_of_one, hybStep_pair, sideForestDist_hyb, forestUnion_add_left,
    forestUnion_add_right', forestUnion_smul_left,
    forestUnion_smul_right', forestUnion_single_single, single_kT_of_le_one, single_kT_of_two,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_true, ite_false,
    Finset.union_empty, Finset.empty_union]
  ring

/-- **A 3-cycle whose hybrid node is the parent of a taxon** (`snaq:sub2`; S1 Text, §1.2,
Subnetwork 2 used inside a larger network): the
lineage of `a` takes the hybrid edge `h₁` to the node of `a'` with probability `γ`, and then
the two lineages stay apart along the edge `e` to the top node with probability `e^{-e}`; it
takes the other hybrid edge, to the top node, with probability `1 - γ`. -/
theorem pairSep_hybridLeaf (γ e b h₁ h₂ ℓ : ℝ) {a a' : X} (hne : a ≠ a') :
    pairSep (.cycle γ (.node e b (.leaf a') (.hyb h₁)) (.hyb h₂) ℓ (.leaf a)) 0 a a' =
      (1 - γ) + γ * exp (-e) := by
  have h0 : sampledAt ![a, a'] a = {{0}} := by rw [sampledAt_pair]; simp [Ne.symm hne]
  have h1 : sampledAt ![a, a'] a' = {{1}} := by rw [sampledAt_pair]; simp [hne]
  unfold pairSep
  rw [kingmanTransition_zero, vecMul_one]
  simp +decide (disch := decide) only [forestDist_leaf, forestDist_cycle, sideForestDist_node,
    sideForestDist_hyb, h0, h1, forestUnion_add_left, forestUnion_smul_left,
    forestUnion_single_single, single_kT_of_le_one, single_kT_of_two, cycleStep_single,
    hybStep_of_one, ite_true, ite_false, Finset.singleton_union, Finset.union_empty,
    Finset.empty_union, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  ring

/-- **Subnetwork equivalence for two taxa** (S1 Text, §1.2): if exactly the lineages `l ≠ l'` of
the four are sampled from `M`, from the taxa `u = x l` and `v = x l'`, then `M` at the top of an
edge of length `b` and a cherry on `u, v` at the top of an edge of length `t` with
`e^{-t} = pairSep M b u v` send the same forest to the rest of the network. -/
theorem forestDist_replace_cherry (M : PNet X) (hM : M.leaves.Nodup) (x : Fin 4 → X)
    (hx : Function.Injective x) {l l' : Fin 4} (hll : l ≠ l')
    (hT : (univ.filter fun i => x i ∈ M.taxa) = {l, l'}) (b t p p' : ℝ)
    (ht : pairSep M b (x l) (x l') = exp (-t)) :
    M.forestDist x ᵥ* kingmanTransition b =
      (Phylogenetics.Net.tree p (.leaf (x l)) p' (.leaf (x l'))).forestDist x ᵥ*
        kingmanTransition t := by
  set C : PNet X := .tree p (.leaf (x l)) p' (.leaf (x l')) with hC
  have hne : x l ≠ x l' := hx.ne hll
  have hCnd : C.leaves.Nodup := by simp [hC, Phylogenetics.Net.leaves, hne]
  have hCT : (univ.filter fun i => x i ∈ C.taxa) = {l, l'} := by
    ext i
    simp only [hC, mem_filter, mem_univ, true_and, Phylogenetics.Net.taxa,
      Phylogenetics.Net.leaves, List.cons_append, List.nil_append, List.toFinset_cons,
      List.toFinset_nil, insert_empty, mem_insert, mem_singleton, hx.eq_iff]
  have hpair : ∀ (B : PNet X) (s : ℝ), B.leaves.Nodup →
      (univ.filter fun i => x i ∈ B.taxa) = {l, l'} →
        B.forestDist x ᵥ* kingmanTransition s =
          pairSep B s (x l) (x l') • Pi.single (apartF l l') 1 +
            (1 - pairSep B s (x l) (x l')) • Pi.single (mergedF l l') 1 := by
    intro B s hB hBT
    have hsupp : ∀ G, (B.forestDist x ᵥ* kingmanTransition s) G ≠ 0 →
        IsGoodForest G ∧ apartF l l' ⊆ G ∧ lineages G = {l, l'} := fun G hG => by
      have := forestDist_vecMul_supp B hB x s hG
      rw [hBT] at this
      exact this
    rw [← pairSep_eq B hB x hll hBT s]
    exact dist_pair hll hsupp (forestDist_vecMul_sum B hB x s)
  rw [hpair M b hM hT, hpair C t hCnd hCT, ht, hC, pairSep_cherry p p' hne t]

/-- **Subnetwork equivalence for two taxa, in a network**: replacing the subnetwork `B` below the
hybrid node of a cycle by a cherry on the two taxa of `B`, with the child edge `b` of the hybrid
node replaced by an edge of length `t` with `e^{-t} = pairSep B b u v`, does not change the quartet
CFs of four taxa two of which are `u, v`. -/
theorem quartetCF_replace_cherry (s₀ a₀ γ : ℝ) (N₀ : PNet X) (S₁ S₂ : PSide X) (B : PNet X)
    (hB : B.leaves.Nodup) (b t p p' : ℝ) (x : Fin 4 → X) (hx : Function.Injective x)
    {l l' : Fin 4} (hll : l ≠ l') (hT : (univ.filter fun i => x i ∈ B.taxa) = {l, l'})
    (ht : pairSep B b (x l) (x l') = exp (-t)) :
    (Phylogenetics.Net.tree s₀ N₀ a₀ (.cycle γ S₁ S₂ b B)).quartetCF (x 0) (x 1) (x 2) (x 3) =
      (Phylogenetics.Net.tree s₀ N₀ a₀ (.cycle γ S₁ S₂ t
        (.tree p (.leaf (x l)) p' (.leaf (x l'))))).quartetCF (x 0) (x 1) (x 2) (x 3) := by
  unfold Phylogenetics.Net.quartetCF Phylogenetics.Net.geneTreeDist
  rw [vec_four_eq, forestDist_tree, forestDist_tree, forestDist_cycle, forestDist_cycle,
    forestDist_replace_cherry B hB x hx hll hT b t p p' ht]

end Snaq
