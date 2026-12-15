module

public import Snaq.Components.Root
import Phylogenetics.NMSC.Level1.Context

/-! # Two taxa of one subnetwork are exchangeable

S1 Text, §2.2: "If the 4-taxon set has `nᵢ = 2` tips from subnetwork `i`, then there could be a
hybridization involving them within this subnetwork ... [it] can be removed without affecting the
CFs, using a transformed branch length leading to subnetwork `i`". A subnetwork `M` from which
exactly two of the four lineages are sampled sends them to its root apart or coalesced, and the
rest of the network does not tell them apart: the distribution of the forest at the root of the
network is invariant under their exchange (`Snaq.forestDist_swap_of_pair`). The two splits that
separate them then have the same probability (`Snaq.splitProb_swap_of_pair`), as for a cherry
with a transformed edge in place of `M`.

`Snaq.quartetCF_perm`: the quartet CF of a reordering `x ∘ τ` of four taxa is the probability of
the split `τ {0, 1} | τ {2, 3}` of the gene trees of `x`; in particular a quartet CF depends on
its last two taxa only through their pair (`Snaq.quartetCF_swap_last`). -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Matrix

universe u

local notation "PNet" => Phylogenetics.Net
local notation "Forest" => Finset (Finset (Fin 4))

variable {X : Type u} [DecidableEq X]

/-- **Reordering the four taxa** reorders the lineages: the quartet CF of the taxa
`x (τ 0), …, x (τ 3)` is the probability of the split `τ {0, 1} | τ {2, 3}` of the gene trees of
the lineages sampled by `x`. -/
theorem quartetCF_perm (N : PNet X) (x : Fin 4 → X) (τ : Equiv.Perm (Fin 4)) :
    N.quartetCF (x (τ 0)) (x (τ 1)) (x (τ 2)) (x (τ 3)) =
      splitProb (({0, 1} : Finset (Fin 4)).map τ.toEmbedding) (N.forestDist x) := by
  have h := quartetCF_eq_splitProb N (x ∘ τ)
  simp only [Function.comp_apply] at h
  rw [h]
  have hin : (fun a H => sampledInput x a (relabelFamily τ.symm.symm H)) =
      sampledInput (x ∘ τ) := by
    funext a H
    simp only [sampledInput]
    rw [single_one_relabelFamily_symm_apply τ.symm, relabel_sampledAt, Equiv.symm_symm]
  have hrel : ∀ H, N.forestDist (x ∘ τ) (relabelFamily τ.symm H) = N.forestDist x H := by
    intro H
    rw [Net.forestDist_eq, Net.forestDist_eq, ← hin]
    exact Net.forestDistOf_relabel τ.symm (sampledInput x) N H
  rw [splitProb_relabel τ.symm {0, 1} hrel, Equiv.symm_symm]

/-- A quartet CF depends on its last two taxa only through their pair. -/
theorem quartetCF_swap_last (N : PNet X) (a b c e : X) :
    N.quartetCF a b c e = N.quartetCF a b e c := by
  have h1 := quartetCF_perm N ![a, b, c, e] 1
  have h2 := quartetCF_perm N ![a, b, c, e] (Equiv.swap 2 3)
  have hm : ({0, 1} : Finset (Fin 4)).map (Equiv.swap 2 3).toEmbedding = {0, 1} := by decide
  rw [hm] at h2
  exact h1.trans h2.symm

omit [DecidableEq X] in
/-- Exchanging the two lineages of the forest where they are apart fixes it. -/
theorem relabel_swap_apartF (l l' : Fin 4) :
    relabelFamily (Equiv.swap l l') (apartF l l') = apartF l l' := by
  ext A
  simp only [relabelFamily, apartF, mem_image, mem_insert, mem_singleton]
  constructor
  · rintro ⟨B, ⟨i, hi, rfl⟩, rfl⟩
    rcases hi with rfl | rfl
    · exact ⟨l', Or.inr rfl, by simp⟩
    · exact ⟨l, Or.inl rfl, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    rcases hi with rfl | rfl
    · exact ⟨{l'}, ⟨l', Or.inr rfl, rfl⟩, by simp⟩
    · exact ⟨{l}, ⟨l, Or.inl rfl, rfl⟩, by simp⟩

omit [DecidableEq X] in
/-- Exchanging the two lineages of the forest where they have coalesced fixes it. -/
theorem relabel_swap_mergedF (l l' : Fin 4) :
    relabelFamily (Equiv.swap l l') (mergedF l l') = mergedF l l' := by
  have h : relabelFamily (Equiv.swap l l') (mergedF l l') =
      insert (({l, l'} : Finset (Fin 4)).map (Equiv.swap l l').toEmbedding)
        (relabelFamily (Equiv.swap l l') (apartF l l')) := by
    simp only [mergedF, relabelFamily, image_insert]
  rw [h, relabel_swap_apartF]
  congr 1
  ext i
  simp only [mem_map_equiv, Equiv.symm_swap, mem_insert, mem_singleton]
  by_cases h1 : i = l
  · subst h1
    simp
  · by_cases h2 : i = l'
    · subst h2
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **Two taxa of one subnetwork are exchangeable.** If exactly the lineages `l ≠ l'` of the four
are sampled from a subnetwork `M` of `N`, the distribution of the forest at the root of `N` is
invariant under the exchange of `l` and `l'`. -/
theorem forestDist_swap_of_pair (N : PNet X) (hN : N.leaves.Nodup) {M : PNet X}
    (hM : M ∈ N.subnets) (x : Fin 4 → X) {l l' : Fin 4} (hll : l ≠ l')
    (hT : (univ.filter fun i => x i ∈ M.taxa) = {l, l'}) (H : Forest) :
    N.forestDist x (relabelFamily (Equiv.swap l l') H) = N.forestDist x H := by
  set σ := Equiv.swap l l' with hσ
  have hσs : σ.symm = σ := Equiv.symm_swap l l'
  -- the context of `M`
  set K := Net.punch M N with hKdef
  have hK : none ∈ K.leaves := Net.none_mem_leaves_punch M N hM
  have hNK : N = K.bind fun o => o.elim M Phylogenetics.Net.leaf := (Net.bind_punch M N).symm
  obtain ⟨hKnd, hMnd, hKM⟩ := Net.context_nodup hN hK hNK
  -- the forest at the root of `M`: the two lineages apart or coalesced
  set T := M.forestDist x with hTdef
  have hT0 : T = M.forestDist x ᵥ* kingmanTransition 0 := by
    rw [kingmanTransition_zero, vecMul_one]
  have hTsupp : ∀ G, T G ≠ 0 → IsGoodForest G ∧ apartF l l' ⊆ G ∧ lineages G = {l, l'} := by
    intro G hG
    rw [hT0] at hG
    have := forestDist_vecMul_supp M hMnd x 0 hG
    rw [hT] at this
    exact this
  have hTsum : ∑ G, T G = 1 := by
    rw [hT0]
    exact forestDist_vecMul_sum M hMnd x 0
  have hTpair := dist_pair hll hTsupp hTsum
  have hTinv : ∀ H, T (relabelFamily σ.symm H) = T H := by
    intro H
    rw [hTpair]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [single_one_relabelFamily_symm_apply, single_one_relabelFamily_symm_apply, hσ,
      relabel_swap_apartF, relabel_swap_mergedF]
  -- the inputs at the other leaves of the context do not hold `l` or `l'`
  have hinv : ∀ o ∈ K.leaves, (fun H => (fun o => o.elim T (sampledInput x)) o
      (relabelFamily σ.symm H)) = (fun o => o.elim T (sampledInput x)) o := by
    intro o ho
    funext H
    cases o with
    | none => exact hTinv H
    | some z =>
      simp only [Option.elim, sampledInput]
      rw [single_one_relabelFamily_symm_apply]
      congr 2
      refine relabel_eq_self fun i hi => ?_
      simp only [sampledAt, lineages_image_singleton, mem_filter, mem_univ, true_and] at hi
      have hiM : i ≠ l ∧ i ≠ l' := by
        have hzM : z ∉ M.taxa := fun h => hKM z ho (by simpa [Phylogenetics.Net.taxa] using h)
        refine ⟨fun h => hzM ?_, fun h => hzM ?_⟩
        · have : l ∈ univ.filter fun i => x i ∈ M.taxa := hT ▸ mem_insert_self _ _
          rw [← hi, h]
          exact (mem_filter.1 this).2
        · have : l' ∈ univ.filter fun i => x i ∈ M.taxa :=
            hT ▸ mem_insert_of_mem (mem_singleton_self _)
          rw [← hi, h]
          exact (mem_filter.1 this).2
      exact Equiv.swap_apply_of_ne_of_ne hiM.1 hiM.2
  have hrel := Net.forestDistOf_relabel σ (fun o => o.elim T (sampledInput x)) K H
  rw [Net.forestDistOf_congr K hinv] at hrel
  rw [forestDist_eq_punch N M x, ← hKdef]
  exact hrel

/-- **The two splits that separate two taxa of one subnetwork are equally likely.** If exactly the
lineages `l ≠ l'` of the four are sampled from a subnetwork of `N`, exchanging `l` and `l'` in a
split does not change its probability. -/
theorem splitProb_swap_of_pair (N : PNet X) (hN : N.leaves.Nodup) {M : PNet X}
    (hM : M ∈ N.subnets) (x : Fin 4 → X) {l l' : Fin 4} (hll : l ≠ l')
    (hT : (univ.filter fun i => x i ∈ M.taxa) = {l, l'}) (S : Finset (Fin 4)) :
    splitProb S (N.forestDist x) =
      splitProb (S.map (Equiv.swap l l').toEmbedding) (N.forestDist x) := by
  rw [splitProb_relabel (Equiv.swap l l') S (forestDist_swap_of_pair N hN hM x hll hT),
    Equiv.symm_swap]

end Snaq
