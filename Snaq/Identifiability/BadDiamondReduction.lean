module

public import Snaq.Identifiability.FiveTaxa
public import Snaq.Components.Pairs
public import Snaq.Model
import Snaq.Identifiability.Inversion
import Snaq.Components.Arms
import Snaq.Components.Swap
import Snaq.Components.Transformed

/-! # The bad diamond I on `n` taxa through the 5-taxon network (S1 Text, §2.2 and §3.1-3.2)

S1 Text, §3.2, treats the bad diamond I on `n` taxa by the 5-taxon network of §3.1 ("The bad
diamond I was described in the previous section"), and the main text's "Practical consequences"
reparametrize it "(see S1 Text)". The reduction of §2.2 links the two: a quartet of a bad
diamond I with at most two taxa in each component of the cycle has the CF of the components of the
cycle (`Snaq.quartetCF_eq_pairCycleCF`), and the same positions in the 5-taxon network, whose cycle
has the same layout, give the same CF when its stem `t₁₁` has `e^{-t₁₁}` equal to the separation
of the two taxa of the quartet in the large component.

* `Snaq.badDiamond5Cycle`: the cycle of the 5-taxon network with its root on the pendant edge of
  `A`. Its hybrid component `{B}` is at position `0`, `{C}` at `1`, next to the hybrid edge of `γ`,
  the cherry `{D, E}` at `2`, attached by `t₁₁`, and `{A}` at `3`; its edges `1` and `2` are `t₀`
  and `t₁`, and the separation of `D, E` is `e^{-t₁₁}` (`Snaq.badDiamond5Cycle_pairSep`).
* `Snaq.pairCycleCF_eq_badDiamond5`: the closed form at four positions of a bad diamond I is the
  CF of the taxa of the 5-taxon network at these positions (`Snaq.badDiamond5Taxon`); on `n` taxa,
  `Snaq.badDiamond1_quartetCF_eq_badDiamond5`.
* `Snaq.badDiamond5_quartetCF_eq_of_reparam`: by Table S1 (`Snaq.badDiamond5_reparam`), two
  5-taxon networks with the same `x`, `y` and `t₁₁` have the same CF on every quartet.
* `Snaq.pairCycleCF_badDiamond1_reparam`, `Snaq.badDiamond1_reparam_quartetCF`: the steps of
  `Snaq.badDiamond1_reparam` and `Snaq.badDiamond1_identifiable`. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset Real

local notation "PNet" => Phylogenetics.Net

universe u

variable {X : Type u} [DecidableEq X]

/-! ### The cycle of the 5-taxon network -/

/-- The 5-taxon network with its root on the pendant edge of `A`, at `A`, and pendant edges of
length `1`, as a network of `Phylogenetics`. -/
abbrev badDiamond5Net (γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) : PNet (Fin 5) :=
  (badDiamond5 .pendantA 0 γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ 1).toPhylo

/-- The cycle of `Snaq.badDiamond5Net`: the side of `γ` holds `C` and the cherry `DE`, the other
side is the hybrid edge from the node of `A`, the root's component. -/
def badDiamond5Cycle (γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ) : (badDiamond5Net γ t₀ t₁ t₁₁ ℓ₁ ℓ₂).Cycle where
  γ := γ
  side₁ := .node t₁ t₁₁ (.tree 1 (.leaf 3) 1 (.leaf 4)) (.node t₀ 1 (.leaf 2) (.hyb ℓ₂))
  side₂ := .hyb ℓ₁
  ℓ := 1
  below := .leaf 1
  mem := by
    simp [badDiamond5Net, badDiamond5, Net.toPhylo, Side.toPhylo, Phylogenetics.Net.subnets]

section Cycle

variable (γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ : ℝ)

/-- The top node of the cycle is not the root. -/
theorem badDiamond5Cycle_top_ne :
    (badDiamond5Cycle γ t₀ t₁ t₁₁ ℓ₁ ℓ₂).top ≠ badDiamond5Net γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ := by
  simp [Phylogenetics.Net.Cycle.top, badDiamond5Cycle, badDiamond5Net, badDiamond5, Net.toPhylo]

/-- The components: `{B}`, `{C}`, `{D, E}` and `{A}`. -/
theorem badDiamond5Cycle_components :
    (badDiamond5Cycle γ t₀ t₁ t₁₁ ℓ₁ ℓ₂).components = [{1}, {2}, {3, 4}, {0}] := by
  rw [Phylogenetics.Net.Cycle.components,
    ite_eq_right (badDiamond5Cycle_top_ne γ t₀ t₁ t₁₁ ℓ₁ ℓ₂)]
  simp [badDiamond5Cycle, badDiamond5Net, badDiamond5, Net.toPhylo, Side.toPhylo,
    Phylogenetics.Side.nodes, Phylogenetics.Net.Cycle.top, Phylogenetics.Net.taxa,
    Phylogenetics.Net.leaves, Phylogenetics.Side.leaves]

/-- The edges: the hybrid edge of `γ`, `t₀`, `t₁` and the other hybrid edge. -/
theorem badDiamond5Cycle_edges :
    (badDiamond5Cycle γ t₀ t₁ t₁₁ ℓ₁ ℓ₂).edges = [ℓ₂, t₀, t₁, ℓ₁] := by
  rw [Phylogenetics.Net.Cycle.edges]
  simp only [ite_eq_right (badDiamond5Cycle_top_ne γ t₀ t₁ t₁₁ ℓ₁ ℓ₂)]
  simp [badDiamond5Cycle, Phylogenetics.Side.nodes, Phylogenetics.Side.hybLen]

/-- The cherry `DE` hangs from the cycle at position `2` by the edge `t₁₁`. -/
theorem badDiamond5Cycle_pendant :
    (cyclePendants (badDiamond5Cycle γ t₀ t₁ t₁₁ ℓ₁ ℓ₂)).getD 2 none =
      some (t₁₁, .tree 1 (.leaf 3) 1 (.leaf 4)) := by
  rw [cyclePendants, ite_eq_right (badDiamond5Cycle_top_ne γ t₀ t₁ t₁₁ ℓ₁ ℓ₂)]
  simp [badDiamond5Cycle, Phylogenetics.Side.nodes]

/-- The cycle has four components. -/
theorem badDiamond5Cycle_size : (badDiamond5Cycle γ t₀ t₁ t₁₁ ℓ₁ ℓ₂).size = 4 := by
  rw [Phylogenetics.Net.Cycle.size, badDiamond5Cycle_components]
  rfl

/-- The lengths of the edges of the cycle. -/
theorem badDiamond5Cycle_edgeLen (m : ℕ) :
    (badDiamond5Cycle γ t₀ t₁ t₁₁ ℓ₁ ℓ₂).edgeLen m = [ℓ₂, t₀, t₁, ℓ₁].getD m 0 := by
  rw [Phylogenetics.Net.Cycle.edgeLen, badDiamond5Cycle_edges]

/-- The component at position `i`. -/
theorem badDiamond5Cycle_component (i : ℕ) :
    (badDiamond5Cycle γ t₀ t₁ t₁₁ ℓ₁ ℓ₂).component i = [{1}, {2}, {3, 4}, {0}].getD i ∅ := by
  rw [Phylogenetics.Net.Cycle.component, badDiamond5Cycle_components]

/-- **The separation of `D` and `E` is `e^{-t₁₁}`**: their lineages reach the node of the cherry
apart. -/
theorem badDiamond5Cycle_pairSep :
    cyclePairSep (badDiamond5Cycle γ t₀ t₁ t₁₁ ℓ₁ ℓ₂) 2 3 4 = exp (-t₁₁) := by
  rw [cyclePairSep, badDiamond5Cycle_pendant]
  exact pairSep_cherry 1 1 (by decide) t₁₁

/-- The taxa of the 5-taxon network label one leaf each. -/
theorem badDiamond5Net_nodup : (badDiamond5Net γ t₀ t₁ t₁₁ ℓ₁ ℓ₂).leaves.Nodup := by
  simp [badDiamond5Net, badDiamond5, Net.toPhylo, Side.toPhylo, Phylogenetics.Net.leaves,
    Phylogenetics.Side.leaves]

/-! ### The closed form of a bad diamond I as a CF of the 5-taxon network -/

/-- The taxon of the 5-taxon network at the position `pos l` of a 4-cycle: `B` at `0`, `C` at `1`,
`A` at `3`, and at `2` the taxon `D` for the first lineage there and `E` for the second. -/
def badDiamond5Taxon (pos : Fin 4 → ℕ) (l : Fin 4) : Fin 5 :=
  if pos l = 0 then 1 else if pos l = 1 then 2 else if pos l = 2 then
    (if ∃ l' < l, pos l' = pos l then 4 else 3) else 0

/-- Four lineages at most one of which is at each position but `2`, where at most two are, go to
four distinct taxa. -/
theorem badDiamond5Taxon_injective {pos : Fin 4 → ℕ} (hpos : ∀ l, pos l < 4)
    (hsingle : ∀ l l', l ≠ l' → pos l = pos l' → pos l = 2)
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) :
    Function.Injective (badDiamond5Taxon pos) := by
  intro l l' h
  by_contra hne
  have h2 := (injective_double pos htwo).ne hne
  have := hpos l
  have := hpos l'
  by_cases hp : pos l = pos l'
  · have hs := hsingle l l' hne hp
    simp only [badDiamond5Taxon, ← hp, hs] at h h2
    split_ifs at h h2 <;> omega
  · simp only [badDiamond5Taxon] at h
    split_ifs at h <;> omega

/-- The taxon of a lineage is in the component of the 5-taxon network at its position. -/
theorem badDiamond5Taxon_mem {pos : Fin 4 → ℕ} (hpos : ∀ l, pos l < 4) (l : Fin 4) :
    badDiamond5Taxon pos l ∈ (badDiamond5Cycle γ t₀ t₁ t₁₁ ℓ₁ ℓ₂).component (pos l) := by
  rw [badDiamond5Cycle_component]
  rcases (by have := hpos l; omega : pos l = 0 ∨ pos l = 1 ∨ pos l = 2 ∨ pos l = 3) with
    h | h | h | h
  · simp [badDiamond5Taxon, h]
  · simp [badDiamond5Taxon, h]
  · by_cases hc : ∃ l' < l, pos l' = 2 <;> simp [badDiamond5Taxon, h, hc]
  · simp [badDiamond5Taxon, h]

/-- Two lineages at position `2` go to `D` and `E`, in their order. -/
theorem badDiamond5Taxon_pair {pos : Fin 4 → ℕ} (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2)
    {l l' : Fin 4} (hll : l < l') (hp : pos l = pos l') (h2 : pos l = 2) :
    badDiamond5Taxon pos l = 3 ∧ badDiamond5Taxon pos l' = 4 := by
  have hnot : ¬ ∃ l'' < l, pos l'' = pos l := by
    rintro ⟨l'', hl'', hp''⟩
    have := (two_lt_card (s := univ.filter fun k => pos k = pos l)).2
      ⟨l'', mem_filter.2 ⟨mem_univ _, hp''⟩, l, mem_filter.2 ⟨mem_univ _, rfl⟩,
        l', mem_filter.2 ⟨mem_univ _, hp.symm⟩, hl''.ne, (hl''.trans hll).ne, hll.ne⟩
    exact absurd (htwo (pos l)) (not_le.2 this)
  have hex : ∃ l'' < l', pos l'' = pos l' := ⟨l, hll, hp⟩
  refine ⟨?_, ?_⟩
  · rw [badDiamond5Taxon, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2,
      ite_eq_right hnot]
  · rw [badDiamond5Taxon, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (hp ▸ h2),
      ite_eq_left hex]

end Cycle

/-- **The closed form of a bad diamond I is a CF of the 5-taxon network** (S1 Text, §2.2 and
§3.1): four lineages at the positions of a 4-cycle, at most one at the positions `0, 1, 3` and at
most two at `2`, have the CF of the 5-taxon network with the inheritance probability `γ`, the
edges `t₀ = w₁`, `t₁ = w₂` and the stem `t₁₁` with `e^{-t₁₁}` the separation at position `2`, on
the taxa at these positions (`Snaq.quartetCF_eq_pairCycleCF` for the 5-taxon network). -/
theorem pairCycleCF_eq_badDiamond5 (γ t₁₁ : ℝ) (w ρ : ℕ → ℝ) (pos : Fin 4 → ℕ)
    (hpos : ∀ l, pos l < 4) (hsingle : ∀ l l', l ≠ l' → pos l = pos l' → pos l = 2)
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2)
    (hρ : ∀ l l', l ≠ l' → pos l = pos l' → ρ 2 = exp (-t₁₁)) :
    pairCycleCF 4 γ w ρ pos = (badDiamond5 .pendantA 0 γ (w 1) (w 2) t₁₁ (w 3) (w 0) 1).quartetCF
      (badDiamond5Taxon pos 0) (badDiamond5Taxon pos 1) (badDiamond5Taxon pos 2)
      (badDiamond5Taxon pos 3) := by
  set Ω := badDiamond5Cycle γ (w 1) (w 2) t₁₁ (w 3) (w 0)
  have hS := badDiamond5Cycle_size γ (w 1) (w 2) t₁₁ (w 3) (w 0)
  have hsep : ∀ l l', l < l' → pos l = pos l' →
      ρ (pos l) = cyclePairSep Ω (pos l) (badDiamond5Taxon pos l) (badDiamond5Taxon pos l') := by
    intro l l' hll hp
    have h2 := hsingle l l' hll.ne hp
    obtain ⟨e, e'⟩ := badDiamond5Taxon_pair htwo hll hp h2
    rw [h2, e, e', badDiamond5Cycle_pairSep, hρ l l' hll.ne hp]
  rw [Net.quartetCF_toPhylo, quartetCF_eq_pairCycleCF _ (badDiamond5Net_nodup _ _ _ _ _ _) Ω
    (badDiamond5Taxon pos) (badDiamond5Taxon_injective hpos hsingle htwo) pos (fun l => hS ▸ hpos l)
    (badDiamond5Taxon_mem _ _ _ _ _ _ hpos) htwo ρ hsep, hS]
  symm
  refine pairCycleCF_congr_w γ ρ pos hpos (fun m h1 h2 => ?_) (fun _ => ⟨?_, ?_⟩)
  · rw [badDiamond5Cycle_edgeLen]
    interval_cases m <;> rfl
  · rw [badDiamond5Cycle_edgeLen]; rfl
  · rw [badDiamond5Cycle_edgeLen]; rfl

/-! ### The quartet CFs of five taxa -/

/-- The quartet CF is a function of the split: it does not change when the taxa of a pair, or the
two pairs, are exchanged. -/
theorem quartetCF_split_symm (M : PNet X) (a b c e : X) :
    M.quartetCF b a c e = M.quartetCF a b c e ∧ M.quartetCF c e a b = M.quartetCF a b c e := by
  have h1 := quartetCF_perm M ![a, b, c, e] 1
  have h2 := quartetCF_perm M ![a, b, c, e] (Equiv.swap 0 1)
  have h3 := quartetCF_perm M ![a, b, c, e] ((Equiv.swap 0 2).trans (Equiv.swap 1 3))
  have m2 : ({0, 1} : Finset (Fin 4)).map (Equiv.swap 0 1).toEmbedding = {0, 1} := by decide
  have m3 : ({0, 1} : Finset (Fin 4)).map ((Equiv.swap 0 2).trans (Equiv.swap 1 3)).toEmbedding =
      ({0, 1} : Finset (Fin 4))ᶜ := by decide
  have v2 : ∀ i, (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) i = ![1, 0, 2, 3] i := by decide
  have v3 : ∀ i, ((Equiv.swap 0 2).trans (Equiv.swap 1 3) : Equiv.Perm (Fin 4)) i =
      ![2, 3, 0, 1] i := by decide
  rw [m2] at h2
  rw [m3, splitProb_compl] at h3
  simp only [v2, v3, Equiv.Perm.coe_one, id_eq] at h1 h2 h3
  exact ⟨by simpa using h2.trans h1.symm, by simpa using h3.trans h1.symm⟩

/-- **The quartet CFs of two 5-taxon networks with the same vector `cf15`** agree on every four
distinct taxa. -/
theorem quartetCF_eq_of_cf15 {N N' : Net (Fin 5)} (h : N.cf15 = N'.cf15) {a b c e : Fin 5}
    (hne : [a, b, c, e].Nodup) : N.quartetCF a b c e = N'.quartetCF a b c e := by
  have key : ∀ a b c e : Fin 5, [a, b, c, e].Nodup → ∃ i : Fin 15,
      quartets15 i = (a, b, c, e) ∨ quartets15 i = (b, a, c, e) ∨ quartets15 i = (a, b, e, c) ∨
        quartets15 i = (b, a, e, c) ∨ quartets15 i = (c, e, a, b) ∨ quartets15 i = (e, c, a, b) ∨
          quartets15 i = (c, e, b, a) ∨ quartets15 i = (e, c, b, a) := by
    decide
  have S : ∀ (M : Net (Fin 5)) (a b c e : Fin 5), M.quartetCF b a c e = M.quartetCF a b c e ∧
      M.quartetCF c e a b = M.quartetCF a b c e := fun M a b c e => by
    simp only [Net.quartetCF_toPhylo]
    exact quartetCF_split_symm M.toPhylo a b c e
  have T : ∀ (M : Net (Fin 5)) (a b c e : Fin 5), M.quartetCF a b e c = M.quartetCF a b c e :=
    fun M a b c e => by
      simp only [Net.quartetCF_toPhylo]
      exact (quartetCF_swap_last M.toPhylo a b c e).symm
  have E : ∀ M : Net (Fin 5), M.quartetCF b a c e = M.quartetCF a b c e ∧
      M.quartetCF a b e c = M.quartetCF a b c e ∧ M.quartetCF b a e c = M.quartetCF a b c e ∧
      M.quartetCF c e a b = M.quartetCF a b c e ∧ M.quartetCF e c a b = M.quartetCF a b c e ∧
      M.quartetCF c e b a = M.quartetCF a b c e ∧ M.quartetCF e c b a = M.quartetCF a b c e :=
    fun M => ⟨(S M a b c e).1, T M a b c e, (S M a b e c).1.trans (T M a b c e), (S M a b c e).2,
      (S M c e a b).1.trans (S M a b c e).2, (T M c e a b).trans (S M a b c e).2,
      (S M c e b a).1.trans ((T M c e a b).trans (S M a b c e).2)⟩
  obtain ⟨i, hi⟩ := key a b c e hne
  have hc : N.cf15 i = N'.cf15 i := congrFun h i
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := E N
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := E N'
  simp only [Net.cf15] at hc
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi <;> rw [hi] at hc <;> dsimp only at hc <;>
    linarith

/-- **Two 5-taxon networks with the same `x`, `y` and `t₁₁` have the same quartet CFs**, on every
four distinct taxa and for all placements of their roots (`Snaq.badDiamond5_reparam`). -/
theorem badDiamond5_quartetCF_eq_of_reparam (r r' : RootBad5)
    (s s' γ γ' t₀ t₀' t₁ t₁' t₁₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ) (p p' : Fin 5 → ℝ)
    (hx : γ' * (1 - exp (-t₀')) = γ * (1 - exp (-t₀)))
    (hy : (1 - γ') * (1 - exp (-t₁')) = (1 - γ) * (1 - exp (-t₁))) {a b c e : Fin 5}
    (hne : [a, b, c, e].Nodup) :
    (badDiamond5 r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p).quartetCF a b c e =
      (badDiamond5 r' s' γ' t₀' t₁' t₁₁ ℓ₁' ℓ₂' p').quartetCF a b c e := by
  refine quartetCF_eq_of_cf15 ?_ hne
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ :=
    badDiamond5_reparam r s γ t₀ t₁ t₁₁ ℓ₁ ℓ₂ p
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ :=
    badDiamond5_reparam r' s' γ' t₀' t₁' t₁₁ ℓ₁' ℓ₂' p'
  simp only [hx, hy] at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Net.cf15_0,
    Net.cf15_1, Net.cf15_2, Net.cf15_3, Net.cf15_4, Net.cf15_5, Net.cf15_6, Net.cf15_7, Net.cf15_8,
    Net.cf15_9, Net.cf15_10, Net.cf15_11, Net.cf15_12, Net.cf15_13, Net.cf15_14] <;>
    linarith

/-! ### On `n` taxa -/

/-- In a bad diamond I, two of four distinct taxa share a component only in the large one. -/
theorem badDiamond1_single {N : PNet X} (Ω : N.Cycle) (h0 : #(Ω.component 0) = 1)
    (h1 : #(Ω.component 1) = 1) (h3 : #(Ω.component 3) = 1) (x : Fin 4 → X)
    (hx_inj : Function.Injective x) (pos : Fin 4 → ℕ) (hpos : ∀ l, pos l < 4)
    (hmem : ∀ l, x l ∈ Ω.component (pos l)) :
    ∀ l l', l ≠ l' → pos l = pos l' → pos l = 2 := fun l l' hll hp => by
  by_contra h2
  have hcard : #(Ω.component (pos l)) = 1 := by
    have := hpos l
    interval_cases hpl : pos l
    · exact h0
    · exact h1
    · exact absurd rfl h2
    · exact h3
  obtain ⟨z, hz⟩ := card_eq_one.1 hcard
  have e1 := hmem l
  have e2 := hmem l'
  rw [hz] at e1
  rw [← hp, hz] at e2
  exact hll (hx_inj ((mem_singleton.1 e1).trans (mem_singleton.1 e2).symm))

/-- **A quartet of a bad diamond I on `n` taxa has the CF of a quartet of the 5-taxon network**,
with the inheritance probability and the edges of the cycle, and the stem `t₁₁` whose `e^{-t₁₁}` is
the separation of the two taxa of the quartet in the large component, if there are two. -/
theorem badDiamond1_quartetCF_eq_badDiamond5 (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup)
    (hk : Ω.size = 4) (h0 : #(Ω.component 0) = 1) (h1 : #(Ω.component 1) = 1)
    (h3 : #(Ω.component 3) = 1) (x : Fin 4 → X) (hx_inj : Function.Injective x)
    (pos : Fin 4 → ℕ) (hpos : ∀ l, pos l < 4) (hmem : ∀ l, x l ∈ Ω.component (pos l))
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2) (t₁₁ : ℝ)
    (ht : ∀ l l', l < l' → pos l = pos l' → cyclePairSep Ω (pos l) (x l) (x l') = exp (-t₁₁)) :
    N.quartetCF (x 0) (x 1) (x 2) (x 3) =
      (badDiamond5 .pendantA 0 Ω.γ (Ω.edgeLen 1) (Ω.edgeLen 2) t₁₁ (Ω.edgeLen 3) (Ω.edgeLen 0)
        1).quartetCF (badDiamond5Taxon pos 0) (badDiamond5Taxon pos 1) (badDiamond5Taxon pos 2)
        (badDiamond5Taxon pos 3) := by
  have hsingle := badDiamond1_single Ω h0 h1 h3 x hx_inj pos hpos hmem
  rw [quartetCF_eq_pairCycleCF N hN Ω x hx_inj pos (fun l => hk ▸ hpos l) hmem htwo
      (fun _ => exp (-t₁₁)) (fun l l' hll hp => (ht l l' hll hp).symm), hk]
  exact pairCycleCF_eq_badDiamond5 Ω.γ t₁₁ Ω.edgeLen _ pos hpos hsingle htwo fun _ _ _ _ => rfl

/-- **The closed form of a bad diamond I reads `x = γ(1 - e^{-w₁})` and `y = (1-γ)(1 - e^{-w₂})`
only** (and the separation at position `2`): with a separation `π > 0` it is the CF of the 5-taxon
network with `t₁₁ = -log π` (`Snaq.pairCycleCF_eq_badDiamond5`), which Table S1 writes with `x`,
`y` and `t₁₁` (`Snaq.badDiamond5_quartetCF_eq_of_reparam`). A separation `π ≤ 0` enters
affinely (`Snaq.pairCycleCF_update`), and `π = 1` gives the rest. -/
theorem pairCycleCF_badDiamond1_reparam {γ γ₂ : ℝ} {w w₂ : ℕ → ℝ} (ρ : ℕ → ℝ) (pos : Fin 4 → ℕ)
    (hpos : ∀ l, pos l < 4) (hsingle : ∀ l l', l ≠ l' → pos l = pos l' → pos l = 2)
    (htwo : ∀ i, #(univ.filter fun l => pos l = i) ≤ 2)
    (hx : γ₂ * (1 - exp (-w₂ 1)) = γ * (1 - exp (-w 1)))
    (hy : (1 - γ₂) * (1 - exp (-w₂ 2)) = (1 - γ) * (1 - exp (-w 2))) :
    pairCycleCF 4 γ w ρ pos = pairCycleCF 4 γ₂ w₂ ρ pos := by
  have hinj := badDiamond5Taxon_injective hpos hsingle htwo
  have hnd : [badDiamond5Taxon pos 0, badDiamond5Taxon pos 1, badDiamond5Taxon pos 2,
      badDiamond5Taxon pos 3].Nodup := by
    refine nodup_of_injective fun i j hij => hinj ?_
    fin_cases i <;> fin_cases j <;> first | rfl | simpa using hij
  have key : ∀ ρ' : ℕ → ℝ, ((∃ l l', l ≠ l' ∧ pos l = pos l') → 0 < ρ' 2) →
      pairCycleCF 4 γ w ρ' pos = pairCycleCF 4 γ₂ w₂ ρ' pos := by
    intro ρ' hρ'
    have hρ : ∀ l l', l ≠ l' → pos l = pos l' → ρ' 2 = exp (-(-log (ρ' 2))) :=
      fun l l' hll hp => by rw [neg_neg, exp_log (hρ' ⟨l, l', hll, hp⟩)]
    rw [pairCycleCF_eq_badDiamond5 γ _ w ρ' pos hpos hsingle htwo hρ,
      pairCycleCF_eq_badDiamond5 γ₂ _ w₂ ρ' pos hpos hsingle htwo hρ]
    exact badDiamond5_quartetCF_eq_of_reparam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy hnd
  by_cases hpair : ∃ l l', l ≠ l' ∧ pos l = pos l'
  · by_cases hπ : 0 < ρ 2
    · exact key ρ fun _ => hπ
    · obtain ⟨l, l', hll, hp⟩ := hpair
      have h2 := hsingle l l' hll hp
      have hc : #(univ.filter fun k => pos k = 2) = 2 := by
        refine le_antisymm (htwo 2) ?_
        have hsub : ({l, l'} : Finset (Fin 4)) ⊆ univ.filter fun k => pos k = 2 := fun k hk => by
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with h | h <;> subst h <;> simp [h2, ← hp]
        have := card_le_card hsub
        rwa [card_pair hll] at this
      rw [pairCycleCF_update 4 γ w ρ pos 2 hc, pairCycleCF_update 4 γ₂ w₂ ρ pos 2 hc,
        key _ fun _ => by simp]
  · exact key ρ fun h => absurd h hpair

/-- **The quartet CFs of a bad diamond I on `n` taxa give `x`, `y` and the separations of the
large component**, as those of the 5-taxon network give `x`, `y` and `e^{-t₁₁}`
(`Snaq.badDiamond5_reparam_identifiable`): with taxa `t, a, b, c` at the positions `0, 1, 2, 3`,
the quartets `cb|ta`, `ca|tb` and `ct|ab` are `AD|BC`, `AC|BD` and `AB|CD` of the 5-taxon network,
and for a pair `p, p'` at position `2` with separation `π > 0`, `cp|ap'` is `AD|CE` with
`t₁₁ = -log π`. -/
theorem badDiamond1_reparam_quartetCF (N : PNet X) (Ω : N.Cycle) (hN : N.leaves.Nodup)
    (hk : Ω.size = 4) (h0 : #(Ω.component 0) = 1) (h1 : #(Ω.component 1) = 1)
    (h3 : #(Ω.component 3) = 1) {t a b c : X} (ht : t ∈ Ω.component 0)
    (ha : a ∈ Ω.component 1) (hb : b ∈ Ω.component 2) (hc : c ∈ Ω.component 3) :
    Ω.γ * (1 - exp (-Ω.edgeLen 1)) = N.quartetCF c b t a - N.quartetCF c a t b ∧
      (1 - Ω.γ) * (1 - exp (-Ω.edgeLen 2)) = N.quartetCF c t a b - N.quartetCF c a t b ∧
      ∀ p ∈ Ω.component 2, ∀ p' ∈ Ω.component 2, p ≠ p' → 0 < cyclePairSep Ω 2 p p' →
        cyclePairSep Ω 2 p p' = 3 * N.quartetCF c p a p' := by
  have red := badDiamond1_quartetCF_eq_badDiamond5 N Ω hN hk h0 h1 h3
  have inj : ∀ (x : Fin 4 → X) (pos : Fin 4 → ℕ), (∀ l, x l ∈ Ω.component (pos l)) →
      (∀ l l', l ≠ l' → pos l = pos l' → x l ≠ x l') → Function.Injective x :=
    fun x pos hmem hne => injective_of_components hN Ω x pos hmem hne
  -- one taxon in each component: the 5-taxon network with `t₁₁ = 0`
  obtain ⟨ex, ey, -⟩ := badDiamond5_reparam_identifiable .pendantA 0 Ω.γ (Ω.edgeLen 1)
    (Ω.edgeLen 2) 0 (Ω.edgeLen 3) (Ω.edgeLen 0) 1
  have hm1 : ∀ l, (![c, b, t, a] : Fin 4 → X) l ∈ Ω.component ((![3, 2, 0, 1] : Fin 4 → ℕ) l) :=
    fun l => by fin_cases l <;> assumption
  have hm2 : ∀ l, (![c, a, t, b] : Fin 4 → X) l ∈ Ω.component ((![3, 1, 0, 2] : Fin 4 → ℕ) l) :=
    fun l => by fin_cases l <;> assumption
  have hm3 : ∀ l, (![c, t, a, b] : Fin 4 → X) l ∈ Ω.component ((![3, 0, 1, 2] : Fin 4 → ℕ) l) :=
    fun l => by fin_cases l <;> assumption
  have d1 : ∀ l l' : Fin 4, l ≠ l' → (![3, 2, 0, 1] : Fin 4 → ℕ) l ≠ ![3, 2, 0, 1] l' := by
    decide
  have d2 : ∀ l l' : Fin 4, l ≠ l' → (![3, 1, 0, 2] : Fin 4 → ℕ) l ≠ ![3, 1, 0, 2] l' := by
    decide
  have d3 : ∀ l l' : Fin 4, l ≠ l' → (![3, 0, 1, 2] : Fin 4 → ℕ) l ≠ ![3, 0, 1, 2] l' := by
    decide
  have q1 := red ![c, b, t, a] (inj _ _ hm1 fun l l' h hp => absurd hp (d1 l l' h)) ![3, 2, 0, 1]
    (by decide) hm1 (card_filter_le_two (by decide)) 0
    fun l l' h hp => absurd hp (d1 l l' (ne_of_lt h))
  have q2 := red ![c, a, t, b] (inj _ _ hm2 fun l l' h hp => absurd hp (d2 l l' h)) ![3, 1, 0, 2]
    (by decide) hm2 (card_filter_le_two (by decide)) 0
    fun l l' h hp => absurd hp (d2 l l' (ne_of_lt h))
  have q3 := red ![c, t, a, b] (inj _ _ hm3 fun l l' h hp => absurd hp (d3 l l' h)) ![3, 0, 1, 2]
    (by decide) hm3 (card_filter_le_two (by decide)) 0
    fun l l' h hp => absurd hp (d3 l l' (ne_of_lt h))
  rw [show badDiamond5Taxon ![3, 2, 0, 1] = ![0, 3, 1, 2] by decide] at q1
  rw [show badDiamond5Taxon ![3, 1, 0, 2] = ![0, 2, 1, 3] by decide] at q2
  rw [show badDiamond5Taxon ![3, 0, 1, 2] = ![0, 1, 2, 3] by decide] at q3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at q1 q2 q3
  refine ⟨by rw [ex, q1, q2], by rw [ey, q3, q2], fun p hp p' hp' hpp hπ => ?_⟩
  -- a pair in the large component: the 5-taxon network with `t₁₁ = -log π`
  obtain ⟨-, -, es⟩ := badDiamond5_reparam_identifiable .pendantA 0 Ω.γ (Ω.edgeLen 1)
    (Ω.edgeLen 2) (-log (cyclePairSep Ω 2 p p')) (Ω.edgeLen 3) (Ω.edgeLen 0) 1
  have hm4 : ∀ l, (![c, p, a, p'] : Fin 4 → X) l ∈ Ω.component ((![3, 2, 1, 2] : Fin 4 → ℕ) l) :=
    fun l => by fin_cases l <;> assumption
  -- the two taxa that share a position are the second and the fourth
  have d4 : ∀ l l' : Fin 4, l < l' → (![3, 2, 1, 2] : Fin 4 → ℕ) l = ![3, 2, 1, 2] l' →
      l = 1 ∧ l' = 3 := by
    decide
  have q4 := red ![c, p, a, p'] (inj _ _ hm4 fun l l' h hp => by
      rcases lt_or_gt_of_ne h with h' | h'
      · obtain ⟨rfl, rfl⟩ := d4 l l' h' hp
        exact hpp
      · obtain ⟨rfl, rfl⟩ := d4 l' l h' hp.symm
        exact hpp.symm) ![3, 2, 1, 2] (by decide) hm4
    (card_filter_le_two (by decide)) (-log (cyclePairSep Ω 2 p p')) fun l l' hll hp => by
      obtain ⟨rfl, rfl⟩ := d4 l l' hll hp
      rw [neg_neg, exp_log hπ]
      rfl
  rw [show badDiamond5Taxon ![3, 2, 1, 2] = ![0, 3, 2, 4] by decide] at q4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at q4
  rw [neg_neg, exp_log hπ] at es
  rw [es, q4]

end Snaq
