module

public import Snaq.Identifiability.Witness

/-! # The edges above the taxon of a bad diamond I are irrelevant

In a bad diamond I the hybrid component has one taxon: one lineage at most passes the child edge of
the hybrid node and the hybrid edges, so their lengths do not enter the quartet CFs (S1 Text, §3.2,
"they only have 1 descendant"). In the closed form, the separation of the hybrid component is never
read (`Snaq.pcf_irrelevant`: no pair there), and the lineage of the hybrid component is an end of
the path of the displayed tree, so that the edges `w₀` and `w₃` at the ends are never inner edges
of a quartet. `Snaq.reparam_witness` builds the networks with other lengths. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Finset

universe u

local notation "PNet" => Phylogenetics.Net

set_option maxHeartbeats 8000000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The closed form of a 4-cycle with one lineage at most at position `0`** does not read the
separation of position `0` nor the edges `w₀` and `w₃`. -/
theorem pcf_irrelevant (γ L : ℝ) (x x' : ℕ → ℝ) (h1 : x' 1 = x 1) (h2 : x' 2 = x 2) :
    ∀ pos : Fin 4 → ℕ, (∀ l, pos l < 4) →
      (#(univ.filter fun l => pos l = 0) ≤ 1 ∧ #(univ.filter fun l => pos l = 1) ≤ 2 ∧
        #(univ.filter fun l => pos l = 2) ≤ 2 ∧ #(univ.filter fun l => pos l = 3) ≤ 2) →
      ∀ π : ℕ → ℝ, pairCycleCFx 4 γ x π pos =
        pairCycleCFx 4 γ x' (fun i => (if i = 0 then L else 1) * π i) pos := by
  refine forall_pos _ _ fun p₀ h₀ p₁ h₁ p₂ h₂ p₃ h₃ hC π => ?_
  interval_cases p₀ <;> interval_cases p₁ <;> interval_cases p₂ <;> interval_cases p₃ <;>
    first
    | exact absurd hC (by decide)
    | (conv_lhs => pcf_eval); (conv_rhs => pcf_eval); (try rw [h1]); (try rw [h2])
      all_goals ring

variable {X : Type u} [DecidableEq X] {N : PNet X} (Ω : N.Cycle)

/-- **A network with the shape of `N`, under A1, with the quartet CFs of `N`**, whose cycle has the
components of `Ω`, the inheritance probability of `Ω`, the edge lengths `w'`, and the separations
of `Ω` multiplied by `lam`, if the closed form agrees at every placement of four lineages. -/
theorem reparam_witness (hA : A1 N) (w' lam : ℕ → ℝ)
    (hw' : ∀ m < Ω.size, w' m = Ω.edgeLen m ∨ 0 < w' m) (hlam : ∀ i, 0 < lam i)
    (hpend : ∀ i b M, (cyclePendants Ω).getD i none = some (b, M) → 0 < b - Real.log (lam i))
    (hhole : Ω.top ≠ N → ∀ ℓ ∈ Net.holeLens (Net.punch Ω.top N),
      0 < ℓ - Real.log (lam (Ω.side₁.nodes.length + 1)))
    (hcf : ∀ (pos : Fin 4 → ℕ) (π : ℕ → ℝ), (∀ l, pos l < Ω.size) →
      (∀ i, #(univ.filter fun l => pos l = i) ≤ 2) →
      (∀ i, #(univ.filter fun l => pos l = i) ≤ #(Ω.component i)) →
      pairCycleCFx Ω.size Ω.γ (expEdge Ω) π pos =
        pairCycleCFx Ω.size Ω.γ (fun m => Real.exp (-w' m)) (fun i => lam i * π i) pos) :
    ∃ (N₂ : PNet X) (Ω₂ : N₂.Cycle), Net.SameShape N N₂ ∧ A1 N₂ ∧
      Ω₂.components = Ω.components ∧ SameCFs N N₂ ∧ Ω₂.ℓ = Ω.ℓ - Real.log (lam 0) ∧
      ∀ m < Ω.size, Ω₂.edgeLen m = w' m := by
  set P : CycleParams := ⟨Ω.γ, targetEdge Ω w', lam⟩
  have hN := hA.1
  have hw : ∀ m < Ω.size, (reparamCycle Ω P).edgeLen m = w' m := fun m hm =>
    reparam_edgeLen_target Ω hN Ω.γ w' lam (fun h => (edgeLen_root_pos Ω hA h).ne') hm
  refine ⟨reparamNet Ω P, reparamCycle Ω P, sameShape_reparamNet Ω P,
    reparam_A1 Ω P hA (gamma_mem_A1 Ω hA) (targetEdge_A1 Ω hA w' hw') hpend hhole,
    reparamCycle_components Ω P hN,
    reparam_sameCFs Ω P hN hlam fun pos π hpos htwo hle => ?_, rfl, hw⟩
  rw [pairCycleCF_eq_x, pairCycleCF_eq_x, hcf pos π hpos htwo hle]
  exact pairCycleCFx_congr _ _ (fun m hm => by rw [hw m hm]) hpos

/-- **The child edge of the hybrid node and the hybrid edges of a 4-cycle with one taxon below the
hybrid node are irrelevant** (`Snaq.badDiamond1_irrelevant`): the child edge lengthened by `1`
(the separation of the hybrid component, never read, multiplied by `e^{-1}`), or the two hybrid
edges lengthened by `1`, give networks with the quartet CFs of `N` (`Snaq.pcf_irrelevant`). -/
theorem badDiamond1_irrelevant_witness (hA : A1 N) (hk : Ω.size = 4)
    (h0 : #(Ω.component 0) = 1) :
    (∃ (N₂ : PNet X) (Ω₂ : N₂.Cycle), Net.SameShape N N₂ ∧ A1 N₂ ∧
      Ω₂.components = Ω.components ∧ SameCFs N N₂ ∧ Ω₂.ℓ ≠ Ω.ℓ) ∧
    ∃ (N₂ : PNet X) (Ω₂ : N₂.Cycle), Net.SameShape N N₂ ∧ A1 N₂ ∧
      Ω₂.components = Ω.components ∧ SameCFs N N₂ ∧ Ω₂.edgeLen 0 ≠ Ω.edgeLen 0 ∧
      Ω₂.edgeLen 3 ≠ Ω.edgeLen 3 := by
  obtain ⟨c₀, hc₀, hlam⟩ := exists_lam_bound Ω hA
  have hC : ∀ pos : Fin 4 → ℕ, (∀ i, #(univ.filter fun l => pos l = i) ≤ 2) →
      (∀ i, #(univ.filter fun l => pos l = i) ≤ #(Ω.component i)) →
      #(univ.filter fun l => pos l = 0) ≤ 1 ∧ #(univ.filter fun l => pos l = 1) ≤ 2 ∧
        #(univ.filter fun l => pos l = 2) ≤ 2 ∧ #(univ.filter fun l => pos l = 3) ≤ 2 :=
    fun pos htwo hle => ⟨(hle 0).trans_eq h0, htwo 1, htwo 2, htwo 3⟩
  constructor
  · -- the child edge of the hybrid node lengthened by `1`
    set lam : ℕ → ℝ := fun i => if i = 0 then Real.exp (-1) else 1 with hlamdef
    obtain ⟨hpend, hhole⟩ := hlam lam fun i => by
      simp only [hlamdef]
      split_ifs
      · rw [Real.log_exp]; linarith
      · simpa using hc₀
    obtain ⟨N₂, Ω₂, hS, hA₂, hc, hcf, hℓ, -⟩ := reparam_witness Ω hA Ω.edgeLen lam
      (fun m _ => Or.inl rfl) (fun i => by simp only [hlamdef]; split_ifs <;> positivity)
      hpend hhole fun pos π hpos htwo hle => by
        rw [hk] at hpos ⊢
        exact pcf_irrelevant Ω.γ (Real.exp (-1)) _ _ rfl rfl pos hpos (hC pos htwo hle) π
    refine ⟨N₂, Ω₂, hS, hA₂, hc, hcf, ?_⟩
    rw [hℓ, hlamdef]
    simp
  · -- the hybrid edges lengthened by `1`
    set w' : ℕ → ℝ := fun m => if m = 0 ∨ m = 3 then Ω.edgeLen m + 1 else Ω.edgeLen m with hw'
    obtain ⟨hpend, hhole⟩ := hlam (fun _ => 1) fun i => by simpa using hc₀
    obtain ⟨N₂, Ω₂, hS, hA₂, hc, hcf, -, hw⟩ := reparam_witness Ω hA w' (fun _ => 1)
      (fun m hm => by
        simp only [hw']
        split_ifs
        · exact Or.inr (by linarith [edgeLen_nonneg_of_A1 Ω hA hm])
        · exact Or.inl rfl) (fun _ => one_pos) hpend hhole fun pos π hpos htwo hle => by
        rw [hk] at hpos ⊢
        have := pcf_irrelevant Ω.γ 1 (expEdge Ω) (fun m => Real.exp (-w' m))
          (by simp [hw', expEdge]) (by simp [hw', expEdge]) pos hpos (hC pos htwo hle) π
        simpa using this
    refine ⟨N₂, Ω₂, hS, hA₂, hc, hcf, ?_, ?_⟩
    · rw [hw 0 (by omega)]
      simp [hw']
    · rw [hw 3 (by omega)]
      simp [hw']

end Snaq
