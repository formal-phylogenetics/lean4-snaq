module

public import Snaq.Model
public import Phylogenetics.NMSC.Level1.Sampling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # The pseudolikelihood of a network (main text, "Pseudolikelihood on a network" and "Network
estimation procedure")

* `Snaq.pseudolikelihood` (`eq:pseudolik`): `L = ∏_{s ∈ S} CF_{q₁}^{X_{q₁}} CF_{q₂}^{X_{q₂}}
  CF_{q₃}^{X_{q₃}}`, the product over a collection `S` of 4-taxon sets `s = {a, b, c, d}` with
  the quartets `q₁ = ab|cd`, `q₂ = ac|bd`, `q₃ = ad|bc` and the numbers `X_{qᵢ}` of gene trees that
  display them.
* `Snaq.prob_quartets_eq` (`snaq:multinomial`): for gene trees `G₁, …, G_g` drawn independently
  from the network multispecies coalescent ("unlinked loci"), the probability of observing the
  quartets `q_{k(1)}, …, q_{k(g)}` on a 4-taxon set is `CF_{q₁}^{X_{q₁}} CF_{q₂}^{X_{q₂}}
  CF_{q₃}^{X_{q₃}}`, the factor of `s` in `L`: the likelihood of the counts, up to the
  multinomial coefficient, which does not depend on the network.
* `Snaq.initialLength` (`snaq:init`): `t = -log((3/2)(1 - CF̄))` is the internal length of the
  quartet tree whose major quartet CF is `CF̄` (the paper prints `-log(1 - (3/2)CF̄)`,
  `Snaq.initialLength_printed`).
* `Snaq.choose_four_tendsto` (`snaq:count4`): the number of 4-taxon sets grows like `n⁴/24`.
* `Snaq.maxPseudolikelihood_mono` (`snaq:hmono`): the maximum pseudolikelihood over networks with at
  most `h` hybridizations can only grow with `h`.
* `Snaq.bucky_prior_one` (`snaq:bucky`): BUCKy's prior probability `(1 + α/3)/(1 + α)` that two genes
  share their quartet is `2/3` for `α = 1`. -/

@[expose] public noncomputable section

namespace Snaq

open Finset Real MeasureTheory ProbabilityTheory

universe u

/-! ### The pseudolikelihood -/

/-- The quartet CFs of the three quartets of the 4-taxon set `(a, b, c, d)`:
`q₁ = ab|cd`, `q₂ = ac|bd`, `q₃ = ad|bc`. -/
def quartetCFs {X : Type u} [DecidableEq X] (N : Net X) (s : X × X × X × X) : Fin 3 → ℝ :=
  ![N.quartetCF s.1 s.2.1 s.2.2.1 s.2.2.2, N.quartetCF s.1 s.2.2.1 s.2.1 s.2.2.2,
    N.quartetCF s.1 s.2.2.2 s.2.1 s.2.2.1]

/-- **The pseudolikelihood** (`eq:pseudolik`): for a collection `S` of 4-taxon sets and the numbers
`X s i` of gene trees that display the quartet `qᵢ` of `s`,
`L = ∏_{s ∈ S} ∏ᵢ CF_{qᵢ(s)}^{X s i}`. -/
def pseudolikelihood {X : Type u} [DecidableEq X] (N : Net X) (S : Finset (X × X × X × X))
    (count : X × X × X × X → Fin 3 → ℕ) : ℝ :=
  ∏ s ∈ S, ∏ i, quartetCFs N s i ^ count s i

/-! ### Unlinked loci -/

/-- Whether the gene tree `G` displays the quartet `qᵢ` of the 4-taxon set `s`. -/
def displaysQuartet {X : Type u} [DecidableEq X] (G : Finset (Finset X)) (s : X × X × X × X) :
    Fin 3 → Bool :=
  ![Phylogenetics.geneTreeDisplays G s.1 s.2.1 s.2.2.1 s.2.2.2,
    Phylogenetics.geneTreeDisplays G s.1 s.2.2.1 s.2.1 s.2.2.2,
    Phylogenetics.geneTreeDisplays G s.1 s.2.2.2 s.2.1 s.2.2.1]

/-- The first quartet, `q₁ = ab|cd`, of `s = (a, b, c, d)`. -/
theorem displaysQuartet_zero {X : Type u} [DecidableEq X] (G : Finset (Finset X))
    (s : X × X × X × X) :
    displaysQuartet G s 0 = Phylogenetics.geneTreeDisplays G s.1 s.2.1 s.2.2.1 s.2.2.2 :=
  Matrix.cons_val_zero _ _

/-- The second quartet, `q₂ = ac|bd`, of `s = (a, b, c, d)`. -/
theorem displaysQuartet_one {X : Type u} [DecidableEq X] (G : Finset (Finset X))
    (s : X × X × X × X) :
    displaysQuartet G s 1 = Phylogenetics.geneTreeDisplays G s.1 s.2.2.1 s.2.1 s.2.2.2 :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- The third quartet, `q₃ = ad|bc`, of `s = (a, b, c, d)`. -/
theorem displaysQuartet_two {X : Type u} [DecidableEq X] (G : Finset (Finset X))
    (s : X × X × X × X) :
    displaysQuartet G s 2 = Phylogenetics.geneTreeDisplays G s.1 s.2.2.2 s.2.1 s.2.2.1 :=
  (Matrix.cons_val_two _ _).trans ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans
    (Matrix.head_cons _ _))

/-- The CF of the first quartet, `q₁ = ab|cd`. -/
theorem quartetCFs_zero {X : Type u} [DecidableEq X] (N : Net X) (s : X × X × X × X) :
    quartetCFs N s 0 = N.quartetCF s.1 s.2.1 s.2.2.1 s.2.2.2 :=
  Matrix.cons_val_zero _ _

/-- The CF of the second quartet, `q₂ = ac|bd`. -/
theorem quartetCFs_one {X : Type u} [DecidableEq X] (N : Net X) (s : X × X × X × X) :
    quartetCFs N s 1 = N.quartetCF s.1 s.2.2.1 s.2.1 s.2.2.2 :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- The CF of the third quartet, `q₃ = ad|bc`. -/
theorem quartetCFs_two {X : Type u} [DecidableEq X] (N : Net X) (s : X × X × X × X) :
    quartetCFs N s 2 = N.quartetCF s.1 s.2.2.2 s.2.1 s.2.2.1 :=
  (Matrix.cons_val_two _ _).trans ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans
    (Matrix.head_cons _ _))

/-- **The likelihood of the quartets of a 4-taxon set** (`snaq:multinomial`). Let `G₁, …, G_g` be
independent gene trees, each distributed as the gene tree of the network multispecies coalescent
on `N` (one lineage per taxon). The probability that `G_j` displays the quartet `q_{k(j)}` of the
4-taxon set `s` for every `j` is `∏ᵢ CF_{qᵢ}^{Xᵢ}`, where `Xᵢ` is the number of `j` with
`k(j) = i`. -/
theorem prob_quartets_eq {X : Type u} [Fintype X] [DecidableEq X] {N : Net X}
    (hN : N.toPhylo.leaves.Nodup) {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Finset (Finset X))] [MeasurableSingletonClass (Finset (Finset X))]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : ℕ} (G : Fin g → Ω → Finset (Finset X))
    (hG : ∀ j, Measurable (G j)) (hind : iIndepFun G P)
    (hlaw : ∀ j T, P.real (G j ⁻¹' {T}) = N.toPhylo.geneTreeDist id T)
    (s : X × X × X × X) (hab : s.1 ≠ s.2.1) (hac : s.1 ≠ s.2.2.1) (had : s.1 ≠ s.2.2.2)
    (hbc : s.2.1 ≠ s.2.2.1) (hbd : s.2.1 ≠ s.2.2.2) (hcd : s.2.2.1 ≠ s.2.2.2) (k : Fin g → Fin 3) :
    P.real {ω | ∀ j, displaysQuartet (G j ω) s (k j) = true} =
      ∏ i, quartetCFs N s i ^ #(univ.filter fun j => k j = i) := by
  -- one gene tree: the probability that it displays `qᵢ` is `CF_{qᵢ}`
  have hone : ∀ j i, P.real {ω | displaysQuartet (G j ω) s i = true} = quartetCFs N s i := by
    intro j i
    fin_cases i
    · simp only [Fin.zero_eta, displaysQuartet_zero, quartetCFs_zero, Net.quartetCF_toPhylo]
      exact Phylogenetics.measureReal_geneTreeDisplays hN P (G j) (hG j) (hlaw j) hab hac had hbc
        hbd hcd
    · simp only [Fin.mk_one, displaysQuartet_one, quartetCFs_one, Net.quartetCF_toPhylo]
      exact Phylogenetics.measureReal_geneTreeDisplays hN P (G j) (hG j) (hlaw j) hac hab had
        hbc.symm hcd hbd
    · simp only [Fin.reduceFinMk, displaysQuartet_two, quartetCFs_two, Net.quartetCF_toPhylo]
      exact Phylogenetics.measureReal_geneTreeDisplays hN P (G j) (hG j) (hlaw j) had hab hac
        hbd.symm hcd.symm hbc
  -- independence across loci
  have hset : {ω | ∀ j, displaysQuartet (G j ω) s (k j) = true} =
      ⋂ j ∈ (univ : Finset (Fin g)), G j ⁻¹' {T | displaysQuartet T s (k j) = true} := by
    ext ω
    simp
  have hmeas := hind.measure_inter_preimage_eq_mul univ
    (sets := fun j => {T | displaysQuartet T s (k j) = true}) (fun j _ => (Set.toFinite _).measurableSet)
  rw [hset, measureReal_def, hmeas, ENNReal.toReal_prod]
  simp only [← measureReal_def]
  have hfac : ∀ j, P.real (G j ⁻¹' {T | displaysQuartet T s (k j) = true}) = quartetCFs N s (k j) :=
    fun j => hone j (k j)
  simp only [hfac]
  rw [← Finset.prod_fiberwise univ k (fun j => quartetCFs N s (k j))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], prod_const]

/-! ### The starting branch lengths -/

/-- **The starting branch lengths** (`snaq:init`), with the misprint corrected: for an average
observed CF `CF̄ ∈ [1/3, 1)` of the quartets that span a branch, `t = -log((3/2)(1 - CF̄))` is a
length `≥ 0` for which the quartet tree's major CF `1 - (2/3)e^{-t}` is `CF̄`. The main text and
S1 Text, §4, print `t = -log(1 - (3/2)CF̄)`, which `initialLength_printed` refutes. -/
theorem initialLength (cf : ℝ) (h₀ : 1 / 3 ≤ cf) (h₁ : cf < 1) :
    0 ≤ -log (3 / 2 * (1 - cf)) ∧ 1 - 2 / 3 * exp (-(-log (3 / 2 * (1 - cf)))) = cf := by
  have hpos : 0 < 3 / 2 * (1 - cf) := by linarith
  refine ⟨?_, ?_⟩
  · have := log_nonpos hpos.le (by linarith)
    linarith
  · rw [neg_neg, exp_log hpos]
    ring

/-- **The printed starting length is not the inverse** (finding on `snaq:init`): for `CF̄ = 1/2`, the
printed `t = -log(1 - (3/2)CF̄) = log 4` gives the quartet tree the major CF `5/6`, not `1/2`; and for
`CF̄ > 2/3` the logarithm's argument is negative. -/
theorem initialLength_printed :
    1 - 2 / 3 * exp (-(-log (1 - 3 / 2 * (1 / 2 : ℝ)))) = 5 / 6 ∧
      ∀ cf : ℝ, 2 / 3 < cf → 1 - 3 / 2 * cf < 0 := by
  refine ⟨?_, fun cf h => by linarith⟩
  rw [neg_neg, exp_log (by norm_num)]
  norm_num

/-! ### The number of 4-taxon sets -/

/-- **The number of 4-taxon sets** (`snaq:count4`; Discussion): `C(n, 4) ~ n⁴/24`. -/
theorem choose_four_tendsto :
    Filter.Tendsto (fun n : ℕ => (n.choose 4 : ℝ) / ((n : ℝ) ^ 4 / 24)) Filter.atTop (nhds 1) := by
  have h : ∀ n : ℕ, 4 ≤ n → (n.choose 4 : ℝ) / ((n : ℝ) ^ 4 / 24) =
      (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (1 - 3 / (n : ℝ)) := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hc : (n.choose 4 : ℝ) = (n : ℝ) * (n - 1) * (n - 2) * (n - 3) / 24 := by
      rw [Nat.choose_eq_descFactorial_div_factorial, Nat.cast_div (Nat.factorial_dvd_descFactorial n 4)
        (by positivity)]
      simp [Nat.descFactorial, Nat.factorial]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
        Nat.cast_sub (by omega : 3 ≤ n)]
      try ring
    rw [hc]
    field_simp
  have hlim : Filter.Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (1 - 3 / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    have hk : ∀ k : ℝ, Filter.Tendsto (fun n : ℕ => 1 - k / (n : ℝ)) Filter.atTop (nhds 1) := by
      intro k
      have := tendsto_const_nhds (x := (1 : ℝ)) (f := (Filter.atTop : Filter ℕ)) |>.sub
        (tendsto_const_div_atTop_nhds_zero_nat k)
      simpa using this
    have := ((hk 1).mul (hk 2)).mul (hk 3)
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  exact (h n hn).symm

/-! ### More hybridizations -/

universe v

mutual
/-- The number of hybridizations of a network term: its number of cycles. -/
def Net.numHyb {X : Type v} : Net X → ℕ
  | .leaf _ => 0
  | .tree _ N₁ _ N₂ => N₁.numHyb + N₂.numHyb
  | .cycle _ S₁ S₂ _ N => 1 + S₁.numHyb + S₂.numHyb + N.numHyb

/-- The number of hybridizations of the networks hanging from a side. -/
def Side.numHyb {X : Type v} : Side X → ℕ
  | .hyb _ => 0
  | .node _ _ N S => N.numHyb + S.numHyb
end

/-- **More hybridizations can only improve the pseudolikelihood** (`snaq:hmono`; "Since the
pseudolikelihood can only improve when hybridizations are added"): the maximum pseudolikelihood
over a class of networks with at most `h` hybridizations is at most that with at most `h'`
hybridizations, for `h ≤ h'`, whenever the latter is bounded and the former class is nonempty. -/
theorem maxPseudolikelihood_mono {X : Type u} [DecidableEq X] (C : Set (Net X))
    (S : Finset (X × X × X × X)) (count : X × X × X × X → Fin 3 → ℕ) {h h' : ℕ} (hh : h ≤ h')
    (hne : {N ∈ C | N.numHyb ≤ h}.Nonempty)
    (hbdd : BddAbove ((fun N => pseudolikelihood N S count) '' {N ∈ C | N.numHyb ≤ h'})) :
    sSup ((fun N => pseudolikelihood N S count) '' {N ∈ C | N.numHyb ≤ h}) ≤
      sSup ((fun N => pseudolikelihood N S count) '' {N ∈ C | N.numHyb ≤ h'}) :=
  csSup_le_csSup hbdd (hne.image _) (Set.image_mono fun _ hN => ⟨hN.1, hN.2.trans hh⟩)

/-! ### BUCKy's prior -/

/-- **BUCKy's prior** (`snaq:bucky`): the prior probability `(1 + α/3)/(1 + α)` that two genes share
their quartet is `2/3` for `α = 1` (about `0.667`), against `1/3` for genes that match by
chance. -/
theorem bucky_prior_one : (1 + (1 : ℝ) / 3) / (1 + 1) = 2 / 3 := by norm_num

end Snaq
