module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Numerical values of the quartet CFs of S1 Text, §5

The five quartet CFs of `psiAlpha_quartetCF` and `psiBeta_quartetCF` (`Snaq.TriplesQuartets`) at
the parameters of S1 Text, §5: `α = 0.1`, `b₁ = b₂ = b₄ = 1`, `b₃ = 2`, `b₅ = 0` for `psiAlpha`, and
`β = 0.663163`, `l₂ = 1.951019`, `l₃ = 0.207841`, `l₁ = 1.841435` for `psiBeta`. The first four CFs
of the two networks agree to within `10⁻⁶`, and they lie within `10⁻⁵` of the values `0.18584`,
`0.69153`, `0.90743` and within `10⁻⁶` of `0.914114` printed in S1 Text. The fifth, `CF_{AB|CD}`,
is `0.92956` for `psiAlpha` and `0.956292` for `psiBeta`, to within `10⁻⁵` and `10⁻⁶`.

The proofs enclose each exponential between rational numbers: `exp (-1)` by
`Real.exp_neg_one_gt_d9` and `Real.exp_neg_one_lt_d9`, `exp (-k)` for `k = 2, 3, 4` as products of
these, and the exponentials of the decimal exponents as such a product times the exponential of a
small number, bounded by the partial sums of the exponential series (`Real.exp_bound`). -/

@[expose] public noncomputable section

namespace Snaq

open Real

/-! ### Enclosures -/

/-- An enclosure of `exp x` by the `n`-th partial sum of the exponential series. -/
private theorem exp_mem_of_partialSum {x lo hi : ℝ} (n : ℕ) (hn : 0 < n) (hx : |x| ≤ 1)
    (hlo : lo ≤ (∑ m ∈ Finset.range n, x ^ m / m.factorial) -
      |x| ^ n * (n.succ / (n.factorial * n)))
    (hhi : (∑ m ∈ Finset.range n, x ^ m / m.factorial) +
      |x| ^ n * (n.succ / (n.factorial * n)) ≤ hi) :
    lo ≤ exp x ∧ exp x ≤ hi := by
  have h := abs_le.1 (Real.exp_bound hx hn)
  constructor <;> linarith [h.1, h.2]

/-- The product of two enclosed nonnegative numbers, enclosed by weaker endpoints. -/
private theorem mul_mem {a b la ua lb ub l u : ℝ} (ha : la ≤ a ∧ a ≤ ua) (hb : lb ≤ b ∧ b ≤ ub)
    (hla : 0 ≤ la) (hlb : 0 ≤ lb) (hl : l ≤ la * lb) (hu : ua * ub ≤ u) :
    l ≤ a * b ∧ a * b ≤ u :=
  ⟨hl.trans (mul_le_mul ha.1 hb.1 hlb (hla.trans ha.1)),
    (mul_le_mul ha.2 hb.2 (hlb.trans hb.1) (hla.trans (ha.1.trans ha.2))).trans hu⟩

private theorem exp_neg_one_mem :
    (0.36787944116 : ℝ) ≤ exp (-1) ∧ exp (-1) ≤ 0.3678794412 :=
  ⟨exp_neg_one_gt_d9.le, exp_neg_one_lt_d9.le⟩

private theorem exp_neg_two_mem :
    (0.1353352832281 : ℝ) ≤ exp (-2) ∧ exp (-2) ≤ 0.1353352832577 := by
  rw [show (-2 : ℝ) = -1 + -1 by norm_num, exp_add]
  exact mul_mem exp_neg_one_mem exp_neg_one_mem (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private theorem exp_neg_three_mem :
    (0.0497870683631 : ℝ) ≤ exp (-3) ∧ exp (-3) ≤ 0.0497870683795 := by
  rw [show (-3 : ℝ) = -2 + -1 by norm_num, exp_add]
  exact mul_mem exp_neg_two_mem exp_neg_one_mem (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private theorem exp_neg_four_mem :
    (0.0183156388864 : ℝ) ≤ exp (-4) ∧ exp (-4) ≤ 0.0183156388945 := by
  rw [show (-4 : ℝ) = -2 + -2 by norm_num, exp_add]
  exact mul_mem exp_neg_two_mem exp_neg_two_mem (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- `exp (-l₃)`. -/
private theorem exp_l₃_mem :
    (0.8123361877164 : ℝ) ≤ exp (-(0.207841 : ℝ)) ∧ exp (-(0.207841 : ℝ)) ≤ 0.8123361879108 :=
  exp_mem_of_partialSum 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem exp_small₁_mem :
    (1.0502003967012 : ℝ) ≤ exp 0.048981 ∧ exp 0.048981 ≤ 1.050200396746 :=
  exp_mem_of_partialSum 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem exp_small₂_mem :
    (1.171828089494 : ℝ) ≤ exp 0.158565 ∧ exp 0.158565 ≤ 1.1718280906371 :=
  exp_mem_of_partialSum 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem exp_small₃_mem :
    (0.9519183639271 : ℝ) ≤ exp (-0.049276) ∧ exp (-0.049276) ≤ 0.9519183639735 :=
  exp_mem_of_partialSum 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem exp_small₄_mem :
    (0.9997050435067 : ℝ) ≤ exp (-0.000295) ∧ exp (-0.000295) ≤ 0.9997050435183 :=
  exp_mem_of_partialSum 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `exp (-l₂) = exp (-2) * exp 0.048981`. -/
private theorem exp_l₂_mem :
    (0.1421291681338 : ℝ) ≤ exp (-(1.951019 : ℝ)) ∧ exp (-(1.951019 : ℝ)) ≤ 0.142129168171 := by
  rw [show (-(1.951019 : ℝ)) = -2 + 0.048981 by norm_num, exp_add]
  exact mul_mem exp_neg_two_mem exp_small₁_mem (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- `exp (-l₁) = exp (-2) * exp 0.158565`. -/
private theorem exp_l₁_mem :
    (0.1585896863863 : ℝ) ≤ exp (-(1.841435 : ℝ)) ∧ exp (-(1.841435 : ℝ)) ≤ 0.1585896865758 := by
  rw [show (-(1.841435 : ℝ)) = -2 + 0.158565 by norm_num, exp_add]
  exact mul_mem exp_neg_two_mem exp_small₂_mem (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- `exp (-l₃ - l₁) = exp (-2) * exp (-0.049276)`. -/
private theorem exp_l₃_l₁_mem :
    (0.1288281413921 : ℝ) ≤ exp (-(0.207841 : ℝ) - 1.841435) ∧
      exp (-(0.207841 : ℝ) - 1.841435) ≤ 0.1288281414266 := by
  rw [show (-(0.207841 : ℝ) - 1.841435) = -2 + -0.049276 by norm_num, exp_add]
  exact mul_mem exp_neg_two_mem exp_small₃_mem (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- `exp (-l₁ - l₃) = exp (-2) * exp (-0.049276)`. -/
private theorem exp_l₁_l₃_mem :
    (0.1288281413921 : ℝ) ≤ exp (-(1.841435 : ℝ) - 0.207841) ∧
      exp (-(1.841435 : ℝ) - 0.207841) ≤ 0.1288281414266 := by
  rw [show (-(1.841435 : ℝ) - 0.207841) = -(0.207841 : ℝ) - 1.841435 by norm_num]
  exact exp_l₃_l₁_mem

/-- `exp (-l₃ - l₂ - l₁) = exp (-4) * exp (-0.000295)`. -/
private theorem exp_l₃_l₂_l₁_mem :
    (0.0183102365697 : ℝ) ≤ exp (-(0.207841 : ℝ) - 1.951019 - 1.841435) ∧
      exp (-(0.207841 : ℝ) - 1.951019 - 1.841435) ≤ 0.0183102365781 := by
  rw [show (-(0.207841 : ℝ) - 1.951019 - 1.841435) = -4 + -0.000295 by norm_num, exp_add]
  exact mul_mem exp_neg_four_mem exp_small₄_mem (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-! ### The quartet CFs of the first network -/

/-- `CF_{BC|AE}` of the first network: `α M(b₁) + (1 - α) m(b₂)`. -/
theorem psiAlpha_cf0_approx :
    |(1 / 10 : ℝ) * (1 - 2 / 3 * exp (-(1 : ℝ))) + (1 - 1 / 10) * (1 / 3 * exp (-(1 : ℝ))) -
      0.18584| < (10 : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨_, _⟩ := exp_neg_one_mem
  rw [show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num, abs_lt]
  constructor <;> linarith

/-- `CF_{BA|CE}` of the first network: `α m(b₁) + (1 - α) M(b₂)`. -/
theorem psiAlpha_cf1_approx :
    |(1 / 10 : ℝ) * (1 / 3 * exp (-(1 : ℝ))) + (1 - 1 / 10) * (1 - 2 / 3 * exp (-(1 : ℝ))) -
      0.69153| < (10 : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨_, _⟩ := exp_neg_one_mem
  rw [show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num, abs_lt]
  constructor <;> linarith

/-- `CF_{BE|CD}` of the first network. -/
theorem psiAlpha_cf2_approx :
    |(1 / 10 : ℝ) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 0)) +
        2 * (1 / 10) * (1 - 1 / 10) * (1 - exp (-(1 : ℝ)) + 1 / 3 * exp (-(1 : ℝ) - 1 - 1)) +
        (1 - 1 / 10) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 2)) -
      0.90743| < (10 : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨_, _⟩ := exp_neg_one_mem
  obtain ⟨_, _⟩ := exp_neg_three_mem
  have : exp (-(1 : ℝ) - 0) = exp (-1) := by norm_num
  have : exp (-(1 : ℝ) - 1 - 1) = exp (-3) := by norm_num
  have : exp (-(1 : ℝ) - 2) = exp (-3) := by norm_num
  rw [show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num, abs_lt]
  constructor <;> linarith

/-- `CF_{AE|CD}` of the first network. -/
theorem psiAlpha_cf3_approx :
    |(1 / 10 : ℝ) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 0 - 1)) +
        2 * (1 / 10) * (1 - 1 / 10) * (1 - exp (-(1 : ℝ)) + 1 / 3 * exp (-(1 : ℝ) - 1)) +
        (1 - 1 / 10) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 2)) -
      0.914114| < (10 : ℝ) ^ (-6 : ℤ) := by
  obtain ⟨_, _⟩ := exp_neg_one_mem
  obtain ⟨_, _⟩ := exp_neg_two_mem
  obtain ⟨_, _⟩ := exp_neg_three_mem
  have : exp (-(1 : ℝ) - 0 - 1) = exp (-2) := by norm_num
  have : exp (-(1 : ℝ) - 1) = exp (-2) := by norm_num
  have : exp (-(1 : ℝ) - 2) = exp (-3) := by norm_num
  rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num, abs_lt]
  constructor <;> linarith

/-- `CF_{AB|CD}` of the first network. -/
theorem psiAlpha_cf4_approx :
    |(1 / 10 : ℝ) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 0)) +
        2 * (1 / 10) * (1 - 1 / 10) * (1 - exp (-(1 : ℝ)) + 1 / 3 * exp (-(1 : ℝ) - 1)) +
        (1 - 1 / 10) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 2 - 1)) -
      0.92956| < (10 : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨_, _⟩ := exp_neg_one_mem
  obtain ⟨_, _⟩ := exp_neg_two_mem
  obtain ⟨_, _⟩ := exp_neg_four_mem
  have : exp (-(1 : ℝ) - 0) = exp (-1) := by norm_num
  have : exp (-(1 : ℝ) - 1) = exp (-2) := by norm_num
  have : exp (-(1 : ℝ) - 2 - 1) = exp (-4) := by norm_num
  rw [show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num, abs_lt]
  constructor <;> linarith

/-! ### The quartet CFs of the second network -/

/-- `CF_{BC|AE}` of the second network: `(1 - β) M(l₃) + β m(l₂)`. -/
theorem psiBeta_cf0_approx :
    |(1 - 0.663163 : ℝ) * (1 - 2 / 3 * exp (-(0.207841 : ℝ))) +
        0.663163 * (1 / 3 * exp (-(1.951019 : ℝ))) -
      0.18584| < (10 : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨_, _⟩ := exp_l₃_mem
  obtain ⟨_, _⟩ := exp_l₂_mem
  rw [show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num, abs_lt]
  constructor <;> linarith

/-- `CF_{BA|CE}` of the second network: `(1 - β) m(l₃) + β M(l₂)`. -/
theorem psiBeta_cf1_approx :
    |(1 - 0.663163 : ℝ) * (1 / 3 * exp (-(0.207841 : ℝ))) +
        0.663163 * (1 - 2 / 3 * exp (-(1.951019 : ℝ))) -
      0.69153| < (10 : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨_, _⟩ := exp_l₃_mem
  obtain ⟨_, _⟩ := exp_l₂_mem
  rw [show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num, abs_lt]
  constructor <;> linarith

/-- `CF_{BE|CD}` of the second network: `(1 - β) M(l₁) + β M(l₃ + l₁)`. -/
theorem psiBeta_cf2_approx :
    |(1 - 0.663163 : ℝ) * (1 - 2 / 3 * exp (-(1.841435 : ℝ))) +
        0.663163 * (1 - 2 / 3 * exp (-(0.207841 : ℝ) - 1.841435)) -
      0.90743| < (10 : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨_, _⟩ := exp_l₁_mem
  obtain ⟨_, _⟩ := exp_l₃_l₁_mem
  rw [show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num, abs_lt]
  constructor <;> linarith

/-- `CF_{AE|CD}` of the second network: `M(l₁ + l₃)`. -/
theorem psiBeta_cf3_approx :
    |1 - 2 / 3 * exp (-(1.841435 : ℝ) - 0.207841) - 0.914114| < (10 : ℝ) ^ (-6 : ℤ) := by
  obtain ⟨_, _⟩ := exp_l₁_l₃_mem
  rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num, abs_lt]
  constructor <;> linarith

/-- `CF_{AB|CD}` of the second network: `(1 - β) M(l₁) + β M(l₃ + l₂ + l₁)`. -/
theorem psiBeta_cf4_approx :
    |(1 - 0.663163 : ℝ) * (1 - 2 / 3 * exp (-(1.841435 : ℝ))) +
        0.663163 * (1 - 2 / 3 * exp (-(0.207841 : ℝ) - 1.951019 - 1.841435)) -
      0.956292| < (10 : ℝ) ^ (-6 : ℤ) := by
  obtain ⟨_, _⟩ := exp_l₁_mem
  obtain ⟨_, _⟩ := exp_l₃_l₂_l₁_mem
  rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num, abs_lt]
  constructor <;> linarith

/-! ### Comparison of the two networks -/

/-- The CFs `CF_{BC|AE}` of the two networks agree to within `10⁻⁶`. -/
theorem psiAlpha_psiBeta_cf0_close :
    |((1 / 10 : ℝ) * (1 - 2 / 3 * exp (-(1 : ℝ))) + (1 - 1 / 10) * (1 / 3 * exp (-(1 : ℝ)))) -
      ((1 - 0.663163 : ℝ) * (1 - 2 / 3 * exp (-(0.207841 : ℝ))) +
        0.663163 * (1 / 3 * exp (-(1.951019 : ℝ))))| < (10 : ℝ) ^ (-6 : ℤ) := by
  obtain ⟨_, _⟩ := exp_neg_one_mem
  obtain ⟨_, _⟩ := exp_l₃_mem
  obtain ⟨_, _⟩ := exp_l₂_mem
  rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num, abs_lt]
  constructor <;> linarith

/-- The CFs `CF_{BA|CE}` of the two networks agree to within `10⁻⁶`. -/
theorem psiAlpha_psiBeta_cf1_close :
    |((1 / 10 : ℝ) * (1 / 3 * exp (-(1 : ℝ))) + (1 - 1 / 10) * (1 - 2 / 3 * exp (-(1 : ℝ)))) -
      ((1 - 0.663163 : ℝ) * (1 / 3 * exp (-(0.207841 : ℝ))) +
        0.663163 * (1 - 2 / 3 * exp (-(1.951019 : ℝ))))| < (10 : ℝ) ^ (-6 : ℤ) := by
  obtain ⟨_, _⟩ := exp_neg_one_mem
  obtain ⟨_, _⟩ := exp_l₃_mem
  obtain ⟨_, _⟩ := exp_l₂_mem
  rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num, abs_lt]
  constructor <;> linarith

/-- The CFs `CF_{BE|CD}` of the two networks agree to within `10⁻⁶`. -/
theorem psiAlpha_psiBeta_cf2_close :
    |((1 / 10 : ℝ) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 0)) +
        2 * (1 / 10) * (1 - 1 / 10) * (1 - exp (-(1 : ℝ)) + 1 / 3 * exp (-(1 : ℝ) - 1 - 1)) +
        (1 - 1 / 10) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 2))) -
      ((1 - 0.663163 : ℝ) * (1 - 2 / 3 * exp (-(1.841435 : ℝ))) +
        0.663163 * (1 - 2 / 3 * exp (-(0.207841 : ℝ) - 1.841435)))| < (10 : ℝ) ^ (-6 : ℤ) := by
  obtain ⟨_, _⟩ := exp_neg_one_mem
  obtain ⟨_, _⟩ := exp_neg_three_mem
  obtain ⟨_, _⟩ := exp_l₁_mem
  obtain ⟨_, _⟩ := exp_l₃_l₁_mem
  have : exp (-(1 : ℝ) - 0) = exp (-1) := by norm_num
  have : exp (-(1 : ℝ) - 1 - 1) = exp (-3) := by norm_num
  have : exp (-(1 : ℝ) - 2) = exp (-3) := by norm_num
  rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num, abs_lt]
  constructor <;> linarith

/-- The CFs `CF_{AE|CD}` of the two networks agree to within `10⁻⁶`. -/
theorem psiAlpha_psiBeta_cf3_close :
    |((1 / 10 : ℝ) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 0 - 1)) +
        2 * (1 / 10) * (1 - 1 / 10) * (1 - exp (-(1 : ℝ)) + 1 / 3 * exp (-(1 : ℝ) - 1)) +
        (1 - 1 / 10) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 2))) -
      (1 - 2 / 3 * exp (-(1.841435 : ℝ) - 0.207841))| < (10 : ℝ) ^ (-6 : ℤ) := by
  obtain ⟨_, _⟩ := exp_neg_one_mem
  obtain ⟨_, _⟩ := exp_neg_two_mem
  obtain ⟨_, _⟩ := exp_neg_three_mem
  obtain ⟨_, _⟩ := exp_l₁_l₃_mem
  have : exp (-(1 : ℝ) - 0 - 1) = exp (-2) := by norm_num
  have : exp (-(1 : ℝ) - 1) = exp (-2) := by norm_num
  have : exp (-(1 : ℝ) - 2) = exp (-3) := by norm_num
  rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num, abs_lt]
  constructor <;> linarith

/-- The CF `CF_{AB|CD}` of the first network is below `0.93`, and that of the second is above
`0.95`. -/
theorem psiAlpha_cf4_lt_and_psiBeta_cf4_gt :
    (1 / 10 : ℝ) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 0)) +
        2 * (1 / 10) * (1 - 1 / 10) * (1 - exp (-(1 : ℝ)) + 1 / 3 * exp (-(1 : ℝ) - 1)) +
        (1 - 1 / 10) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 2 - 1)) < 0.93 ∧
      (0.95 : ℝ) < (1 - 0.663163 : ℝ) * (1 - 2 / 3 * exp (-(1.841435 : ℝ))) +
        0.663163 * (1 - 2 / 3 * exp (-(0.207841 : ℝ) - 1.951019 - 1.841435)) := by
  have hα := abs_lt.1 psiAlpha_cf4_approx
  have hβ := abs_lt.1 psiBeta_cf4_approx
  rw [show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num] at hα
  rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num] at hβ
  constructor <;> linarith [hα.1, hα.2, hβ.1, hβ.2]

/-- The CF `CF_{AB|CD}` of the first network is smaller than that of the second. -/
theorem psiAlpha_cf4_lt_psiBeta_cf4 :
    (1 / 10 : ℝ) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 0)) +
        2 * (1 / 10) * (1 - 1 / 10) * (1 - exp (-(1 : ℝ)) + 1 / 3 * exp (-(1 : ℝ) - 1)) +
        (1 - 1 / 10) ^ 2 * (1 - 2 / 3 * exp (-(1 : ℝ) - 2 - 1)) <
      (1 - 0.663163 : ℝ) * (1 - 2 / 3 * exp (-(1.841435 : ℝ))) +
        0.663163 * (1 - 2 / 3 * exp (-(0.207841 : ℝ) - 1.951019 - 1.841435)) := by
  have h := psiAlpha_cf4_lt_and_psiBeta_cf4_gt
  linarith [h.1, h.2]

end Snaq
