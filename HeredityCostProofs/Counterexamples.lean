module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic

/-!
# Section 6 (continued). Exact witnesses

These are comparisons in fuel-molecule counts at a matched bath, with exact rational evaluations.

* At `k = 40` and `ε = 10/91`, abortion needs more than 900 incorporations per faithful copy.
* At `k = 48`, aborting on error and restarting costs more than 50 incorporations per faithful
  bit. At one fuel per incorporation this exceeds the supplied compositional cost benchmark of 30.
* `m = 17` fair-coin carriers cannot meet `T = 1000`, `δ = 1/100`.
-/

@[expose] public section

namespace HeredityCostProofs

/-- **40-site cost witness.** At `k = 40` and `ε = 10/91` (`s₀ = 8.1`),
the abort-and-restart model with conditional error probability `ε` at each reached site
costs more than 900 incorporations per faithful copy. -/
theorem abortion_witness_k40 : (900 : ℚ) < (((91 : ℚ) / 81) ^ 40 - 1) / (10 / 91) := by
  norm_num

/-- Per bit: more than 22 incorporations per bit of a faithful 40-mer. -/
theorem abortion_witness_per_bit : (22 : ℚ) < (((91 : ℚ) / 81) ^ 40 - 1) / (10 / 91) / 40 := by
  norm_num

/-- **48-site cost witness.** A single-step template aborts on the first error and
restarts at site one, with error probability `ε = 10/91` conditional on reaching each site.
The expected incorporation count per faithful 48-site word, divided by 48, exceeds 50.
Charging one fuel molecule per incorporation, including those in aborted attempts, gives
more than 50 fuel molecules per faithful bit. The supplied compositional cost benchmark
is `M φ = 12 · (5/2) = 30` fuel molecules per bit. Compositional reliability is outside
the scope of this comparison. -/
theorem specificity_reversal_k48 :
    (12 : ℚ) * (5 / 2) < (((91 : ℚ) / 81) ^ 48 - 1) / (10 / 91) / 48 ∧
      (50 : ℚ) < (((91 : ℚ) / 81) ^ 48 - 1) / (10 / 91) / 48 := by
  constructor <;> norm_num

/-- At `k = 40` the same template is still (barely) cheaper than `M φ = 11 · 5/2`. -/
theorem single_step_wins_k40 :
    (((91 : ℚ) / 81) ^ 40 - 1) / (10 / 91) / 40 < (11 : ℚ) * (5 / 2) := by
  norm_num

/-- Upper Bernoulli bound: `(1-y)^T (1+Ty) ≤ 1` for `0 ≤ y ≤ 1`. -/
theorem survival_upper {y : ℝ} (T : ℕ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - y) ^ T * (1 + T * y) ≤ 1 := by
  have hb : 1 + T * y ≤ (1 + y) ^ T := one_add_mul_le_pow (by linarith) T
  have h1 : 0 ≤ (1 - y) ^ T := pow_nonneg (by linarith) T
  have h2 : (1 - y) ^ T * (1 + y) ^ T ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by nlinarith) (by nlinarith)
  calc (1 - y) ^ T * (1 + T * y) ≤ (1 - y) ^ T * (1 + y) ^ T :=
        mul_le_mul_of_nonneg_left hb h1
    _ ≤ 1 := h2

/-- Fair-coin counterexample: `m = 17` carriers (`y = 2^{-16}`) over `T = 1000` divisions
survive with probability `< 99/100`. -/
theorem fair_coin_m17_fails : ((1 : ℝ) - (1 / 2) ^ 16) ^ 1000 < 99 / 100 := by
  have hu := survival_upper (y := (1 / 2 : ℝ) ^ 16) 1000 (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hpos : (0 : ℝ) < 1 + (1000 : ℕ) * (1 / 2 : ℝ) ^ 16 := by positivity
  have hle : ((1 : ℝ) - (1 / 2) ^ 16) ^ 1000 ≤ 1 / (1 + (1000 : ℕ) * (1 / 2 : ℝ) ^ 16) := by
    rw [le_div_iff₀ hpos]; exact hu
  have hnum : (1 : ℝ) / (1 + (1000 : ℕ) * (1 / 2 : ℝ) ^ 16) < 99 / 100 := by norm_num
  exact lt_of_le_of_lt hle hnum

end HeredityCostProofs
