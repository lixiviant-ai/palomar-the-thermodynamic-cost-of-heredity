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
# Section 6. The holding floor and the crossover algebra

* The log-sum inequality, with an elementary proof via `log u ≥ 1 − 1/u`.
* The interconversion-edge floor `Σ (aᵢ − bᵢ) log (aᵢ/bᵢ) ≥ (A − B) log (A/B)`.
* The contrast form `(X − Y) log (X/Y) = n r log ((1+r)/(1−r))`.
* The fuel bound `W ≥ R τ − D₀ − c`, and survival without fuel `τ ≤ (D₀ + c)/R`.
* The signed gap between the bath ratio and the pump concentration ratio is `ℓ (b−1)/(ℓ+χ)`.
* The linear crossover algebra of forced takeover and reversal.
-/

@[expose] public section

namespace HeredityCostProofs

open Real Finset

section LogSum

/-- Pointwise: `a - b q ≤ a log (a/b) - a log q` (from `log u ≤ u - 1` at `u = b q / a`). -/
theorem logsum_term {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    a - b * q ≤ a * Real.log (a / b) - a * Real.log q := by
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hb hq) ha)
  rw [Real.log_div (mul_pos hb hq).ne' ha.ne', Real.log_mul hb.ne' hq.ne'] at h
  rw [Real.log_div ha.ne' hb.ne']
  have h2 : a * (Real.log b + Real.log q - Real.log a) ≤ a * (b * q / a - 1) :=
    mul_le_mul_of_nonneg_left h ha.le
  have h3 : a * (b * q / a - 1) = b * q - a := by
    rw [mul_sub, mul_one, mul_div_assoc', mul_comm a (b * q), mul_div_assoc, div_self ha.ne',
      mul_one]
  nlinarith

/-- Log-sum inequality. -/
theorem log_sum_inequality {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) (hs : s.Nonempty) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  have hA : 0 < ∑ i ∈ s, a i := Finset.sum_pos ha hs
  have hB : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hs
  have key : ∀ i ∈ s, a i - b i * ((∑ j ∈ s, a j) / (∑ j ∈ s, b j)) ≤
      a i * Real.log (a i / b i) - a i * Real.log ((∑ j ∈ s, a j) / (∑ j ∈ s, b j)) :=
    fun i hi => logsum_term (ha i hi) (hb i hi) (div_pos hA hB)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  have hc : (∑ i ∈ s, b i) * ((∑ j ∈ s, a j) / (∑ j ∈ s, b j)) = ∑ j ∈ s, a j := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hB.ne', mul_one]
  linarith

/-- Mirror-edge housekeeping floor: the edge-resolved entropy production of a mirror pair
dominates the coarse-grained one. -/
theorem mirror_floor {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) (hs : s.Nonempty) :
    ((∑ i ∈ s, a i) - ∑ i ∈ s, b i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, (a i - b i) * Real.log (a i / b i) := by
  have h1 := log_sum_inequality s a b ha hb hs
  have h2 := log_sum_inequality s b a hb ha hs
  have flip : ∀ x y : ℝ, Real.log (y / x) = -Real.log (x / y) := by
    intro x y
    rw [← Real.log_inv, inv_div]
  rw [flip (∑ i ∈ s, a i) (∑ i ∈ s, b i)] at h2
  have h3 : ∑ i ∈ s, b i * Real.log (b i / a i) = -∑ i ∈ s, b i * Real.log (a i / b i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [flip (a i) (b i)]; ring
  rw [h3] at h2
  have h4 : ∑ i ∈ s, (a i - b i) * Real.log (a i / b i) =
      ∑ i ∈ s, a i * Real.log (a i / b i) - ∑ i ∈ s, b i * Real.log (a i / b i) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  rw [h4]
  nlinarith

end LogSum

section Contrast

/-- For `n > 0` and `−1 < r < 1` both means `E X = n(1 + r)/2` and `E Y = n(1 − r)/2`
are positive. Then `(E X − E Y) log(E X/E Y) = n r log((1 + r)/(1 − r))`. In ordinary
real notation the right side is `2 n r artanh r`. -/
theorem contrast_form {n r : ℝ} (hn : 0 < n) (hr1 : r < 1) :
    (n * (1 + r) / 2 - n * (1 - r) / 2) * Real.log ((n * (1 + r) / 2) / (n * (1 - r) / 2)) =
      n * r * Real.log ((1 + r) / (1 - r)) := by
  have h1 : (n * (1 + r) / 2) / (n * (1 - r) / 2) = (1 + r) / (1 - r) := by
    have hr : (1 - r) ≠ 0 := by linarith
    have hd : n * (1 - r) / 2 ≠ 0 := by
      have : 0 < n * (1 - r) / 2 := by have := mul_pos hn (show 0 < 1 - r by linarith); linarith
      exact this.ne'
    rw [div_eq_div_iff hd hr]; ring
  rw [h1]; ring

/-- The floor is nonnegative for every contrast `0 ≤ r < 1`. -/
theorem contrast_floor_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ r * Real.log ((1 + r) / (1 - r)) := by
  apply mul_nonneg hr0
  apply Real.log_nonneg
  rw [le_div_iff₀ (by linarith)]; linarith

/-- Strictly positive for `0 < r < 1`. -/
theorem contrast_floor_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < r * Real.log ((1 + r) / (1 - r)) := by
  apply mul_pos hr0
  apply Real.log_pos
  rw [lt_div_iff₀ (by linarith)]; linarith

end Contrast

section Budget

/-- Fuel bound from the ensemble ledger `W = S + D₁ - D₀` with `S ≥ R τ`, `D₁ ≥ -c`. -/
theorem housekeeping_work {W S D0 D1 R τ c : ℝ} (hW : W = S + D1 - D0) (hS : R * τ ≤ S)
    (hD : -c ≤ D1) : R * τ - D0 - c ≤ W := by
  linarith

/-- Zero-fuel survival: without fuel a memory that dissipates at rate `≥ R > 0` lasts at most
`(D₀ + c)/R`. -/
theorem zero_fuel_survival {S D0 D1 R τ c : ℝ} (hR : 0 < R) (hW : 0 = S + D1 - D0)
    (hS : R * τ ≤ S) (hD : -c ≤ D1) : τ ≤ (D0 + c) / R := by
  rw [le_div_iff₀ hR]
  linarith

/-- For the supplied pump concentration ratio `X/Y = (ℓ + χ b)/(ℓ + χ)` with
`ℓ, χ > 0`, the signed gap `b − X/Y` equals `ℓ(b − 1)/(ℓ + χ)`. -/
theorem pump_gap {ell kappa b : ℝ} (hl : 0 < ell) (hk : 0 < kappa) :
    b - (ell + kappa * b) / (ell + kappa) = ell * (b - 1) / (ell + kappa) := by
  have hne : ell + kappa ≠ 0 := by linarith
  have key : (ell + kappa * b) / (ell + kappa) + ell * (b - 1) / (ell + kappa) = b := by
    rw [← add_div, div_eq_iff hne]; ring
  linarith [key]

/-- Pump ratio never exceeds the fuel activity (`b ≥ 1`). -/
theorem pump_ratio_le {ell kappa b : ℝ} (hl : 0 < ell) (hk : 0 < kappa) (hb : 1 ≤ b) :
    (ell + kappa * b) / (ell + kappa) ≤ b := by
  rw [div_le_iff₀ (by linarith)]; nlinarith

end Budget

section Crossover

/-- Template forced after `τ*`: if the template line has larger intercept but smaller slope. -/
theorem forced_after {At Bt Ac Bc τ : ℝ} (hB : Bt < Bc)
    (hτ : (At - Ac) / (Bc - Bt) < τ) : At + Bt * τ < Ac + Bc * τ := by
  have hpos : 0 < Bc - Bt := by linarith
  rw [div_lt_iff₀ hpos] at hτ
  linarith

/-- Reversal after `τ*`: if the template line has smaller intercept but larger slope. -/
theorem reversal_after {At Bt Ac Bc τ : ℝ} (hB : Bc < Bt)
    (hτ : (Ac - At) / (Bt - Bc) < τ) : Ac + Bc * τ < At + Bt * τ := by
  have hpos : 0 < Bt - Bc := by linarith
  rw [div_lt_iff₀ hpos] at hτ
  linarith

/-- Template always cheaper if both intercept and slope are smaller. -/
theorem template_always {At Bt Ac Bc τ : ℝ} (hA : At < Ac) (hB : Bt ≤ Bc) (hτ : 0 ≤ τ) :
    At + Bt * τ < Ac + Bc * τ := by
  nlinarith

/-- Reversal length: with template break slope `m k ℓ_seq f ln b` and composition slope
`M h`, the template slope exceeds the compositional one iff `k > M h /(m ℓ_seq f ln b)`. -/
theorem reversal_length {M h m lseq f lnb k : ℝ} (hd : 0 < m * lseq * f * lnb) :
    M * h < m * k * lseq * f * lnb ↔ M * h / (m * lseq * f * lnb) < k := by
  rw [div_lt_iff₀ hd]
  constructor <;> intro h' <;> linarith

end Crossover

end HeredityCostProofs
