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
# Section 3. Templates: copying is free, errors are not

* The tail odds lie between the energetic and the kinetic odds.
* The zero-order growth criterion `v > 0 ↔ b K > 1`.
* The entropy production per incorporated unit, `Σ p log (1 + v/ν) ≥ 0`, vanishes at `v = 0`.
* Abortion at the first error: the geometric cost identity and the exponential lower bound.
* The kinetic proofreading tax `log (1 − x + s₀ x) ≤ (s₀ − 1)(−log (1 − x))`, summed over any
  finite pipeline, and the resulting cost floor.
-/

@[expose] public section

namespace HeredityCostProofs

open Real Finset

section Tail

/-- Bennett tail odds at velocity `v`. -/
noncomputable def tailOdds (skin nuc nuw v : ℝ) : ℝ := skin * ((v + nuw) / (v + nuc))

/-- Specificity ceiling: if correct units are held at least as tightly (`nuc ≤ nuw`), the tail
odds lie between the kinetic odds `skin` and the energetic odds `skin * nuw / nuc`. -/
theorem tailOdds_between {skin nuc nuw v : ℝ} (hs : 0 < skin) (hc : 0 < nuc) (hcw : nuc ≤ nuw)
    (hv : 0 ≤ v) :
    skin ≤ tailOdds skin nuc nuw v ∧ tailOdds skin nuc nuw v ≤ skin * (nuw / nuc) := by
  unfold tailOdds
  have hvc : 0 < v + nuc := by linarith
  constructor
  · have : 1 ≤ (v + nuw) / (v + nuc) := by
      rw [le_div_iff₀ hvc]; linarith
    nlinarith
  · have : (v + nuw) / (v + nuc) ≤ nuw / nuc := by
      rw [div_le_div_iff₀ hvc hc]; nlinarith
    exact mul_le_mul_of_nonneg_left this hs.le

/-- Mirror case `nuw ≤ nuc`. -/
theorem tailOdds_between' {skin nuc nuw v : ℝ} (hs : 0 < skin) (hw : 0 < nuw) (hwc : nuw ≤ nuc)
    (hv : 0 ≤ v) :
    skin * (nuw / nuc) ≤ tailOdds skin nuc nuw v ∧ tailOdds skin nuc nuw v ≤ skin := by
  unfold tailOdds
  have hc : 0 < nuc := lt_of_lt_of_le hw hwc
  have hvc : 0 < v + nuc := by linarith
  constructor
  · have : nuw / nuc ≤ (v + nuw) / (v + nuc) := by
      rw [div_le_div_iff₀ hc hvc]; nlinarith
    exact mul_le_mul_of_nonneg_left this hs.le
  · have : (v + nuw) / (v + nuc) ≤ 1 := by
      rw [div_le_iff₀ hvc]; linarith
    nlinarith

/-- Zero-order velocity `v = ν (b K - 1)` is positive iff `b K > 1`. -/
theorem zero_order_velocity_pos {nu b K : ℝ} (hnu : 0 < nu) :
    0 < nu * (b * K - 1) ↔ 1 < b * K := by
  constructor
  · intro h
    by_contra hh
    have hh' : b * K ≤ 1 := not_lt.mp hh
    nlinarith
  · intro h; exact mul_pos hnu (by linarith)

/-- Zero-order composition: at `v = ν (b K - 1)` the tail law gives `p_σ = K_σ / K`. -/
theorem zero_order_composition {nu b Ks K : ℝ} (hnu : 0 < nu) (hb : 0 < b) (hK : 0 < K) :
    b * (Ks * nu) / (nu * (b * K - 1) + nu) = Ks / K := by
  have : nu * (b * K - 1) + nu = nu * b * K := by ring
  rw [this]
  field_simp

/-- Entropy production per incorporated unit, `Σ p_σ log (1 + v/ν_σ)`, is nonnegative. -/
theorem ep_per_unit_nonneg {ι : Type*} (s : Finset ι) (p nu : ι → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hnu : ∀ i ∈ s, 0 < nu i) :
    0 ≤ ∑ i ∈ s, p i * Real.log (1 + v / nu i) := by
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (hp i hi)
  apply Real.log_nonneg
  have := div_nonneg hv (hnu i hi).le
  linarith

/-- For a finite distribution with strictly positive removal rate `ν_i` on its support,
the entropy production per incorporated unit at zero velocity is `Σ_i p_i log(1 + 0/ν_i) = 0`. -/
theorem ep_per_unit_zero {ι : Type*} (s : Finset ι) (p nu : ι → ℝ) :
    ∑ i ∈ s, p i * Real.log (1 + 0 / nu i) = 0 := by
  simp

/-- The tail law reproduces the EP decomposition: `log (b K_σ / p_σ) = log (1 + v/ν_σ)` when
`p_σ = b k_σ / (v + ν_σ)` and `K_σ = k_σ / ν_σ`. -/
theorem tail_log_ratio {b k nu v : ℝ} (hb : 0 < b) (hk : 0 < k) (hnu : 0 < nu) (hv : 0 ≤ v) :
    Real.log (b * (k / nu) / (b * k / (v + nu))) = Real.log (1 + v / nu) := by
  congr 1
  have hvn : 0 < v + nu := by linarith
  field_simp
  ring

end Tail

section Abortion

/-- Expected incorporations per attempt (abort at first mismatch) is the geometric sum. -/
theorem abortion_attempt_sum {ε : ℝ} (hε : ε ≠ 0) (k : ℕ) :
    ∑ j ∈ range k, (1 - ε) ^ j = (1 - (1 - ε) ^ k) / ε := by
  have h1 : (1 - ε) - 1 ≠ 0 := by intro h; apply hε; linarith
  rw [geom_sum_eq (by intro h; apply hε; linarith) k]
  field_simp
  ring

/-- **Cost per faithful copy.** Each attempt starts at the first site and aborts on the
first error. Conditional on reaching any site, its error probability is the same `0 < ε < 1`
on every attempt. Site `j + 1` is reached with probability `(1 − ε)^j`, and all `k` sites
succeed with probability `(1 − ε)^k`. Dividing the expected incorporations per attempt by
this success probability gives `((1 − ε)^(−k) − 1)/ε` incorporations per faithful copy,
including incorporations spent on failed attempts. -/
theorem abortion_cost_identity {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    (∑ j ∈ range k, (1 - ε) ^ j) / (1 - ε) ^ k = (((1 - ε) ^ k)⁻¹ - 1) / ε := by
  rw [abortion_attempt_sum hε.ne' k]
  have hq : 0 < (1 - ε) ^ k := pow_pos (by linarith) k
  field_simp

/-- Exponential wall: `(1-ε)^{-k} ≥ exp (k ε)`. -/
theorem abortion_exp_wall {ε : ℝ} (hε1 : ε < 1) (k : ℕ) :
    Real.exp (k * ε) ≤ ((1 - ε) ^ k)⁻¹ := by
  have h1 : 1 - ε ≤ Real.exp (-ε) := by
    have := Real.add_one_le_exp (-ε); linarith
  have hpos : 0 < 1 - ε := by linarith
  have hk : (1 - ε) ^ k ≤ Real.exp (-ε) ^ k := pow_le_pow_left₀ hpos.le h1 k
  rw [← Real.exp_nat_mul] at hk
  have hq : 0 < (1 - ε) ^ k := pow_pos hpos k
  rw [le_inv_comm₀ (Real.exp_pos _) hq, ← Real.exp_neg]
  calc (1 - ε) ^ k ≤ Real.exp (k * -ε) := hk
    _ = Real.exp (-(k * ε)) := by ring_nf

/-- For a length-`k` copy that aborts on the first error and restarts at site one,
assume the error probability is `0 < ε < 1` conditional on reaching each site of each
attempt. The expected incorporation count per faithful copy, `((1 − ε)^(−k) − 1)/ε`,
is at least `(exp(k ε) − 1)/ε`. -/
theorem abortion_cost_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    (Real.exp (k * ε) - 1) / ε ≤ (((1 - ε) ^ k)⁻¹ - 1) / ε := by
  apply div_le_div_of_nonneg_right _ hε.le
  linarith [abortion_exp_wall hε1 k]

end Abortion

section Proofreading

/-- Canonical Hopfield stage: pass probabilities `s0/(1+s0)` (correct) and `1/(1+s0)` (wrong)
give odds gain exactly `s0`. -/
theorem hopfield_stage_gain {s0 : ℝ} (hs : 0 < s0) :
    (s0 / (1 + s0)) / (1 / (1 + s0)) = s0 := by
  have : (1 + s0) ≠ 0 := by linarith
  field_simp

/-- `n` canonical stages after a single-step incorporation at odds `s0`: odds `s0^(n+1)`. -/
theorem hopfield_odds (s0 : ℝ) (n : ℕ) : s0 * s0 ^ n = s0 ^ (n + 1) := by
  ring

/-- Number of stages: if `(n+1) log s0 ≥ log X` then `s0^(n+1) ≥ X`. -/
theorem stages_suffice {s0 X : ℝ} (hs : 0 < s0) (hX : 0 < X) (n : ℕ)
    (h : Real.log X ≤ (n + 1) * Real.log s0) : X ≤ s0 ^ (n + 1) := by
  have hp : 0 < s0 ^ (n + 1) := pow_pos hs _
  rw [← Real.log_le_log_iff hX hp, Real.log_pow]
  push_cast
  linarith

/-- General discard stage: correct discard probability `x`, wrong discard odds `s0` times larger.
Its odds gain is `1 - x + s0 x`. -/
theorem discard_stage_gain {s0 x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hs : 0 < s0) :
    (1 - x) / (1 / (1 + s0 * x / (1 - x))) = 1 - x + s0 * x := by
  have h1 : 1 - x ≠ 0 := by linarith
  have h2 : 1 + s0 * x / (1 - x) ≠ 0 := by
    have : 0 ≤ s0 * x / (1 - x) := div_nonneg (mul_nonneg hs.le hx0) (by linarith)
    linarith
  field_simp

/-- Proofreading tax, one stage: `log (1 - x + s0 x) ≤ (s0 - 1) (-log (1 - x))`. -/
theorem proofreading_tax_stage {s0 x : ℝ} (hs : 1 ≤ s0) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x + s0 * x) ≤ (s0 - 1) * (-Real.log (1 - x)) := by
  have hpos : 0 < 1 - x + s0 * x := by nlinarith
  have h1 : Real.log (1 - x + s0 * x) ≤ (s0 - 1) * x := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have h2 : x ≤ -Real.log (1 - x) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
    linarith
  calc Real.log (1 - x + s0 * x) ≤ (s0 - 1) * x := h1
    _ ≤ (s0 - 1) * (-Real.log (1 - x)) := mul_le_mul_of_nonneg_left h2 (by linarith)

/-- Proofreading tax, any finite pipeline: total log-gain ≤ `(s0 - 1)` × total log-loss of
correct units. Equivalently survival `S ≤ exp (-L/(s0-1))`. -/
theorem proofreading_tax {ι : Type*} (s : Finset ι) (x : ι → ℝ) {s0 : ℝ} (hs : 1 ≤ s0)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i < 1) :
    ∑ i ∈ s, Real.log (1 - x i + s0 * x i) ≤
      (s0 - 1) * (-Real.log (∏ i ∈ s, (1 - x i))) := by
  have hpos : ∀ i ∈ s, (1 - x i) ≠ 0 := fun i hi => by linarith [hx1 i hi]
  rw [Real.log_prod hpos, ← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => proofreading_tax_stage hs (hx0 i hi) (hx1 i hi)

/-- If `s₀ > 1` and `log G ≤ (s₀ − 1)(−log S)`, then `log(1/S) ≥ log G/(s₀ − 1)`.
For a positive kept fraction `0 < S ≤ 1` and positive gain `G = X/s₀ > 0`, the cost
`1/S` in correct monomers incorporated per accepted correct monomer is at least `G^(1/(s₀ − 1))`. -/
theorem proofreading_cost_floor {S G s0 : ℝ} (hs : 1 < s0)
    (h : Real.log G ≤ (s0 - 1) * (-Real.log S)) :
    Real.log G / (s0 - 1) ≤ Real.log (1 / S) := by
  rw [div_le_iff₀ (by linarith), one_div, Real.log_inv]
  linarith

end Proofreading

end HeredityCostProofs
