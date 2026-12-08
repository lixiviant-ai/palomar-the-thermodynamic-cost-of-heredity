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
public import HeredityCostProofs.BalancedStage
public import HeredityCostProofs.LedgerExtensions
public import HeredityCostProofs.ReversibleCopolymer

/-!
# Sections 3, 4 and 6 (continued). The short steps between the formulas and the theorems

Each statement here closes a short step that the paper's theorems take between a formula
proved elsewhere and the statement as written.

* The discard-stage gain: discard odds `y/(1 − y) ≤ s₀ x/(1 − x)` imply the gain
  `(1 − x)/(1 − y) ≤ 1 − x + s₀ x`.
* The sharp cap is attained at `t = c/a`.
* The cap in its squared form: `1 ≤ G* ≤ min(s, b)`, `G*(s, 1) = 1`, and `G*` is non-decreasing
  in `s`.
* The stage-count bound `L/log b` tends to infinity as `b ↓ 1`.
* The pump's deficit `ℓ(b − 1)/(ℓ + χ)` tends to zero as `χ → ∞`.
* The entropy production of a set of reversible edges is at least that of any subset.
-/

@[expose] public section

namespace HeredityCostProofs

open Real Filter Topology

/-- **Discard-stage gain.** If a stage discards correct monomers with probability
`x < 1` and wrong ones with probability `y < 1`, and its discard odds favour wrong
monomers by at most `s₀` (`y/(1 − y) ≤ s₀ x/(1 − x)`), then its odds gain `(1 − x)/(1 − y)` is at
most `1 − x + s₀ x`. -/
theorem discard_gain_le {s0 x y : ℝ} (hx1 : x < 1) (hy1 : y < 1)
    (hodds : y / (1 - y) ≤ s0 * x / (1 - x)) :
    (1 - x) / (1 - y) ≤ 1 - x + s0 * x := by
  have hx : 0 < 1 - x := by linarith
  have hy : 0 < 1 - y := by linarith
  have e1 : 1 / (1 - y) = 1 + y / (1 - y) := by
    rw [one_add_div hy.ne', sub_add_cancel]
  have h1 : 1 / (1 - y) ≤ 1 + s0 * x / (1 - x) := by rw [e1]; linarith
  have e2 : (1 - x) / (1 - y) = (1 - x) * (1 / (1 - y)) := by ring
  have e3 : (1 - x) * (1 + s0 * x / (1 - x)) = 1 - x + s0 * x := by
    rw [mul_add, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hx.ne']
  rw [e2, ← e3]
  exact mul_le_mul_of_nonneg_left h1 hx.le

/-- **The sharp cap is attained.** For `a, c ≥ 1`, at `t = c/a` the ratio `g(t)/g(a² t)`, with
`g(t) = (c² + t)/(1 + t)`, equals `((1 + a c)/(a + c))²`. -/
theorem sharp_stage_cap_attained {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    ((c ^ 2 + c / a) / (1 + c / a)) / ((c ^ 2 + a ^ 2 * (c / a)) / (1 + a ^ 2 * (c / a))) =
      ((1 + a * c) / (a + c)) ^ 2 := by
  have ha0 : a ≠ 0 := by positivity
  have hc0 : c ≠ 0 := by positivity
  have hac : a + c ≠ 0 := by positivity
  have h1 : 1 + a * c ≠ 0 := by positivity
  have h2 : a + c * a ≠ 0 := by positivity
  have h3 : c * a + 1 ≠ 0 := by positivity
  have h4 : c ^ 2 * a + c ≠ 0 := by positivity
  have h5 : c ^ 2 + a * c ≠ 0 := by positivity
  field_simp
  ring

/-- **Bounds on the squared cap.** For `s, b ≥ 1`, `G*(s, b) = ((1 + √s √b)/(√s + √b))²`
satisfies `1 ≤ G* ≤ s` and `G* ≤ b`, and `G*(s, 1) = 1`. -/
theorem cap_sq_bounds {s b : ℝ} (hs : 1 ≤ s) (hb : 1 ≤ b) :
    1 ≤ ((1 + √s * √b) / (√s + √b)) ^ 2 ∧ ((1 + √s * √b) / (√s + √b)) ^ 2 ≤ s ∧
      ((1 + √s * √b) / (√s + √b)) ^ 2 ≤ b ∧ ((1 + √s * √1) / (√s + √1)) ^ 2 = 1 := by
  have ha : 1 ≤ √s := one_le_sqrt_of hs
  have hc : 1 ≤ √b := one_le_sqrt_of hb
  have h0 : 0 ≤ (1 + √s * √b) / (√s + √b) := by positivity
  have hge := cap_ge_one ha hc
  have hla := cap_le_specificity ha hc
  have hlc := cap_le_affinity ha hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · calc ((1 + √s * √b) / (√s + √b)) ^ 2 ≤ √s ^ 2 := pow_le_pow_left₀ h0 hla 2
      _ = s := Real.sq_sqrt (by linarith)
  · calc ((1 + √s * √b) / (√s + √b)) ^ 2 ≤ √b ^ 2 := pow_le_pow_left₀ h0 hlc 2
      _ = b := Real.sq_sqrt (by linarith)
  · rw [Real.sqrt_one, cap_at_equilibrium ha, one_pow]

/-- **The cap grows with the specificity.** For `1 ≤ s ≤ s'` and `b ≥ 1`,
`G*(s, b) ≤ G*(s', b)`. -/
theorem cap_sq_mono {s s' b : ℝ} (hs : 1 ≤ s) (hss : s ≤ s') (hb : 1 ≤ b) :
    ((1 + √s * √b) / (√s + √b)) ^ 2 ≤ ((1 + √s' * √b) / (√s' + √b)) ^ 2 := by
  have ha : 1 ≤ √s := one_le_sqrt_of hs
  have hc : 1 ≤ √b := one_le_sqrt_of hb
  have haa : √s ≤ √s' := Real.sqrt_le_sqrt hss
  have h0 : 0 ≤ (1 + √s * √b) / (√s + √b) := by positivity
  exact pow_le_pow_left₀ h0 (cap_mono ha haa hc) 2

/-- **The stage count diverges near equilibrium.** For `L > 0`, `L/log b → ∞` as `b ↓ 1`. -/
theorem stages_bound_tendsto {L : ℝ} (hL : 0 < L) :
    Tendsto (fun b : ℝ => L / Real.log b) (𝓝[>] 1) atTop := by
  have hcont : Tendsto Real.log (𝓝[>] 1) (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ b in 𝓝[>] (1 : ℝ), Real.log b ∈ Set.Ioi 0 := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact Real.log_pos hb
  have hlog : Tendsto Real.log (𝓝[>] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, hpos⟩
  have hinv : Tendsto (fun b : ℝ => (Real.log b)⁻¹) (𝓝[>] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hlog
  have h := hinv.const_mul_atTop hL
  refine h.congr' ?_
  filter_upwards with b
  rw [div_eq_mul_inv]

/-- For fixed interconversion rate `ℓ > 0` and bath ratio `b > 0`,
`ℓ(b − 1)/(ℓ + χ) → 0` as the pump rate `χ → ∞`. Thus the supplied concentration
ratio tends to `b`. The paper's argument about dissipation uses additional flux information. -/
theorem pump_gap_tendsto {ell b : ℝ} :
    Tendsto (fun chi : ℝ => ell * (b - 1) / (ell + chi)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop ell tendsto_id)

/-- **Part of the entropy production bounds the whole from below.** For positive forward and
reverse fluxes `a, b` on a finite set of edges `E`, the entropy production
`Σ (a − b) log(a/b)` of any subset `F ⊆ E` is at most that of `E`. -/
theorem partial_ep_le {ι : Type*} (E F : Finset ι) (hFE : F ⊆ E) (a b : ι → ℝ)
    (ha : ∀ i ∈ E, 0 < a i) (hb : ∀ i ∈ E, 0 < b i) :
    ∑ i ∈ F, (a i - b i) * Real.log (a i / b i) ≤
      ∑ i ∈ E, (a i - b i) * Real.log (a i / b i) :=
  Finset.sum_le_sum_of_subset_of_nonneg hFE fun i hi _ => edge_term_nonneg (ha i hi) (hb i hi)

/-- **The tax of a whole pipeline.** Take a finite pipeline with `s₀ > 1` in which stage `i`
discards correct monomers with probability `x_i ∈ [0, 1)` and wrong ones with probability
`y_i < 1`, with discard odds `y_i/(1 − y_i) ≤ s₀ x_i/(1 − x_i)`. If the pipeline raises the odds
from `s₀` to `X`, that is `X/s₀ = Π (1 − x_i)/(1 − y_i)`, then the kept fraction
`S = Π (1 − x_i)` satisfies `log(1/S) ≥ log(X/s₀)/(s₀ − 1)`. -/
theorem pipeline_cost_floor {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {s0 X : ℝ} (hs : 1 < s0)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i < 1) (hy1 : ∀ i ∈ s, y i < 1)
    (hodds : ∀ i ∈ s, y i / (1 - y i) ≤ s0 * x i / (1 - x i))
    (hX : X / s0 = ∏ i ∈ s, (1 - x i) / (1 - y i)) :
    Real.log (X / s0) / (s0 - 1) ≤ Real.log (1 / ∏ i ∈ s, (1 - x i)) := by
  apply proofreading_cost_floor hs
  have hG : ∀ i ∈ s, 0 < (1 - x i) / (1 - y i) := fun i hi =>
    div_pos (by linarith [hx1 i hi]) (by linarith [hy1 i hi])
  have hne : ∀ i ∈ s, (1 - x i) / (1 - y i) ≠ 0 := fun i hi => (hG i hi).ne'
  rw [hX, Real.log_prod hne]
  calc ∑ i ∈ s, Real.log ((1 - x i) / (1 - y i))
      ≤ ∑ i ∈ s, Real.log (1 - x i + s0 * x i) :=
        Finset.sum_le_sum fun i hi =>
          Real.log_le_log (hG i hi) (discard_gain_le (hx1 i hi) (hy1 i hi) (hodds i hi))
    _ ≤ (s0 - 1) * (-Real.log (∏ i ∈ s, (1 - x i))) := proofreading_tax s x hs.le hx0 hx1

/-- Away from equilibrium the cap exceeds one: for `s, b > 1`, `G*(s, b) > 1`. -/
theorem cap_sq_gt_one {s b : ℝ} (hs : 1 < s) (hb : 1 < b) :
    1 < ((1 + √s * √b) / (√s + √b)) ^ 2 := by
  have ha : 1 < √s := by
    have := Real.sqrt_lt_sqrt zero_le_one hs
    rwa [Real.sqrt_one] at this
  have hc : 1 < √b := by
    have := Real.sqrt_lt_sqrt zero_le_one hb
    rwa [Real.sqrt_one] at this
  have hpos : 0 < √s + √b := by positivity
  have h1 : 1 < (1 + √s * √b) / (√s + √b) := by
    rw [lt_div_iff₀ hpos]
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hc)]
  nlinarith

/-- **Stage count against the cap.** For `s₀, b > 1`, if `n` stages reach log-gain
`L ≤ n log G*(s₀, b)`, then `n ≥ L/log G*`, and, for `L ≥ 0`, `n ≥ L/log b`. -/
theorem stage_count_cap {s0 b n L : ℝ} (hs : 1 < s0) (hb : 1 < b)
    (h : L ≤ n * Real.log (((1 + √s0 * √b) / (√s0 + √b)) ^ 2)) :
    L / Real.log (((1 + √s0 * √b) / (√s0 + √b)) ^ 2) ≤ n ∧
      (0 ≤ L → L / Real.log b ≤ n) := by
  have hG := cap_sq_gt_one hs hb
  have hGb := (cap_sq_bounds hs.le hb.le).2.2.1
  exact ⟨stages_needed hG h, fun hL => stages_diverge hG hGb hL h⟩

/-- **Work floor against the cap.** For `s₀, b > 1` and `n ≥ 0`, if `n` stages reach log-gain
`L ≤ n log G*(s₀, b)`, then the work `n log b` of one fuel molecule per stage is at least `L/κ`,
with `κ = (√s₀ − 1)/(√s₀ + 1)`. The bound does not depend on `b`. -/
theorem work_floor_cap {s0 b n L : ℝ} (hs : 1 < s0) (hb : 1 < b) (hn : 0 ≤ n)
    (h : L ≤ n * Real.log (((1 + √s0 * √b) / (√s0 + √b)) ^ 2)) :
    L / ((√s0 - 1) / (√s0 + 1)) ≤ n * Real.log b := by
  have ha : 1 < √s0 := by
    have := Real.sqrt_lt_sqrt zero_le_one hs
    rwa [Real.sqrt_one] at this
  have hκ : 0 < (√s0 - 1) / (√s0 + 1) := div_pos (by linarith) (by linarith)
  have hb0 : 0 < b := by linarith
  have hGpos : 0 < ((1 + √s0 * √b) / (√s0 + √b)) ^ 2 := by
    have := cap_sq_gt_one hs hb
    linarith
  have hcap : Real.log (((1 + √s0 * √b) / (√s0 + √b)) ^ 2) ≤
      (√s0 - 1) / (√s0 + 1) * Real.log b := by
    rw [← Real.log_rpow hb0]
    exact Real.log_le_log hGpos (cap_le_rpow hs.le hb.le)
  exact proofreading_work_floor hκ hn h hcap

end HeredityCostProofs
