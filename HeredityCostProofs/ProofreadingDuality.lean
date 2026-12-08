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
# Section 4. Proofreading at finite fuel affinity, and the horizon

The setting is a proofreading site balanced by a single fuel, with `a = √s` and `c = √b`.

* The quasistatic stage factor `g(t) = (b + t)/(1 + t)` lies in `[1, b]`.
* The sharp cap `g(t)/g(s t) ≤ G* = ((1 + a c)/(a + c))²` holds because the gap factors as
  `(a² − 1)(c² − 1)(a t − c)² ≥ 0`.
* `1 ≤ G* ≤ min(s, b)`, `G*` is monotone in `s`, and `G* = 1` at `b = 1`.
* Finite speed: the odds are a Möbius function of the lock-in rate, bounded by their endpoints.
* The stage-count and work floors near equilibrium.
* The horizon:
  - neutral transmission forces `k T ε ≤ −log(1−δ)`;
  - under selection, `k ε ≤ 1 − q*` suffices;
  - every power `T^γ` eventually exceeds `C log T`.
-/

@[expose] public section

namespace HeredityCostProofs

open Real Filter

section StageCap

/-- Quasistatic stage factor lies in `[1, b]`. -/
theorem stage_factor_bounds {b t : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ t) :
    1 ≤ (b + t) / (1 + t) ∧ (b + t) / (1 + t) ≤ b := by
  have h1 : 0 < 1 + t := by linarith
  constructor
  · rw [le_div_iff₀ h1]; linarith
  · rw [div_le_iff₀ h1]; nlinarith

/-- Key polynomial identity behind the sharp cap. -/
theorem sharp_cap_gap (a c t : ℝ) :
    (1 + a * c) ^ 2 * ((1 + t) * (c ^ 2 + a ^ 2 * t)) -
        (a + c) ^ 2 * ((c ^ 2 + t) * (1 + a ^ 2 * t)) =
      (a ^ 2 - 1) * (c ^ 2 - 1) * (a * t - c) ^ 2 := by
  ring

/-- Sharp quasistatic cap: `g(t)/g(a² t) ≤ ((1+ac)/(a+c))²` for `a, c ≥ 1`, `t ≥ 0`. -/
theorem sharp_stage_cap {a c t : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) (ht : 0 ≤ t) :
    ((c ^ 2 + t) / (1 + t)) / ((c ^ 2 + a ^ 2 * t) / (1 + a ^ 2 * t)) ≤
      ((1 + a * c) / (a + c)) ^ 2 := by
  have h1 : 0 < 1 + t := by linarith
  have h3 : 0 < c ^ 2 + a ^ 2 * t := by
    have : 0 ≤ a ^ 2 * t := mul_nonneg (sq_nonneg a) ht
    nlinarith
  have h4 : 0 < a + c := by linarith
  have hgap : 0 ≤ (a ^ 2 - 1) * (c ^ 2 - 1) * (a * t - c) ^ 2 := by
    apply mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _) <;> nlinarith
  have hfin : 0 ≤ (1 + a * c) ^ 2 * ((1 + t) * (c ^ 2 + a ^ 2 * t)) -
      (c ^ 2 + t) * (1 + a ^ 2 * t) * (a + c) ^ 2 := by
    rw [show (1 + a * c) ^ 2 * ((1 + t) * (c ^ 2 + a ^ 2 * t)) -
        (c ^ 2 + t) * (1 + a ^ 2 * t) * (a + c) ^ 2 =
        (a ^ 2 - 1) * (c ^ 2 - 1) * (a * t - c) ^ 2 by ring]
    exact hgap
  rw [div_div_div_eq, div_pow, div_le_div_iff₀ (mul_pos h1 h3) (pow_pos h4 2)]
  linarith

/-- The cap never exceeds the fuel affinity: `(1+ac)/(a+c) ≤ c`, i.e. `G* ≤ b`. -/
theorem cap_le_affinity {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) : (1 + a * c) / (a + c) ≤ c := by
  rw [div_le_iff₀ (show (0:ℝ) < a + c by linarith)]; nlinarith

/-- The cap never exceeds the elementary specificity: `(1+ac)/(a+c) ≤ a`, i.e. `G* ≤ s`. -/
theorem cap_le_specificity {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) : (1 + a * c) / (a + c) ≤ a := by
  rw [div_le_iff₀ (show (0:ℝ) < a + c by linarith)]; nlinarith

/-- At equilibrium (`b = 1`, `c = 1`) proofreading has no gain. -/
theorem cap_at_equilibrium {a : ℝ} (ha : 1 ≤ a) : (1 + a * 1) / (a + 1) = 1 := by
  rw [div_eq_one_iff_eq (ne_of_gt (by linarith : a + 1 > 0))]; ring

/-- The cap is at least one, and monotone in the discrimination `a`. -/
theorem cap_ge_one {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) : 1 ≤ (1 + a * c) / (a + c) := by
  rw [le_div_iff₀ (show (0:ℝ) < a + c by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)]

theorem cap_mono {a a' c : ℝ} (ha : 1 ≤ a) (haa : a ≤ a') (hc : 1 ≤ c) :
    (1 + a * c) / (a + c) ≤ (1 + a' * c) / (a' + c) := by
  rw [div_le_div_iff₀ (show (0:ℝ) < a + c by linarith) (show (0:ℝ) < a' + c by linarith)]
  have hc2 : (0:ℝ) ≤ c ^ 2 - 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr haa) hc2]

/-- Derivative inequality behind `G* ≤ b^κ`, `κ = (a-1)/(a+1)`: `(a+1)² c ≤ (1+ac)(a+c)`. -/
theorem kappa_slope {a c : ℝ} (ha : 0 ≤ a) : (a + 1) ^ 2 * c ≤ (1 + a * c) * (a + c) := by
  nlinarith [mul_nonneg ha (sq_nonneg (c - 1))]

/-- Finite speed: with lock-in rate `κ ≥ 0` the odds `R (Dw + κ)/(Dc + κ)` stay below
`max (R Dw/Dc) R`. -/
theorem finite_speed_odds {R Dc Dw κ : ℝ} (hR : 0 ≤ R) (hc : 0 < Dc) (hk : 0 ≤ κ) :
    R * ((Dw + κ) / (Dc + κ)) ≤ max (R * (Dw / Dc)) R := by
  have hck : 0 < Dc + κ := by linarith
  rcases le_total Dw Dc with h | h
  · apply le_max_of_le_right
    have : (Dw + κ) / (Dc + κ) ≤ 1 := by rw [div_le_one hck]; linarith
    nlinarith
  · apply le_max_of_le_left
    apply mul_le_mul_of_nonneg_left _ hR
    rw [div_le_div_iff₀ hck hc]; nlinarith

end StageCap

section Floors

/-- Stage count: reaching odds `X` from the single-step ceiling `s0` with per-stage gain at most
`G` (`G > 1`) needs `n ≥ log (X/s0) / log G` stages. -/
theorem stages_needed {n G L : ℝ} (hG : 1 < G) (h : L ≤ n * Real.log G) :
    L / Real.log G ≤ n := by
  rw [div_le_iff₀ (Real.log_pos hG)]; linarith

/-- Work floor: if `log G ≤ κ log b` with `κ > 0`, the fuel work `n log b` of `n` stages that reach
log-gain `L` is at least `L/κ`, independently of `b`. -/
theorem proofreading_work_floor {n G b L κ : ℝ} (hκ : 0 < κ) (hn : 0 ≤ n)
    (hreach : L ≤ n * Real.log G) (hcap : Real.log G ≤ κ * Real.log b) :
    L / κ ≤ n * Real.log b := by
  rw [div_le_iff₀ hκ]
  have : n * Real.log G ≤ n * (κ * Real.log b) := mul_le_mul_of_nonneg_left hcap hn
  nlinarith

/-- If `1 < G ≤ b`, `L ≥ 0` and `L ≤ n log G`, then `n ≥ L/log b`. For a fixed positive
target log gain `L > 0`, this lower bound tends to infinity as `b ↓ 1` (`stages_bound_tendsto`). -/
theorem stages_diverge {n G b L : ℝ} (hG : 1 < G) (hGb : G ≤ b) (hL : 0 ≤ L)
    (h : L ≤ n * Real.log G) : L / Real.log b ≤ n := by
  have hb : 1 < b := lt_of_lt_of_le hG hGb
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hlg : Real.log G ≤ Real.log b := Real.log_le_log (by linarith) hGb
  have hn : 0 ≤ n := by
    by_contra hneg
    have hneg' : n < 0 := lt_of_not_ge hneg
    have : n * Real.log G < 0 := mul_neg_of_neg_of_pos hneg' (Real.log_pos hG)
    linarith
  rw [div_le_iff₀ hlb]
  nlinarith

/-- Unproofread copying is quasistatically free: its work per unit `log b → 0` as `b → 1`. -/
theorem unproofread_free : Tendsto (fun b : ℝ => Real.log b) (nhds 1) (nhds 0) := by
  have := (Real.continuousAt_log one_ne_zero).tendsto
  simpa using this

end Floors

section Horizon

/-- Neutral transmission: no mutation in `k T` copied sites with probability `≥ 1 - δ` forces
`k T ε ≤ -log (1-δ)`. -/
theorem neutral_odds_required {ε δ : ℝ} (N : ℕ) (hε1 : ε < 1) (hδ1 : δ < 1)
    (h : 1 - δ ≤ (1 - ε) ^ N) : N * ε ≤ -Real.log (1 - δ) := by
  have hpos : 0 < 1 - δ := by linarith
  have hlog := Real.log_le_log hpos h
  rw [Real.log_pow] at hlog
  have hl : Real.log (1 - ε) ≤ -ε := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - ε by linarith); linarith
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- Selection-maintained transmission: whole-word fidelity `(1-ε)^k ≥ q*` holds as soon as
`k ε ≤ 1 - q*` — a requirement independent of the horizon `T`. -/
theorem selected_fidelity_suffices {ε q : ℝ} (k : ℕ) (hε1 : ε ≤ 1)
    (h : k * ε ≤ 1 - q) : q ≤ (1 - ε) ^ k := by
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -ε by linarith) k
  have e1 : (1:ℝ) + k * -ε = 1 - k * ε := by ring
  rw [e1, show (1:ℝ) + -ε = 1 - ε by ring] at hb
  linarith

/-- Asymptotic dichotomy: every power beats every multiple of the logarithm. -/
theorem eventually_log_lt_rpow {γ C : ℝ} (hγ : 0 < γ) :
    ∀ᶠ T in atTop, C * Real.log T < T ^ γ := by
  have hε : (0:ℝ) < 1 / (|C| + 1) := by positivity
  have h := (isLittleO_log_rpow_atTop hγ).def hε
  filter_upwards [h, eventually_gt_atTop (1:ℝ)] with T hT hT1
  have hlog : 0 < Real.log T := Real.log_pos hT1
  have hp : 0 < T ^ γ := Real.rpow_pos_of_pos (by linarith) γ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog, abs_of_pos hp] at hT
  have h1 : C * Real.log T ≤ |C| * Real.log T :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hlog.le
  have h2 : |C| * Real.log T ≤ |C| * (1 / (|C| + 1) * T ^ γ) :=
    mul_le_mul_of_nonneg_left hT (abs_nonneg C)
  have h3 : |C| * (1 / (|C| + 1) * T ^ γ) < T ^ γ := by
    have hq : |C| / (|C| + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have e : |C| * (1 / (|C| + 1) * T ^ γ) = |C| / (|C| + 1) * T ^ γ := by ring
    rw [e]
    nlinarith
  linarith

end Horizon

end HeredityCostProofs
