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
public import HeredityCostProofs.ProofreadingDuality

/-!
# Section 4 (continued). The balanced proofreading stage as a model

This module derives the stage cap from an explicit single-site stage, rather than from the
stage factor alone. Each monomer type `σ` has:

* fuel binding `0 → σ*` at rate `b k`, with release at rate `u`;
* discard `σ* → 0` to waste at rate `d`, with re-attachment of waste at rate `d⁻`;
* lock-in at rate `ω`.

The results are:

* the Wegscheider condition on the cycle "bind fuel, discard to waste" forces `d⁻ = K d`,
  with `K = k/u`;
* the stationary occupancy, relative to the empty site, is `(b k + K d)/(u + d + ω)`;
* in the quasistatic limit the occupancy is `K g(t)`, with `t = d/u` and `g(t) = (b+t)/(1+t)`;
* the quasistatic odds are at most `s₀ G*(s₀, b)`;
* at every lock-in rate the odds are at most `s₀ G*(s₀, b)`;
* `G*(s, b) ≤ b^κ` with `κ = (√s - 1)/(√s + 1)`, by integrating `kappa_slope`;
* `G*(s, b) → s` as `b → ∞`.
-/

@[expose] public section

namespace HeredityCostProofs

open Real Filter Topology

section Model

/-- `1 ≤ √x` whenever `1 ≤ x`. -/
theorem one_le_sqrt_of {x : ℝ} (h : 1 ≤ x) : 1 ≤ √x := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_one] at this

/-- **Reattachment under cycle balance.** Assume the binding/discard cycle and its
reattachment/release reverse obey `(b k)d = b(d⁻ u)`. With `b ≠ 0` and `u ≠ 0` this
forces the reattachment rate `d⁻ = (k/u)d`. -/
theorem reattach_forced {b k u d dm : ℝ} (hb : b ≠ 0) (hu : u ≠ 0)
    (h : (b * k) * d = b * (dm * u)) : dm = k / u * d := by
  have h1 : k * d = dm * u := by
    apply mul_left_cancel₀ hb
    linear_combination h
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hu]
  linear_combination h1

/-- Stationary occupancy of the bound state relative to the empty state. -/
theorem stage_occupancy {β ρ u d ω p0 p : ℝ} (hD : 0 < u + d + ω)
    (h : (β + ρ) * p0 = (u + d + ω) * p) : p = (β + ρ) * p0 / (u + d + ω) := by
  rw [eq_div_iff hD.ne']
  linear_combination -h

/-- Quasistatic occupancy: at zero lock-in rate the bound weight is `K g(t)`. -/
theorem occupancy_quasistatic {b k u d : ℝ} (hu : 0 < u) (hd : 0 ≤ d) :
    (b * k + k / u * d) / (u + d + 0) = k / u * ((b + d / u) / (1 + d / u)) := by
  have hud : 0 < u + d := by linarith
  have h1 : 0 < 1 + d / u := by positivity
  rw [add_zero]
  field_simp

/-- The stage factor `g(t) = (b+t)/(1+t)` is non-increasing for `b ≥ 1`. -/
theorem stage_factor_antitone {b t t' : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ t) (htt : t ≤ t') :
    (b + t') / (1 + t') ≤ (b + t) / (1 + t) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr htt)]

/-- Rearranging a ratio of ratios. -/
theorem ratio_of_ratios (A B C D : ℝ) : A / B / (C / D) = A / C * (D / B) := by
  rw [div_div_div_eq, div_mul_div_comm, mul_comm C B]

/-- The sharp cap with `s` and `b` in place of their square roots. -/
theorem sharp_stage_cap_sb {s b t : ℝ} (hs : 1 ≤ s) (hb : 1 ≤ b) (ht : 0 ≤ t) :
    ((b + t) / (1 + t)) / ((b + s * t) / (1 + s * t)) ≤
      ((1 + √s * √b) / (√s + √b)) ^ 2 := by
  have ha : 1 ≤ √s := one_le_sqrt_of (by linarith)
  have hc : 1 ≤ √b := one_le_sqrt_of (by linarith)
  have key := sharp_stage_cap ha hc ht
  rw [Real.sq_sqrt (show (0:ℝ) ≤ s by linarith), Real.sq_sqrt (show (0:ℝ) ≤ b by linarith)] at key
  exact key

/-- **Sharp stage cap for the model (quasistatic).** Suppose the energetic discrimination
satisfies `K_c ≤ s₀ K_w` and the discard channel discriminates by at most `s₀`, that is
`t_w ≤ s₀ t_c` with `t = d/u`. Then the quasistatic odds of correct over wrong are at most
`s₀ G*(s₀, b)`. -/
theorem stage_odds_quasistatic {s0 b kc kw uc uw dc dw : ℝ} (hs : 1 ≤ s0) (hb : 1 ≤ b)
    (hkc : 0 < kc) (hkw : 0 < kw) (huc : 0 < uc) (huw : 0 < uw) (hdc : 0 ≤ dc) (hdw : 0 ≤ dw)
    (hK : kc / uc ≤ s0 * (kw / uw)) (ht : dw / uw ≤ s0 * (dc / uc)) :
    ((b * kc + kc / uc * dc) / (uc + dc + 0)) / ((b * kw + kw / uw * dw) / (uw + dw + 0)) ≤
      s0 * ((1 + √s0 * √b) / (√s0 + √b)) ^ 2 := by
  rw [occupancy_quasistatic huc hdc, occupancy_quasistatic huw hdw]
  set tc := dc / uc with htc
  set tw := dw / uw with htw
  have htc0 : 0 ≤ tc := div_nonneg hdc huc.le
  have htw0 : 0 ≤ tw := div_nonneg hdw huw.le
  have hKc : 0 < kc / uc := div_pos hkc huc
  have hKw : 0 < kw / uw := div_pos hkw huw
  have hgc : 0 < (b + tc) / (1 + tc) := div_pos (by linarith) (by linarith)
  have hgw : 0 < (b + tw) / (1 + tw) := div_pos (by linarith) (by linarith)
  have hgs : 0 < (b + s0 * tc) / (1 + s0 * tc) := by
    have : 0 ≤ s0 * tc := mul_nonneg (by linarith) htc0
    exact div_pos (by linarith) (by linarith)
  rw [mul_div_mul_comm]
  have hmono : (b + s0 * tc) / (1 + s0 * tc) ≤ (b + tw) / (1 + tw) :=
    stage_factor_antitone hb htw0 ht
  have hratio : (b + tc) / (1 + tc) / ((b + tw) / (1 + tw)) ≤
      (b + tc) / (1 + tc) / ((b + s0 * tc) / (1 + s0 * tc)) :=
    div_le_div_of_nonneg_left hgc.le hgs hmono
  have hcap := sharp_stage_cap_sb hs hb htc0
  have hKr : kc / uc / (kw / uw) ≤ s0 := by rw [div_le_iff₀ hKw]; linarith
  have hr0 : 0 ≤ (b + tc) / (1 + tc) / ((b + tw) / (1 + tw)) := (div_pos hgc hgw).le
  calc kc / uc / (kw / uw) * ((b + tc) / (1 + tc) / ((b + tw) / (1 + tw)))
      ≤ s0 * ((1 + √s0 * √b) / (√s0 + √b)) ^ 2 :=
        mul_le_mul hKr (hratio.trans hcap) hr0 (by linarith)

/-- **Finite speed for the model.** Suppose also the kinetic discrimination satisfies
`k_c ≤ s₀ k_w` and wrong monomers are discarded at least as readily as correct ones,
`t_c ≤ t_w`. Then the odds at any lock-in rate `ω ≥ 0` are at most `s₀ G*(s₀, b)`. -/
theorem stage_odds_any_speed {s0 b kc kw uc uw dc dw ω : ℝ} (hs : 1 ≤ s0) (hb : 1 ≤ b)
    (hkc : 0 < kc) (hkw : 0 < kw) (huc : 0 < uc) (huw : 0 < uw) (hdc : 0 ≤ dc) (hdw : 0 ≤ dw)
    (hω : 0 ≤ ω) (hk : kc ≤ s0 * kw) (hK : kc / uc ≤ s0 * (kw / uw))
    (ht1 : dc / uc ≤ dw / uw) (ht : dw / uw ≤ s0 * (dc / uc)) :
    ((b * kc + kc / uc * dc) / (uc + dc + ω)) / ((b * kw + kw / uw * dw) / (uw + dw + ω)) ≤
      s0 * ((1 + √s0 * √b) / (√s0 + √b)) ^ 2 := by
  set Ac := b * kc + kc / uc * dc with hAc
  set Aw := b * kw + kw / uw * dw with hAw
  have hb0 : 0 < b := by linarith
  have hAc0 : 0 < Ac := by
    have : 0 ≤ kc / uc * dc := mul_nonneg (div_pos hkc huc).le hdc
    nlinarith
  have hAw0 : 0 < Aw := by
    have : 0 ≤ kw / uw * dw := mul_nonneg (div_pos hkw huw).le hdw
    nlinarith
  have hDc : 0 < uc + dc := by linarith
  have hform : Ac / (uc + dc + ω) / (Aw / (uw + dw + ω)) =
      (Ac / Aw) * ((uw + dw + ω) / (uc + dc + ω)) := ratio_of_ratios _ _ _ _
  have hspeed := finite_speed_odds (R := Ac / Aw) (Dc := uc + dc) (Dw := uw + dw)
    (div_pos hAc0 hAw0).le hDc hω
  rw [hform]
  refine hspeed.trans (max_le ?_ ?_)
  · -- the quasistatic endpoint
    have hq := stage_odds_quasistatic (b := b) hs hb hkc hkw huc huw hdc hdw hK ht
    have e : Ac / (uc + dc + 0) / (Aw / (uw + dw + 0)) = Ac / Aw * ((uw + dw) / (uc + dc)) := by
      rw [ratio_of_ratios]; simp
    rw [← e]
    exact hq
  · -- the fast endpoint: `Ac/Aw = (k_c/k_w) (b + t_c)/(b + t_w) ≤ s₀ ≤ s₀ G*`
    have hGs : 1 ≤ ((1 + √s0 * √b) / (√s0 + √b)) ^ 2 := by
      have ha : 1 ≤ √s0 := one_le_sqrt_of (by linarith)
      have hc : 1 ≤ √b := one_le_sqrt_of (by linarith)
      have h1 := cap_ge_one ha hc
      nlinarith
    have hAc' : Ac = kc * (b + dc / uc) := by rw [hAc]; ring
    have hAw' : Aw = kw * (b + dw / uw) := by rw [hAw]; ring
    have htc0 : 0 ≤ dc / uc := div_nonneg hdc huc.le
    have hle : Ac ≤ s0 * Aw := by
      rw [hAc', hAw']
      have h1 : kc * (b + dc / uc) ≤ kc * (b + dw / uw) :=
        mul_le_mul_of_nonneg_left (by linarith) hkc.le
      have h2 : kc * (b + dw / uw) ≤ s0 * kw * (b + dw / uw) :=
        mul_le_mul_of_nonneg_right hk (by linarith)
      nlinarith
    have hR : Ac / Aw ≤ s0 := by rw [div_le_iff₀ hAw0]; linarith
    nlinarith
end Model

section CapPower

/-- The derivative of `x ↦ κ log x - (log (1 + a x) - log (a + x))` is non-negative for `x > 0`
and `a ≥ 1`, where `κ = (a-1)/(a+1)`. -/
theorem cap_log_deriv_nonneg {a x : ℝ} (ha : 1 ≤ a) (hx : 0 < x) :
    0 ≤ (a - 1) / (a + 1) * x⁻¹ - (a / (1 + a * x) - 1 / (a + x)) := by
  have h1 : 0 < 1 + a * x := by nlinarith
  have h2 : 0 < a + x := by linarith
  have h3 : 0 < a + 1 := by linarith
  have e : a / (1 + a * x) - 1 / (a + x) = (a ^ 2 - 1) / ((1 + a * x) * (a + x)) := by
    field_simp
    ring
  have e2 : (a - 1) / (a + 1) * x⁻¹ = (a - 1) / ((a + 1) * x) := by
    rw [← div_eq_mul_inv, div_div]
  rw [e, e2, sub_nonneg, div_le_div_iff₀ (mul_pos h1 h2) (mul_pos h3 hx)]
  have hs := kappa_slope (c := x) (show 0 ≤ a by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hs)]

/-- `(1 + a c)/(a + c) ≤ c^κ` for `a, c ≥ 1`, with `κ = (a-1)/(a+1)`. -/
theorem cap_root_le_rpow {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    (1 + a * c) / (a + c) ≤ c ^ ((a - 1) / (a + 1)) := by
  set κ := (a - 1) / (a + 1) with hκ
  let φ : ℝ → ℝ := fun x => κ * Real.log x - (Real.log (1 + a * x) - Real.log (a + x))
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt φ
      (κ * x⁻¹ - (a / (1 + a * x) - 1 / (a + x))) x := by
    intro x hx
    have hp1 : 0 < 1 + a * x := by nlinarith
    have hp2 : 0 < a + x := by linarith
    have h1 : HasDerivAt (fun y => κ * Real.log y) (κ * x⁻¹) x :=
      (Real.hasDerivAt_log hx.ne').const_mul κ
    have hl1 : HasDerivAt (fun y : ℝ => 1 + a * y) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).const_add 1
    have hl2 : HasDerivAt (fun y : ℝ => a + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add a
    have h2 := hl1.log hp1.ne'
    have h3 := hl2.log hp2.ne'
    exact h1.sub (h2.sub h3)
  have hmono : MonotoneOn φ (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro x hx
      exact (hd x (by have := Set.mem_Ici.mp hx; linarith)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x (by have := Set.mem_Ioi.mp hx; linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := by have := Set.mem_Ioi.mp hx; linarith
      rw [(hd x hx0).deriv]
      exact cap_log_deriv_nonneg ha hx0
  have h1c := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hc) hc
  have hφ1 : φ 1 = 0 := by
    show κ * Real.log 1 - (Real.log (1 + a * 1) - Real.log (a + 1)) = 0
    rw [Real.log_one, mul_one, add_comm a 1]; ring
  rw [hφ1] at h1c
  have h1c' : 0 ≤ κ * Real.log c - (Real.log (1 + a * c) - Real.log (a + c)) := h1c
  have hc0 : 0 < c := by linarith
  have hp1 : 0 < 1 + a * c := by nlinarith
  have hp2 : 0 < a + c := by linarith
  have hlog : Real.log ((1 + a * c) / (a + c)) ≤ Real.log (c ^ κ) := by
    rw [Real.log_div hp1.ne' hp2.ne', Real.log_rpow hc0]
    linarith
  exact (Real.log_le_log_iff (div_pos hp1 hp2) (Real.rpow_pos_of_pos hc0 κ)).mp hlog

/-- **Power form of the cap.** For `s, b ≥ 1`, `G*(s, b) ≤ b^κ` with
`κ = (√s - 1)/(√s + 1)`. -/
theorem cap_le_rpow {s b : ℝ} (hs : 1 ≤ s) (hb : 1 ≤ b) :
    ((1 + √s * √b) / (√s + √b)) ^ 2 ≤ b ^ ((√s - 1) / (√s + 1)) := by
  have ha : 1 ≤ √s := one_le_sqrt_of (by linarith)
  have hc : 1 ≤ √b := one_le_sqrt_of (by linarith)
  have hroot := cap_root_le_rpow ha hc
  have h0 : 0 ≤ (1 + √s * √b) / (√s + √b) := by positivity
  have hc0 : 0 ≤ √b := Real.sqrt_nonneg b
  calc ((1 + √s * √b) / (√s + √b)) ^ 2
      ≤ (√b ^ ((√s - 1) / (√s + 1))) ^ 2 := pow_le_pow_left₀ h0 hroot 2
    _ = √b ^ ((√s - 1) / (√s + 1)) * √b ^ ((√s - 1) / (√s + 1)) := sq _
    _ = (√b * √b) ^ ((√s - 1) / (√s + 1)) := (Real.mul_rpow hc0 hc0).symm
    _ = b ^ ((√s - 1) / (√s + 1)) := by rw [Real.mul_self_sqrt (by linarith)]

/-- **Kinetic limit.** For fixed `s ≥ 1`, `G*(s, b) → s` as `b → ∞`. -/
theorem cap_tendsto_specificity {s : ℝ} (hs : 1 ≤ s) :
    Tendsto (fun b : ℝ => ((1 + √s * √b) / (√s + √b)) ^ 2) atTop (𝓝 s) := by
  set a := √s with ha_def
  have ha : 1 ≤ a := by rw [ha_def]; exact one_le_sqrt_of hs
  have hlin : Tendsto (fun c : ℝ => a + c) atTop atTop :=
    tendsto_atTop_add_const_left atTop a tendsto_id
  have hsub : Tendsto (fun c : ℝ => a - (a ^ 2 - 1) / (a + c)) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlin)
  rw [sub_zero] at hsub
  have hin : Tendsto (fun c : ℝ => (1 + a * c) / (a + c)) atTop (𝓝 a) := by
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    have hne : a + c ≠ 0 := by linarith
    rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    ring
  have hcomp := (hin.comp Real.tendsto_sqrt_atTop).pow 2
  have hsq : a ^ 2 = s := by rw [ha_def]; exact Real.sq_sqrt (by linarith)
  rw [hsq] at hcomp
  exact hcomp

end CapPower

end HeredityCostProofs
