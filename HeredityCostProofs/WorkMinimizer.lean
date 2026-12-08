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
public import HeredityCostProofs.CompositionalFloor

/-!
# Section 2 (continued). The unique optimal growth rate

On the polarized ray the work per inherited molecule at growth rate `u = λ` is
`w(u) = (1 + K/u) log(u + c)`, with `K = η > 0` and `c = 2ℓ + p`. On the polarized branch
`p > 2`, so `c > 1`, and `K < 2c`. This module proves that `w` has exactly one minimizer on
`u > 0`.

The proof uses the auxiliary function `q(u) = u(u + K)/(K(u + c)) − log(u + c)`.

* `w'(u) = K q(u)/u²`, so `w'` has the sign of `q`.
* `q'(u) = u(u + 2c − K)/(K(u + c)²) > 0`, so `q` is strictly increasing.
* `q` is negative near `0` and positive for large `u`, so it has exactly one zero `u*`.
* `w` strictly decreases on `(0, u*]` and strictly increases on `[u*, ∞)`.
-/

@[expose] public section

namespace HeredityCostProofs

open Real Set

section WorkMinimizer

variable {K c : ℝ}

/-- The work per inherited molecule as a function of the growth rate `u`. -/
noncomputable def workRay (K c u : ℝ) : ℝ := (1 + K / u) * Real.log (u + c)

/-- The auxiliary function whose sign is the sign of `w'`. -/
noncomputable def workAux (K c u : ℝ) : ℝ := u * (u + K) / (K * (u + c)) - Real.log (u + c)

theorem workAux_hasDerivAt (hK : 0 < K) (hc : 0 < c) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (workAux K c)
      (((1 * (u + K) + u * 1) * (K * (u + c)) - u * (u + K) * (K * 1)) / (K * (u + c)) ^ 2
        - 1 / (u + c)) u := by
  have huc : 0 < u + c := by linarith
  have hN : HasDerivAt (fun y : ℝ => y * (y + K)) (1 * (u + K) + u * 1) u :=
    (hasDerivAt_id' u).mul ((hasDerivAt_id' u).add_const K)
  have hD : HasDerivAt (fun y : ℝ => K * (y + c)) (K * 1) u :=
    ((hasDerivAt_id' u).add_const c).const_mul K
  have hq := hN.div hD (by positivity)
  have hL : HasDerivAt (fun y : ℝ => Real.log (y + c)) (1 / (u + c)) u :=
    ((hasDerivAt_id' u).add_const c).log huc.ne'
  exact hq.sub hL

theorem workAux_deriv_pos (hK : 0 < K) (hc : 0 < c) (hKc : K < 2 * c) {u : ℝ} (hu : 0 < u) :
    0 < ((1 * (u + K) + u * 1) * (K * (u + c)) - u * (u + K) * (K * 1)) / (K * (u + c)) ^ 2
        - 1 / (u + c) := by
  have huc : 0 < u + c := by linarith
  have hKne : K ≠ 0 := hK.ne'
  have hucne : u + c ≠ 0 := huc.ne'
  have e : ((1 * (u + K) + u * 1) * (K * (u + c)) - u * (u + K) * (K * 1)) / (K * (u + c)) ^ 2
        - 1 / (u + c) = u * (u + 2 * c - K) / (K * (u + c) ^ 2) := by
    field_simp
    ring
  rw [e]
  have : 0 < u + 2 * c - K := by linarith
  positivity

theorem workRay_hasDerivAt (hK : 0 < K) (hc : 0 < c) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (workRay K c) (K * workAux K c u / u ^ 2) u := by
  have huc : 0 < u + c := by linarith
  have hKne : K ≠ 0 := hK.ne'
  have hune : u ≠ 0 := hu.ne'
  have hucne : u + c ≠ 0 := huc.ne'
  have h1 : HasDerivAt (fun v : ℝ => 1 + K / v) (-(K / u ^ 2)) u := by
    have h := ((hasDerivAt_inv hune).const_mul K).const_add 1
    have e1 : (fun y : ℝ => 1 + K * y⁻¹) = fun v : ℝ => 1 + K / v := by
      funext v; rw [div_eq_mul_inv]
    have e2 : K * -(u ^ 2)⁻¹ = -(K / u ^ 2) := by ring
    rw [e1, e2] at h
    exact h
  have h2 : HasDerivAt (fun v : ℝ => Real.log (v + c)) (1 / (u + c)) u :=
    ((hasDerivAt_id' u).add_const c).log hucne
  have h := h1.mul h2
  have e : -(K / u ^ 2) * Real.log (u + c) + (1 + K / u) * (1 / (u + c)) =
      K * workAux K c u / u ^ 2 := by
    unfold workAux
    field_simp
    ring
  rw [e] at h
  exact h

/-- `q` is negative somewhere near `0` and positive somewhere far out, so it has a zero. -/
theorem workAux_has_zero (hK : 0 < K) (hc : 1 < c) :
    ∃ us : ℝ, 0 < us ∧ workAux K c us = 0 := by
  have hc0 : 0 < c := by linarith
  have hlc : 0 < Real.log c := Real.log_pos hc
  obtain ⟨a, ha0, ha1, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a * (1 + K) ≤ K * c * Real.log c / 2 := by
    refine ⟨min 1 (K * c * Real.log c / (2 * (1 + K))), lt_min one_pos (by positivity),
      min_le_left _ _, ?_⟩
    have hm : min 1 (K * c * Real.log c / (2 * (1 + K))) ≤ K * c * Real.log c / (2 * (1 + K)) :=
      min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hm
    linarith
  have hqa : workAux K c a < 0 := by
    unfold workAux
    have hac : 0 < a + c := by linarith
    rw [sub_neg, div_lt_iff₀ (by positivity)]
    have h2 : Real.log c ≤ Real.log (a + c) := Real.log_le_log hc0 (by linarith)
    have h3 : K * c * Real.log c ≤ Real.log (a + c) * (K * (a + c)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (mul_pos hK hac).le,
        mul_nonneg hlc.le (mul_pos hK ha0).le]
    nlinarith [mul_le_mul_of_nonneg_left ha1 ha0.le, mul_pos (mul_pos hK hc0) hlc]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 4 * K + c + 1 := ⟨_, rfl⟩
  have hs1 : 1 < s := by linarith
  have hs4 : 4 * K < s := by linarith
  have hB0 : 0 < 2 * s ^ 2 := by positivity
  have hcB : c ≤ 2 * s ^ 2 := by nlinarith
  have hqB : 0 < workAux K c (2 * s ^ 2) := by
    unfold workAux
    have hBc : 0 < 2 * s ^ 2 + c := by linarith
    rw [sub_pos, lt_div_iff₀ (by positivity)]
    have hlog1 : Real.log (2 * s ^ 2 + c) ≤ Real.log ((2 * s) ^ 2) :=
      Real.log_le_log hBc (by nlinarith)
    have hlog2 : Real.log ((2 * s) ^ 2) = 2 * Real.log (2 * s) := by
      rw [Real.log_pow]; norm_num
    have hlog3 : Real.log (2 * s) ≤ 2 * s - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hlog : Real.log (2 * s ^ 2 + c) < 4 * s := by linarith
    have hpos : 0 < K * (2 * s ^ 2 + c) := by positivity
    have hlt : Real.log (2 * s ^ 2 + c) * (K * (2 * s ^ 2 + c)) < 4 * s * (K * (2 * s ^ 2 + c)) :=
      mul_lt_mul_of_pos_right hlog hpos
    have hKc : 4 * s * K * c ≤ 4 * s * K * (2 * s ^ 2) :=
      mul_le_mul_of_nonneg_left hcB (by positivity)
    have hgap : 0 < (s - 4 * K) * s * (2 * s ^ 2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) hB0
    nlinarith [mul_pos hK hB0]
  have hab : a ≤ 2 * s ^ 2 := by nlinarith
  have hcont : ContinuousOn (workAux K c) (Icc a (2 * s ^ 2)) := fun x hx =>
    (workAux_hasDerivAt hK hc0 (lt_of_lt_of_le ha0 hx.1)).continuousAt.continuousWithinAt
  obtain ⟨us, hus, hq0⟩ := intermediate_value_Icc hab hcont ⟨hqa.le, hqB.le⟩
  exact ⟨us, lt_of_lt_of_le ha0 hus.1, hq0⟩

/-- **Unique optimal growth rate, reduced form.** For `K > 0`, `c > 1` and `K < 2c`, the function
`u ↦ (1 + K/u) log(u + c)` has exactly one minimizer on `u > 0`. -/
theorem work_unique_minimizer (hK : 0 < K) (hc : 1 < c) (hKc : K < 2 * c) :
    ∃! u : ℝ, 0 < u ∧ ∀ v : ℝ, 0 < v →
      (1 + K / u) * Real.log (u + c) ≤ (1 + K / v) * Real.log (v + c) := by
  show ∃! u : ℝ, 0 < u ∧ ∀ v : ℝ, 0 < v → workRay K c u ≤ workRay K c v
  have hc0 : 0 < c := by linarith
  have hqmono : StrictMonoOn (workAux K c) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro x hx
      exact (workAux_hasDerivAt hK hc0 hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(workAux_hasDerivAt hK hc0 hx).deriv]
      exact workAux_deriv_pos hK hc0 hKc hx
  obtain ⟨us, hus0, hqus⟩ := workAux_has_zero hK hc
  have hneg : ∀ x : ℝ, 0 < x → x < us → workAux K c x < 0 := fun x hx hxu => by
    rw [← hqus]; exact hqmono hx hus0 hxu
  have hposq : ∀ x : ℝ, us < x → 0 < workAux K c x := fun x hxu => by
    rw [← hqus]; exact hqmono hus0 (lt_trans hus0 hxu) hxu
  have hanti : StrictAntiOn (workRay K c) (Ioc 0 us) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 us)
    · intro x hx
      exact (workRay_hasDerivAt hK hc0 hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(workRay_hasDerivAt hK hc0 hx.1).deriv]
      have hx2 : 0 < x ^ 2 := by have := hx.1; positivity
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hK (hneg x hx.1 hx.2)) hx2
  have hmono : StrictMonoOn (workRay K c) (Ici us) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici us)
    · intro x hx
      exact (workRay_hasDerivAt hK hc0 (lt_of_lt_of_le hus0 hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := lt_trans hus0 hx
      rw [(workRay_hasDerivAt hK hc0 hx0).deriv]
      have hx2 : 0 < x ^ 2 := by positivity
      exact div_pos (mul_pos hK (hposq x hx)) hx2
  have hmin : ∀ v : ℝ, 0 < v → workRay K c us ≤ workRay K c v := by
    intro v hv
    rcases le_total v us with hvu | hvu
    · exact hanti.antitoneOn ⟨hv, hvu⟩ ⟨hus0, le_rfl⟩ hvu
    · exact hmono.monotoneOn self_mem_Ici hvu hvu
  refine ⟨us, ⟨hus0, hmin⟩, ?_⟩
  rintro u' ⟨hu'0, hu'min⟩
  have h1 := hu'min us hus0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h2 := hanti ⟨hu'0, hlt.le⟩ ⟨hus0, le_rfl⟩ hlt
    linarith
  · have h2 := hmono self_mem_Ici (le_of_lt hgt) hgt
    linarith

end WorkMinimizer

/-- **Unique optimal growth rate.** On a polarized ray (`h > 1`, `p > 0`, `ℓ ≥ 0` and positive
contrast `a > 0`), the work per inherited molecule `φ log b = (1 + η/λ) log(λ + 2ℓ + p)` has exactly
one minimizer `λ* > 0`. -/
theorem unique_optimal_growth {h ell p : ℝ} (hh : 1 < h) (hp : 0 < p) (hl : 0 ≤ ell)
    (ha : 0 < (h - 1) / 2 * p - 2 * ell - 2 * h / p) :
    ∃! lam : ℝ, 0 < lam ∧ ∀ mu : ℝ, 0 < mu →
      phi h ell p lam * Real.log (lam + 2 * ell + p) ≤
        phi h ell p mu * Real.log (mu + 2 * ell + p) := by
  have hK : 0 < eta h ell p := eta_pos hh hp hl
  have hKc : eta h ell p < 2 * (2 * ell + p) := K_lt_two_c hh hp hl ha
  have hp2 : 4 < p ^ 2 := lt_trans (four_lt_floor hh) (polarization_floor hh hp hl ha)
  have hp2' : 2 < p := by nlinarith
  have hc : 1 < 2 * ell + p := by linarith
  have e : ∀ x : ℝ, phi h ell p x * Real.log (x + 2 * ell + p) =
      (1 + eta h ell p / x) * Real.log (x + (2 * ell + p)) := fun x => by
    rw [phi, add_assoc]
  simp only [e]
  exact work_unique_minimizer hK hc hKc

end HeredityCostProofs
