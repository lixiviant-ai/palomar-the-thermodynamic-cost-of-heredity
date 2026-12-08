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
# Section 2. Composition: fuel per inherited molecule

These are identities on the growing polarized ray. The ray has total concentration `p`,
signed concentration `s`, `J = (h−1)/2`, `a = J p − 2ℓ − 2h/p > 0`, `s² = p a / J` and growth rate
`λ = b − 2ℓ − p > 0`.

* `XY = (h + ℓ p)/(h − 1)` and the annihilation current is `h(ℓ p + 1)/(h − 1)`.
* The fuel current is `p (λ + η)` with `η = 2h(ℓ + 1/p)/(h − 1)`. Growth balance holds.
* The fuel per inherited molecule is `φ = 1 + η/λ`, which diverges as `λ ↓ 0`.
* Drive floor: `p² > 4h/(h−1) > 4`, so `b > 2`.
* At every critical point of the work, the slope of the critical-point function is positive.
  So the minimizer in `λ` is unique.
* At `ℓ = 0` the work is symmetric in `(λ, p)`.
-/

@[expose] public section

namespace HeredityCostProofs

/-- Housekeeping fuel rate per resident molecule on the ray. -/
noncomputable def eta (h ell p : ℝ) : ℝ := 2 * h * (ell + 1 / p) / (h - 1)

/-- Fuel per added molecule. -/
noncomputable def phi (h ell p lam : ℝ) : ℝ := 1 + eta h ell p / lam

section Ray

variable {h ell p lam : ℝ}

/-- On the ray, `XY = (p² − s²)/4 = (h + ℓ p)/(h − 1)`. -/
theorem ray_XY (hh : 1 < h) (hp : 0 < p) (s : ℝ)
    (hs : s ^ 2 = p * ((h - 1) / 2 * p - 2 * ell - 2 * h / p) / ((h - 1) / 2)) :
    (p ^ 2 - s ^ 2) / 4 = (h + ell * p) / (h - 1) := by
  have h1 : h - 1 ≠ 0 := by linarith
  rw [hs]
  field_simp
  ring

/-- Net annihilation flux per volume on the ray: `h (XY − 1) = h (ℓ p + 1)/(h − 1)`. -/
theorem ray_jann (hh : 1 < h) (hp : 0 < p) (s : ℝ)
    (hs : s ^ 2 = p * ((h - 1) / 2 * p - 2 * ell - 2 * h / p) / ((h - 1) / 2)) :
    h * ((p ^ 2 - s ^ 2) / 4 - 1) = h * (ell * p + 1) / (h - 1) := by
  rw [ray_XY hh hp s hs]
  have h1 : h - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Net fuel per volume on the ray, `b p − (X² + Y²)`, equals `p (λ + η)`. -/
theorem ray_jF (hh : 1 < h) (hp : 0 < p) (s : ℝ)
    (hs : s ^ 2 = p * ((h - 1) / 2 * p - 2 * ell - 2 * h / p) / ((h - 1) / 2)) :
    (lam + 2 * ell + p) * p - (p ^ 2 + s ^ 2) / 2 = p * (lam + eta h ell p) := by
  have h1 : h - 1 ≠ 0 := by linarith
  have hp' : p ≠ 0 := hp.ne'
  unfold eta
  rw [hs]
  field_simp
  ring

/-- Growth balance: net fuel minus twice net annihilation is the biomass rate `λ p`. -/
theorem ray_growth (hh : 1 < h) (hp : 0 < p) :
    p * (lam + eta h ell p) - 2 * (h * (ell * p + 1) / (h - 1)) = lam * p := by
  have h1 : h - 1 ≠ 0 := by linarith
  have hp' : p ≠ 0 := hp.ne'
  unfold eta
  field_simp
  ring

/-- Fuel per inherited molecule: `j_F/(λ p) = 1 + η/λ`. -/
theorem fuel_per_molecule (hp : 0 < p) (hl : 0 < lam) :
    p * (lam + eta h ell p) / (lam * p) = phi h ell p lam := by
  unfold phi
  field_simp

/-- Explicit form `1 + 2h(ℓ + 1/p)/((h − 1) λ)`. -/
theorem phi_explicit (hl : 0 < lam) :
    phi h ell p lam = 1 + 2 * h / ((h - 1) * lam) * (ell + 1 / p) := by
  unfold phi eta
  field_simp

/-- The housekeeping rate is positive even with no mirror exchange (`ℓ = 0`): reversibility of
annihilation (`2W → X + Y`) alone forces a fuel furnace. -/
theorem eta_pos (hh : 1 < h) (hp : 0 < p) (hl : 0 ≤ ell) : 0 < eta h ell p := by
  unfold eta
  have : 0 < h - 1 := by linarith
  have : 0 < 1 / p := by positivity
  have : 0 < h := by linarith
  positivity

/-- At `ℓ = 0` the rate is exactly `2h/((h−1)p)`. -/
theorem eta_ell_zero (hh : 1 < h) (hp : 0 < p) : eta h 0 p = 2 * h / ((h - 1) * p) := by
  have h1 : h - 1 ≠ 0 := by linarith
  have hp' : p ≠ 0 := hp.ne'
  unfold eta
  field_simp
  ring

end Ray

/-! ## Drive floor -/

/-- Polarization forces `p² > 4h/(h−1)`. -/
theorem polarization_floor {h ell p : ℝ} (hh : 1 < h) (hp : 0 < p) (hl : 0 ≤ ell)
    (ha : 0 < (h - 1) / 2 * p - 2 * ell - 2 * h / p) : 4 * h / (h - 1) < p ^ 2 := by
  have h1 : 0 < h - 1 := by linarith
  have key : 2 * h / p < (h - 1) / 2 * p := by
    have : 0 ≤ 2 * ell := by linarith
    linarith
  rw [div_lt_iff₀ hp] at key
  rw [div_lt_iff₀ h1]
  nlinarith

/-- `4h/(h−1) > 4`, so the floor exceeds 2. -/
theorem four_lt_floor {h : ℝ} (hh : 1 < h) : 4 < 4 * h / (h - 1) := by
  have h1 : 0 < h - 1 := by linarith
  rw [lt_div_iff₀ h1]
  linarith

/-- **Drive floor.** On a growing polarized ray `b = λ + 2ℓ + p > 2`, hence the chemical
potential per fuel molecule exceeds `k_B T ln 2`. -/
theorem drive_floor {h ell p lam : ℝ} (hh : 1 < h) (hp : 0 < p) (hl : 0 ≤ ell)
    (hlam : 0 < lam) (ha : 0 < (h - 1) / 2 * p - 2 * ell - 2 * h / p) :
    2 < lam + 2 * ell + p ∧ Real.log 2 < Real.log (lam + 2 * ell + p) := by
  have hf := polarization_floor hh hp hl ha
  have h4 := four_lt_floor hh
  have hp2 : 2 < p := by nlinarith
  have hb : 2 < lam + 2 * ell + p := by linarith
  exact ⟨hb, Real.log_lt_log (by norm_num) hb⟩

/-- Contrast requirement: the ray contrast `r*² = a/(Jp)` is at least `ρ²` iff
`G(p, ρ) = −2ℓ − 2h/p + J p (1 − ρ²) ≥ 0` (the capacity threshold `p ≥ p_ρ`). -/
theorem contrast_iff_G {h ell p ρ : ℝ} (hh : 1 < h) (hp : 0 < p) :
    ρ ^ 2 ≤ ((h - 1) / 2 * p - 2 * ell - 2 * h / p) / ((h - 1) / 2 * p) ↔
      0 ≤ -2 * ell - 2 * h / p + (h - 1) / 2 * p * (1 - ρ ^ 2) := by
  have hJp : 0 < (h - 1) / 2 * p := by
    have : 0 < h - 1 := by linarith
    positivity
  rw [le_div_iff₀ hJp]
  constructor <;> intro H <;> nlinarith

/-! ## Quasistatic divergence and the unique optimal speed -/

/-- `φ ≥ η/λ`: fuel per added molecule diverges like `1/λ` as growth slows. -/
theorem phi_ge_eta_div {h ell p lam : ℝ} : eta h ell p / lam ≤ phi h ell p lam := by
  unfold phi
  linarith

/-- For any budget `B`, sufficiently slow growth exceeds it: if `0 < λ < η/B` then `φ > B`. -/
theorem phi_diverges {h ell p lam B : ℝ} (hB : 0 < B) (hlam : 0 < lam)
    (hsmall : lam < eta h ell p / B) : B < phi h ell p lam := by
  have : B * lam < eta h ell p := by
    rw [lt_div_iff₀ hB] at hsmall
    linarith
  have h2 : B < eta h ell p / lam := by
    rw [lt_div_iff₀ hlam]
    linarith
  exact lt_of_lt_of_le h2 phi_ge_eta_div

/-- Work per added molecule `w = φ ln b` also diverges: `w ≥ (η/λ) ln 2`. -/
theorem work_ge {h ell p lam : ℝ} (hh : 1 < h) (hp : 0 < p) (hl : 0 ≤ ell) (hlam : 0 < lam)
    (ha : 0 < (h - 1) / 2 * p - 2 * ell - 2 * h / p) :
    eta h ell p / lam * Real.log 2 ≤ phi h ell p lam * Real.log (lam + 2 * ell + p) := by
  have hd := (drive_floor hh hp hl hlam ha).2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : 0 < eta h ell p / lam := div_pos (eta_pos hh hp hl) hlam
  have hphi : eta h ell p / lam ≤ phi h ell p lam := phi_ge_eta_div
  calc eta h ell p / lam * Real.log 2 ≤ phi h ell p lam * Real.log 2 :=
        mul_le_mul_of_nonneg_right hphi hl2.le
    _ ≤ phi h ell p lam * Real.log (lam + 2 * ell + p) :=
        mul_le_mul_of_nonneg_left hd.le (by linarith)

/-- On the polarized branch `K := η < 2c` with `c := 2ℓ + p` (the constant term of `b`). -/
theorem K_lt_two_c {h ell p : ℝ} (hh : 1 < h) (hp : 0 < p) (hl : 0 ≤ ell)
    (ha : 0 < (h - 1) / 2 * p - 2 * ell - 2 * h / p) :
    eta h ell p < 2 * (2 * ell + p) := by
  unfold eta
  have h1 : 0 < h - 1 := by linarith
  rw [div_lt_iff₀ h1]
  have key : 2 * h / p < (h - 1) / 2 * p - 2 * ell := by linarith
  have e : 2 * h * (ell + 1 / p) = 2 * h * ell + 2 * h / p := by ring
  rw [e]
  nlinarith

/-- **Unique optimum, algebraic core.** Write `w(u) = ln(u + c)(1 + K/u)`; `w'(u) = 0` iff
`g(u) := u(u+K) − K(u+c) ln(u+c) = 0`, and `g'(u) = 2u − K ln(u+c)`. At any zero,
`g'(u) = u(u + 2c − K)/(u + c) > 0` because `K < 2c`. A continuous function whose slope is
positive at every zero has at most one zero (Appendix B), so `λ*` is unique. -/
theorem slope_pos_at_critical {u K c L : ℝ} (hu : 0 < u) (hc : 0 < c) (hK : K < 2 * c)
    (hzero : u * (u + K) = K * (u + c) * L) : 0 < 2 * u - K * L := by
  have huc : 0 < u + c := by linarith
  have hL : K * L = u * (u + K) / (u + c) := by
    field_simp
    linarith
  rw [hL]
  have : 2 * u - u * (u + K) / (u + c) = u * (u + 2 * c - K) / (u + c) := by
    field_simp
    ring
  rw [this]
  apply div_pos _ huc
  apply mul_pos hu
  linarith

/-- `ℓ = 0` symmetry: `w(λ, p) = (1 + C/(λ p)) ln(λ + p)` is symmetric, so the joint minimiser
lies on the diagonal `λ = p` when it is interior. -/
theorem ell_zero_symmetry (C lam p : ℝ) :
    (1 + C / (lam * p)) * Real.log (lam + p) = (1 + C / (p * lam)) * Real.log (p + lam) := by
  rw [mul_comm lam p, add_comm lam p]

/-! ## Benchmark -/

/-- Benchmark `h=3, ℓ=1/8, p=4, b=5`: `η = 9/8`, `φ = 5/2` on the ray. -/
theorem benchmark_eta_phi : eta 3 (1 / 8) 4 = 9 / 8 ∧ phi 3 (1 / 8) 4 (3 / 4) = 5 / 2 := by
  unfold phi eta
  norm_num

end HeredityCostProofs
