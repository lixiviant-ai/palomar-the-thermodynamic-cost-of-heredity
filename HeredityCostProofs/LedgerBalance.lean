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
# Section 1. The unified reversible ledger

* The edge ratios of the compositional count process, for any number of slots. The factors of
  untouched slots form a positive constant `R`. The ratios cover birth against unit loss, pair
  input against pair loss, and interconversion.
* The template edges: incorporation and hydrolysis. The template cycle "fuel → strand unit
  → waste" has rate-ratio product exactly `b`.
* Wegscheider–Schnakenberg. Under the stepwise weight-ratio premise, around every closed cycle the product of forward/reverse ratios
  is `b ^ (net fuel)`. At `b = 1` every cycle is balanced.
* Pathwise medium entropy: `Σ_med = (log b) J_F + log Π(z_end) − log Π(z_start)`.
* The unit-mass ledger `J_F = ΔB + J_W` on every list of encoded events. For composition, waste is made in pairs.
-/

@[expose] public section

namespace HeredityCostProofs

open Finset

/-! ## Compositional edges -/

/-- Driven-ledger reference weight `Π = n! / (D^n · x! · y! · R)` of a compartment state, written for the
slot `(x, y)` that an event touches; `R > 0` is the product of `x_j! y_j!` over all other
slots (any number `k` of slots). At `b = 1`, detailed balance for all edges and a finite
normalizer give an equilibrium probability law. -/
noncomputable def piC (D : ℝ) (n x y : ℕ) (R : ℝ) : ℝ :=
  (n.factorial : ℝ) / (D ^ n * ((x.factorial : ℝ) * (y.factorial : ℝ) * R))

lemma piC_pos {D R : ℝ} (hD : 0 < D) (hR : 0 < R) (n x y : ℕ) : 0 < piC D n x y R := by
  unfold piC
  have := Nat.factorial_pos n
  have := Nat.factorial_pos x
  have := Nat.factorial_pos y
  positivity

/-- Birth `F + X → 2X` (intensity `b x`) against unit loss `2X → F + X` from the target
state (intensity `D (x+1) x / (n+1)`): the ratio is `b · Π(z')/Π(z)`. -/
theorem birth_balance (b D R : ℝ) (n x y : ℕ) (hD : 0 < D) (hR : 0 < R) (hx : 0 < x) :
    (b * x) / (D * ((x : ℝ) + 1) * x / ((n : ℝ) + 1)) =
      b * (piC D (n + 1) (x + 1) y R / piC D n x y R) := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hfx := Nat.factorial_pos x
  have hfy := Nat.factorial_pos y
  have hfn := Nat.factorial_pos n
  unfold piC
  rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- Pair input `2W → X + Y` (intensity `h (n+1)/D`) against pair loss from the target state
(intensity `h D (x+1)(y+1)/(n+2)`): no fuel, ratio `Π(z')/Π(z)`. -/
theorem pairIn_balance (h D R : ℝ) (n x y : ℕ) (hh : 0 < h) (hD : 0 < D) (hR : 0 < R) :
    (h * ((n : ℝ) + 1) / D) / (h * D * ((x : ℝ) + 1) * ((y : ℝ) + 1) / ((n : ℝ) + 2)) =
      piC D (n + 2) (x + 1) (y + 1) R / piC D n x y R := by
  have hfx := Nat.factorial_pos x
  have hfy := Nat.factorial_pos y
  have hfn := Nat.factorial_pos n
  unfold piC
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
    pow_succ, pow_succ]
  push_cast
  field_simp
  ring

/-- Mirror exchange `X → Y` (intensity `ℓ (x+1)`) against `Y → X` from the target state
(intensity `ℓ (y+1)`): no fuel, ratio `Π(z')/Π(z)`. -/
theorem mirror_balance (ell D R : ℝ) (n x y : ℕ) (hl : 0 < ell) (hD : 0 < D) (hR : 0 < R) :
    (ell * ((x : ℝ) + 1)) / (ell * ((y : ℝ) + 1)) =
      piC D n x (y + 1) R / piC D n (x + 1) y R := by
  have hfx := Nat.factorial_pos x
  have hfy := Nat.factorial_pos y
  have hfn := Nat.factorial_pos n
  unfold piC
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- A common mobility or kinetic factor `μ > 0` on both directions leaves every ratio
unchanged (interfacial exponent `θ`, kinetic perturbation `1 + e_i`). -/
theorem mobility_cancel (μ f r : ℝ) (hμ : μ ≠ 0) : (μ * f) / (μ * r) = f / r := by
  rw [mul_div_mul_left _ _ hμ]

/-- Detailed balance at `b = 1` for births: `Π(z) w(z→z') = Π(z') w(z'→z)`. -/
theorem birth_detailed_balance_b1 (D R : ℝ) (n x y : ℕ) (hD : 0 < D) (hR : 0 < R)
    (hx : 0 < x) :
    piC D n x y R * (1 * x) =
      piC D (n + 1) (x + 1) y R * (D * ((x : ℝ) + 1) * x / ((n : ℝ) + 1)) := by
  have hfx := Nat.factorial_pos x
  have hfy := Nat.factorial_pos y
  have hfn := Nat.factorial_pos n
  unfold piC
  rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-! ## Reversible template edges -/

/-- Incorporation of a letter with equilibrium constant `K` (forward `ν b K`, reverse
depolymerisation `ν`) multiplies the template weight by `K` and consumes one fuel unit. -/
theorem incorporation_balance (ν b K P : ℝ) (hν : ν ≠ 0) (hP : P ≠ 0) :
    (ν * b * K) / ν = b * ((P * K) / P) := by
  field_simp

/-- Hydrolysis of a unit to waste (forward `ℓ`, reverse ligation `ℓ K`): no fuel. -/
theorem hydrolysis_balance (l K P : ℝ) (hl : l ≠ 0) (hK : K ≠ 0) (hP : P ≠ 0) :
    l / (l * K) = P / (P * K) := by
  field_simp

/-- The template futile cycle `F → (incorporate) → (hydrolyse) → W` has affinity `ln b`:
its rate-ratio product is exactly `b`, the same as every compositional `F → W` turn. -/
theorem template_cycle_ratio (ν b K l : ℝ) (hν : ν ≠ 0) (hK : K ≠ 0) (hl : l ≠ 0) :
    ((ν * b * K) / ν) * (l / (l * K)) = b := by
  field_simp

/-! ## Wegscheider–Schnakenberg cycles and pathwise telescoping -/

/-- If each step's forward/reverse ratio is `b ^ dF_j · Π(z_{j+1})/Π(z_j)`, the product over
a path is `b ^ (Σ dF) · Π(z_m)/Π(z_0)`. -/
theorem path_ratio_product (b : ℝ) (hb : b ≠ 0) (P : ℕ → ℝ) (hP : ∀ j, P j ≠ 0)
    (dF : ℕ → ℤ) (ratio : ℕ → ℝ)
    (h : ∀ j, ratio j = b ^ (dF j) * (P (j + 1) / P j)) (m : ℕ) :
    ∏ j ∈ range m, ratio j = b ^ (∑ j ∈ range m, dF j) * (P m / P 0) := by
  induction m with
  | zero => simp [hP 0]
  | succ m ih =>
    rw [prod_range_succ, sum_range_succ, ih, h m, zpow_add₀ hb]
    have h0 := hP 0
    have hm := hP m
    field_simp

/-- **Cycle condition.** For `b ≠ 0` and nonzero reference weights, suppose each step has
forward/reverse rate ratio `b^(dF_j) Π(z_{j+1})/Π(z_j)`. If the endpoint weights agree,
the product of the ratios is `b^(Σ dF_j)`. At `b = 1` that product is one. -/
theorem cycle_ratio_product (b : ℝ) (hb : b ≠ 0) (P : ℕ → ℝ) (hP : ∀ j, P j ≠ 0)
    (dF : ℕ → ℤ) (ratio : ℕ → ℝ)
    (h : ∀ j, ratio j = b ^ (dF j) * (P (j + 1) / P j)) (m : ℕ) (hcl : P m = P 0) :
    ∏ j ∈ range m, ratio j = b ^ (∑ j ∈ range m, dF j) := by
  rw [path_ratio_product b hb P hP dF ratio h m, hcl, div_self (hP 0), mul_one]

/-- At `b = 1`, assuming the stepwise law and equal endpoint weights, the cycle product is one. -/
theorem cycle_balanced_at_one (P : ℕ → ℝ) (hP : ∀ j, P j ≠ 0) (dF : ℕ → ℤ)
    (ratio : ℕ → ℝ) (h : ∀ j, ratio j = (1 : ℝ) ^ (dF j) * (P (j + 1) / P j)) (m : ℕ)
    (hcl : P m = P 0) : ∏ j ∈ range m, ratio j = 1 := by
  rw [cycle_ratio_product 1 one_ne_zero P hP dF ratio h m hcl, one_zpow]

/-- Log form of one edge: `ln(w+/w−) = dF · ln b + ln Π' − ln Π`. -/
theorem edge_log_split (b P P' : ℝ) (hb : 0 < b) (hP : 0 < P) (hP' : 0 < P') (dF : ℤ) :
    Real.log (b ^ dF * (P' / P)) = dF * Real.log b + (Real.log P' - Real.log P) := by
  rw [Real.log_mul (zpow_pos hb dF).ne' (div_pos hP' hP).ne', Real.log_zpow,
    Real.log_div hP'.ne' hP.ne']

/-- **Medium entropy on a path.** Suppose each jump's log forward/reverse rate ratio is
`c dF_j + V(z_{j+1}) − V(z_j)`. Their sum over `m` jumps is `c J_F + V(z_m) − V(z_0)`.
For `c = log b` and `V = log Π` this is medium entropy production. Total entropy adds the
endpoint marginal term `log P₀(z₀) − log P_τ(z_τ)`. -/
theorem path_telescope (c : ℝ) (V : ℕ → ℝ) (dF : ℕ → ℝ) (L : ℕ → ℝ)
    (h : ∀ j, L j = c * dF j + (V (j + 1) - V j)) (m : ℕ) :
    ∑ j ∈ range m, L j = c * ∑ j ∈ range m, dF j + (V m - V 0) := by
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, sum_range_sub]

/-! ## Unit mass ledger -/

/-- Mass-ledger events. The proofreading label is one net conversion of fuel to waste. -/
inductive Edge
  | birth | unitLoss | pairLoss | pairIn | mirrorXY | mirrorYX
  | incorporate | depolymerize | hydrolyze | ligate | proofreadPass
  deriving DecidableEq

/-- Net fuel units consumed by an edge. -/
def Edge.dF : Edge → ℤ
  | .birth => 1 | .unitLoss => -1 | .pairLoss => 0 | .pairIn => 0
  | .mirrorXY => 0 | .mirrorYX => 0 | .incorporate => 1 | .depolymerize => -1
  | .hydrolyze => 0 | .ligate => 0 | .proofreadPass => 1

/-- Change in biomass units (residents plus strand units). -/
def Edge.dB : Edge → ℤ
  | .birth => 1 | .unitLoss => -1 | .pairLoss => -2 | .pairIn => 2
  | .mirrorXY => 0 | .mirrorYX => 0 | .incorporate => 1 | .depolymerize => -1
  | .hydrolyze => -1 | .ligate => 1 | .proofreadPass => 0

/-- Net waste units produced. -/
def Edge.dW : Edge → ℤ
  | .birth => 0 | .unitLoss => 0 | .pairLoss => 2 | .pairIn => -2
  | .mirrorXY => 0 | .mirrorYX => 0 | .incorporate => 0 | .depolymerize => 0
  | .hydrolyze => 1 | .ligate => -1 | .proofreadPass => 1

/-- Every edge conserves units: fuel consumed = biomass gained + waste produced. -/
theorem edge_mass (e : Edge) : e.dF = e.dB + e.dW := by
  cases e <;> rfl

/-- **Unit-mass ledger.** On every finite list of encoded `Edge` events the increments sum to
`J_F = ΔB + J_W`, where `ΔB` counts resident molecules and strand units. The single net
proofreading event has `(dF,dB,dW) = (1,0,1)`. -/
theorem path_mass (L : List Edge) :
    (L.map Edge.dF).sum = (L.map Edge.dB).sum + (L.map Edge.dW).sum := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, ih, edge_mass e]
    ring

/-- Compositional specialisation: waste is produced only in pairs, so
`J_F = Δn + 2 J_ann` with `J_ann = #pairLoss − #pairIn`. -/
theorem comp_waste_is_pairs (e : Edge) (he : e.dB + e.dW = e.dF)
    (hc : e ∈ [Edge.birth, .unitLoss, .pairLoss, .pairIn, .mirrorXY, .mirrorYX]) :
    e.dW = 2 * ((if e = .pairLoss then 1 else 0) - (if e = .pairIn then 1 else 0)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h <;> subst h <;> decide

end HeredityCostProofs
