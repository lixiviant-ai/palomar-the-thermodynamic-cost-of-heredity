module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Fintype.Powerset

public import HeredityCostProofs.LedgerBalance
public import HeredityCostProofs.CompositionalFloor
public import HeredityCostProofs.ReversibleCopolymer
public import HeredityCostProofs.AssortmentEntropy
public import HeredityCostProofs.CrossoverPhase
public import HeredityCostProofs.Counterexamples
public import HeredityCostProofs.ProofreadingDuality
public import HeredityCostProofs.BalancedStage
public import HeredityCostProofs.LedgerExtensions
public import HeredityCostProofs.WorkMinimizer
public import HeredityCostProofs.ModelSteps
public import HeredityCostProofs.ClockedMission

/-!
# The thermodynamic cost of heredity

This file is the statement-only specification that accompanies the paper
*The Thermodynamic Cost of Heredity*.
This is the solution file: the definitions and statements are those of
`Challenge.lean`, character for character, and every theorem is proved.
The proofs live in the library `HeredityCostProofs`.

The models. Both memories are driven by one bath. Fuel `F` and waste `W` are held at
activity ratio `b`, so every reaction that turns one `F` into one `W` carries free energy
`log b` (units of `k_B T`).

* A *compositional* memory keeps a bit as an excess of `X` over `Y` in each of `k` slots,
  with the reversible reactions `F + X ⇌ 2X`, `F + Y ⇌ 2Y`, `X + Y ⇌ 2W` and `X ⇌ Y`.
* A *sequence* memory is a strand copied at its tip from a template. Proofreading stages
  discard bound monomers to waste, and waste can re-attach.

The seven sections follow the paper.

* Section 1, *the unified ledger*: five forward/reverse weight-ratio identities, the cycle product
  under stepwise balance, the pathwise medium entropy and mass accounting for the encoded
  events. Total entropy includes the change in stochastic system entropy on a finite path law.
* Section 2, *composition*: fuel per inherited molecule on the growing polarized ray, its
  divergence in slow growth, the drive floor, the uniqueness of the optimal growth rate and
  the copy budget of a mission.
* Section 3, *templates*: the specificity ceiling of the tail law, the zero-order growth
  criterion, non-negative entropy production, the abortion cost, the kinetic proofreading
  tax and fair-coin assortment.
* Section 4, *proofreading at finite fuel affinity*: the balanced proofreading stage, its
  sharp cap `G*(s, b) = ((1 + √s √b)/(√s + √b))²`, the properties of the cap, finite speed,
  and the stage-count and work floors.
* Section 5, *the horizon*: a fuel-budgeted compositional mission and a neutral
  discard-template lower bound at the same risk. Selection has a separate one-copy criterion.
* Section 6, *holding a bit*: the interconversion floor under the finite-network hypotheses, the
  pump concentration-ratio limit, the crossover algebra and exact witnesses.
* Section 7, *laboratory formulas*: Eigen's length, the odds that selection requires and
  the per-competitor odds of a four-letter alphabet, and the stoichiometric floor.

What is *not* stated here. The paper's processes are continuous-time Markov chains. This
file does not define them. It states the exact algebraic, combinatorial and analytic facts
that the paper's arguments use, each for the explicit quantities written in the statement.
The following parts of the paper are not formalized:

* the fluid (large-copy-number) limit that turns the ray identities into the fuel per
  inherited molecule of the stochastic process;
* the tail law of the copolymer: the copied sequence is independent and identically
  distributed when removal depends only on the terminal monomer;
* the ensemble ledger for unbounded stopping times;
* the companion's fixed-time, one-division return estimate for prepared newborns.
  Section 5 takes this as input and constructs the finite-budget mission;
  the finer fluid work coefficient remains outside Lean;
* the separate dissipation argument for sharpness of the holding floor in the pump model;
* the least work at a required contrast, which is a numerical optimum;
* the composition of proofreading stages. The stage-count and work floors take as a
  hypothesis that `n` stages reach odds at most `s₀ G*^n`.

Simulations, figures and literature values are not formalized either.
-/

@[expose] public section

namespace HeredityCost

open Real Finset Filter Topology

/-! ## Section 1. The unified ledger (Theorem 1, Proposition 2) -/

/-- Reference weight `Π = n!/(D^n x! y! R)` of a compartment state with `n` resident
molecules, written for the slot `(x, y)` that an event changes. The constant `R > 0` collects
the factorials of all other slots, so the statements hold for any number of slots. The
dilution `D > 0` is the paper's `p`. At unit bath ratio, if all allowed reversible edges obey
the balance law, these weights satisfy detailed balance. A finite normalizer is needed for an
equilibrium probability law. -/
noncomputable def piC (D : ℝ) (n x y : ℕ) (R : ℝ) : ℝ :=
  (n.factorial : ℝ) / (D ^ n * ((x.factorial : ℝ) * (y.factorial : ℝ) * R))

/-- Birth `F + X → 2X`, at intensity `b x` from a state with `x ≥ 1`, against
unit loss from the target state, at intensity `D (x+1) x/(n+1)`. The ratio of the intensities
is `b · Π(z')/Π(z)`: one fuel molecule and the weight ratio. -/
theorem birth_balance (b D R : ℝ) (n x y : ℕ) (hD : 0 < D) (hR : 0 < R) (hx : 0 < x) :
    (b * x) / (D * ((x : ℝ) + 1) * x / ((n : ℝ) + 1)) =
      b * (piC D (n + 1) (x + 1) y R / piC D n x y R) := by
  exact HeredityCostProofs.birth_balance (b := b) (D := D) (R := R) (n := n) (x := x) (y := y) (hD := hD) (hR := hR) (hx := hx)

/-- Pair input `2W → X + Y`, at intensity `h (n+1)/D`, against pair loss from the
target state, at intensity `h D (x+1)(y+1)/(n+2)`. The ratio is `Π(z')/Π(z)`, with no fuel. -/
theorem pairIn_balance (h D R : ℝ) (n x y : ℕ) (hh : 0 < h) (hD : 0 < D) (hR : 0 < R) :
    (h * ((n : ℝ) + 1) / D) / (h * D * ((x : ℝ) + 1) * ((y : ℝ) + 1) / ((n : ℝ) + 2)) =
      piC D (n + 2) (x + 1) (y + 1) R / piC D n x y R := by
  exact HeredityCostProofs.pairIn_balance (h := h) (D := D) (R := R) (n := n) (x := x) (y := y) (hh := hh) (hD := hD) (hR := hR)

/-- Interconversion `X → Y` from `(x+1, y)`, at intensity `ℓ (x+1)`, against `Y → X`
from `(x, y+1)`, at intensity `ℓ (y+1)`. The ratio is `Π(x, y+1)/Π(x+1, y)`, with no fuel. -/
theorem mirror_balance (ell D R : ℝ) (n x y : ℕ) (hl : 0 < ell) (hD : 0 < D) (hR : 0 < R) :
    (ell * ((x : ℝ) + 1)) / (ell * ((y : ℝ) + 1)) =
      piC D n x (y + 1) R / piC D n (x + 1) y R := by
  exact HeredityCostProofs.mirror_balance (ell := ell) (D := D) (R := R) (n := n) (x := x) (y := y) (hl := hl) (hD := hD) (hR := hR)

/-- Template incorporation, forward intensity `ν b K` and reverse
intensity `ν`, multiplies the template weight `P` by `K` and uses one fuel molecule. The ratio
of the intensities is `b` times the weight ratio. -/
theorem incorporation_balance (ν b K P : ℝ) (hν : ν ≠ 0) (hP : P ≠ 0) :
    (ν * b * K) / ν = b * ((P * K) / P) := by
  exact HeredityCostProofs.incorporation_balance (ν := ν) (b := b) (K := K) (P := P) (hν := hν) (hP := hP)

/-- Hydrolysis of a strand unit, forward intensity `l` and reverse
(ligation) intensity `l K`, uses no fuel. The ratio equals the weight ratio `P/(P K)`. -/
theorem hydrolysis_balance (l K P : ℝ) (hl : l ≠ 0) (hK : K ≠ 0) (hP : P ≠ 0) :
    l / (l * K) = P / (P * K) := by
  exact HeredityCostProofs.hydrolysis_balance (l := l) (K := K) (P := P) (hl := hl) (hK := hK) (hP := hP)

/-- **Cycle condition.** For `b ≠ 0` and nonzero reference weights, suppose each step has
forward/reverse rate ratio `b^(dF_j) Π(z_{j+1})/Π(z_j)`. If the endpoint weights agree,
the product of the ratios is `b^(Σ dF_j)`. At `b = 1` that product is one. -/
theorem cycle_ratio_product (b : ℝ) (hb : b ≠ 0) (P : ℕ → ℝ) (hP : ∀ j, P j ≠ 0)
    (dF : ℕ → ℤ) (ratio : ℕ → ℝ)
    (h : ∀ j, ratio j = b ^ (dF j) * (P (j + 1) / P j)) (m : ℕ) (hcl : P m = P 0) :
    ∏ j ∈ range m, ratio j = b ^ (∑ j ∈ range m, dF j) := by
  exact HeredityCostProofs.cycle_ratio_product (b := b) (hb := hb) (P := P) (hP := hP) (dF := dF) (ratio := ratio) (h := h) (m := m) (hcl := hcl)

/-- **Medium entropy on a path.** Suppose each jump's log forward/reverse rate ratio is
`c dF_j + V(z_{j+1}) − V(z_j)`. Their sum over `m` jumps is `c J_F + V(z_m) − V(z_0)`.
For `c = log b` and `V = log Π` this is medium entropy production. Total entropy adds the
endpoint marginal term `log P₀(z₀) − log P_τ(z_τ)`. -/
theorem path_telescope (c : ℝ) (V : ℕ → ℝ) (dF : ℕ → ℝ) (L : ℕ → ℝ)
    (h : ∀ j, L j = c * dF j + (V (j + 1) - V j)) (m : ℕ) :
    ∑ j ∈ range m, L j = c * ∑ j ∈ range m, dF j + (V m - V 0) := by
  exact HeredityCostProofs.path_telescope (c := c) (V := V) (dF := dF) (L := L) (h := h) (m := m)

/-- Events in the mass ledger. The label `proofreadPass` records one net conversion of fuel
to waste with zero change in built material. Binding, release and reattachment within that
cycle have no separate labels. -/
inductive Edge
  | birth | unitLoss | pairLoss | pairIn | mirrorXY | mirrorYX
  | incorporate | depolymerize | hydrolyze | ligate | proofreadPass
  deriving DecidableEq

/-- Net fuel molecules consumed by a reaction. -/
def Edge.dF : Edge → ℤ
  | .birth => 1 | .unitLoss => -1 | .pairLoss => 0 | .pairIn => 0
  | .mirrorXY => 0 | .mirrorYX => 0 | .incorporate => 1 | .depolymerize => -1
  | .hydrolyze => 0 | .ligate => 0 | .proofreadPass => 1

/-- Net change of built material: resident molecules plus strand units. -/
def Edge.dB : Edge → ℤ
  | .birth => 1 | .unitLoss => -1 | .pairLoss => -2 | .pairIn => 2
  | .mirrorXY => 0 | .mirrorYX => 0 | .incorporate => 1 | .depolymerize => -1
  | .hydrolyze => -1 | .ligate => 1 | .proofreadPass => 0

/-- Net waste molecules released. -/
def Edge.dW : Edge → ℤ
  | .birth => 0 | .unitLoss => 0 | .pairLoss => 2 | .pairIn => -2
  | .mirrorXY => 0 | .mirrorYX => 0 | .incorporate => 0 | .depolymerize => 0
  | .hydrolyze => 1 | .ligate => -1 | .proofreadPass => 1

/-- **Unit-mass ledger.** On every finite list of encoded `Edge` events the increments sum to
`J_F = ΔB + J_W`, where `ΔB` counts resident molecules and strand units. The single net
proofreading event has `(dF,dB,dW) = (1,0,1)`. -/
theorem path_mass (L : List Edge) :
    (L.map Edge.dF).sum = (L.map Edge.dB).sum + (L.map Edge.dW).sum := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    have he : e.dF = e.dB + e.dW := by cases e <;> rfl
    simp only [List.map_cons, List.sum_cons, ih, he]
    ring

/-- For the six compositional reactions, waste changes only by annihilation
(`+2`) and pair input (`−2`). So the compositional waste current is twice the net number of
annihilations. -/
theorem comp_waste_is_pairs (e : Edge) (he : e.dB + e.dW = e.dF)
    (hc : e ∈ [Edge.birth, .unitLoss, .pairLoss, .pairIn, .mirrorXY, .mirrorYX]) :
    e.dW = 2 * ((if e = .pairLoss then 1 else 0) - (if e = .pairIn then 1 else 0)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h <;> subst h <;> decide

/-- Marginal law of the endpoint `e` under positive path weights `Q` on a finite path set `G`. -/
noncomputable def marginal {Γ S : Type*} [DecidableEq S] (G : Finset Γ) (Q : Γ → ℝ)
    (e : Γ → S) (x : S) : ℝ :=
  ∑ γ ∈ G.filter (fun γ => e γ = x), Q γ

/-- Relative entropy `D(P‖Π) = Σ P log (P/Π)` on a finite support `A`. -/
noncomputable def relEnt {S : Type*} (A : Finset S) (P Pi : S → ℝ) : ℝ :=
  ∑ x ∈ A, P x * Real.log (P x / Pi x)

/-- **Ensemble ledger on a finite path law.** Paths `γ ∈ G` have positive weights
`Q γ`, start `x₀ γ`, end `x_τ γ`, fuel work `W γ` and medium entropy production `med γ`. Suppose
every path satisfies the pathwise ledger `med = W + log Π(x_τ) − log Π(x₀)` with positive
weights `Π`. Then the expected fuel work equals the expected total entropy production (the
medium part plus `log P₀(x₀) − log P_τ(x_τ)`, where `P₀` and `P_τ` are the endpoint marginals)
plus `D(P_τ‖Π) − D(P₀‖Π)`. -/
theorem ensemble_ledger {Γ S : Type*} [DecidableEq S] (G : Finset Γ) (Q : Γ → ℝ) (hQ : ∀ γ ∈ G, 0 < Q γ) (x0 xt : Γ → S)
    (Pi : S → ℝ) (hPi : ∀ x, 0 < Pi x) (W med : Γ → ℝ)
    (hpath : ∀ γ ∈ G, med γ = W γ + Real.log (Pi (xt γ)) - Real.log (Pi (x0 γ))) :
    ∑ γ ∈ G, Q γ * W γ =
      ∑ γ ∈ G, Q γ * (med γ + Real.log (marginal G Q x0 (x0 γ)) -
          Real.log (marginal G Q xt (xt γ))) +
        relEnt (G.image xt) (marginal G Q xt) Pi - relEnt (G.image x0) (marginal G Q x0) Pi := by
  exact HeredityCostProofs.ensemble_ledger (Γ := Γ) (S := S) (G := G) (Q := Q) (hQ := hQ) (x0 := x0) (xt := xt) (Pi := Pi) (hPi := hPi) (W := W) (med := med) (hpath := hpath)

/-- **Boundary term.** If `P` is a probability law with positive mass on a
finite non-empty support `A`, the weights `Π` are positive on `A`, and `Σ_A Π ≤ Z`, then
`D(P‖Π) ≥ −log Z`. -/
theorem relEnt_ge_neg_log {S : Type*} (A : Finset S) (P Pi : S → ℝ) (hP : ∀ x ∈ A, 0 < P x)
    (hPi : ∀ x ∈ A, 0 < Pi x) (hA : A.Nonempty) (hsum : ∑ x ∈ A, P x = 1) {Z : ℝ}
    (hZ : ∑ x ∈ A, Pi x ≤ Z) : -Real.log Z ≤ relEnt A P Pi := by
  exact HeredityCostProofs.relEnt_ge_neg_log (S := S) (A := A) (P := P) (Pi := Pi) (hP := hP) (hPi := hPi) (hA := hA) (hsum := hsum) (Z := Z) (hZ := hZ)

/-- For dilution `p > 0` and count `n ≥ 0`, the one-slot reference weights
`n! p^(−n)/(x! (n−x)!)` sum to `(2/p)^n` over `x + y = n`. The geometric normalizer
`Σ_n (2/p)^n` converges for `p > 2`. -/
theorem level_weight_sum (p : ℝ) (n : ℕ) :
    ∑ x ∈ Finset.range (n + 1),
        (n.factorial : ℝ) / ((x.factorial : ℝ) * ((n - x).factorial : ℝ)) * (p ^ n)⁻¹ =
      (2 / p) ^ n := by
  exact HeredityCostProofs.level_weight_sum (p := p) (n := n)

/-! ## Section 2. Composition (Theorems 3 and 4) -/

/-- Housekeeping fuel rate per resident molecule on the polarized ray:
`η = 2h(ℓ + 1/p)/(h − 1)`. -/
noncomputable def eta (h ell p : ℝ) : ℝ := 2 * h * (ell + 1 / p) / (h - 1)

/-- Fuel per inherited molecule at growth rate `λ`: `φ = 1 + η/λ`. -/
noncomputable def phi (h ell p lam : ℝ) : ℝ := 1 + eta h ell p / lam

/-- Fuel current on the polarized ray. The ray has total concentration `p > 0`,
cooperativity `h > 1` and signed concentration `s` with `s² = p a/J`, where `J = (h−1)/2` and
`a = J p − 2ℓ − 2h/p`. At fuel activity `b = λ + 2ℓ + p`, the fuel current `b p − (p² + s²)/2`
equals `p (λ + η)`. -/
theorem ray_jF {h ell p lam : ℝ} (hh : 1 < h) (hp : 0 < p) (s : ℝ)
    (hs : s ^ 2 = p * ((h - 1) / 2 * p - 2 * ell - 2 * h / p) / ((h - 1) / 2)) :
    (lam + 2 * ell + p) * p - (p ^ 2 + s ^ 2) / 2 = p * (lam + eta h ell p) := by
  exact HeredityCostProofs.ray_jF (h := h) (ell := ell) (p := p) (lam := lam) (hh := hh) (hp := hp) (s := s) (hs := hs)

/-- Growth balance on the ray: the fuel current minus twice the annihilation
current `h(ℓ p + 1)/(h − 1)` is the growth current `λ p`. -/
theorem ray_growth {h ell p lam : ℝ} (hh : 1 < h) (hp : 0 < p) :
    p * (lam + eta h ell p) - 2 * (h * (ell * p + 1) / (h - 1)) = lam * p := by
  exact HeredityCostProofs.ray_growth (h := h) (ell := ell) (p := p) (lam := lam) (hh := hh) (hp := hp)

/-- Fuel per inherited molecule: for `p, λ > 0`, the fuel current divided by
the growth current is `φ = 1 + η/λ`. -/
theorem fuel_per_molecule {h ell p lam : ℝ} (hp : 0 < p) (hl : 0 < lam) :
    p * (lam + eta h ell p) / (lam * p) = phi h ell p lam := by
  exact HeredityCostProofs.fuel_per_molecule (h := h) (ell := ell) (p := p) (lam := lam) (hp := hp) (hl := hl)

/-- Explicit form: `φ = 1 + 2h(ℓ + 1/p)/((h − 1) λ)` for `λ > 0`. -/
theorem phi_explicit {h ell p lam : ℝ} (hl : 0 < lam) :
    phi h ell p lam = 1 + 2 * h / ((h - 1) * lam) * (ell + 1 / p) := by
  exact HeredityCostProofs.phi_explicit (h := h) (ell := ell) (p := p) (lam := lam) (hl := hl)

/-- The housekeeping rate is positive for `h > 1`, `p > 0` and `ℓ ≥ 0`, including
`ℓ = 0`. -/
theorem eta_pos {h ell p : ℝ} (hh : 1 < h) (hp : 0 < p) (hl : 0 ≤ ell) : 0 < eta h ell p := by
  exact HeredityCostProofs.eta_pos (h := h) (ell := ell) (p := p) (hh := hh) (hp := hp) (hl := hl)

/-- **Slow growth is expensive.** For every bound `B > 0`, `φ > B` whenever
`0 < λ < η/B`. -/
theorem phi_diverges {h ell p lam B : ℝ} (hB : 0 < B) (hlam : 0 < lam)
    (hsmall : lam < eta h ell p / B) : B < phi h ell p lam := by
  exact HeredityCostProofs.phi_diverges (h := h) (ell := ell) (p := p) (lam := lam) (B := B) (hB := hB) (hlam := hlam) (hsmall := hsmall)

/-- A positive contrast (`a > 0`) with `h > 1`, `p > 0` and `ℓ ≥ 0` forces
`p² > 4h/(h − 1)`. -/
theorem polarization_floor {h ell p : ℝ} (hh : 1 < h) (hp : 0 < p) (hl : 0 ≤ ell)
    (ha : 0 < (h - 1) / 2 * p - 2 * ell - 2 * h / p) : 4 * h / (h - 1) < p ^ 2 := by
  exact HeredityCostProofs.polarization_floor (h := h) (ell := ell) (p := p) (hh := hh) (hp := hp) (hl := hl) (ha := ha)

/-- `4h/(h − 1) > 4` for `h > 1`, so the critical concentration exceeds two. -/
theorem four_lt_floor {h : ℝ} (hh : 1 < h) : 4 < 4 * h / (h - 1) := by
  exact HeredityCostProofs.four_lt_floor (h := h) (hh := hh)

/-- **Drive floor.** On a growing polarized ray (`λ > 0`, `a > 0`, `h > 1`, `p > 0`,
`ℓ ≥ 0`), the fuel activity `b = λ + 2ℓ + p` exceeds two, so `log b > log 2`. -/
theorem drive_floor {h ell p lam : ℝ} (hh : 1 < h) (hp : 0 < p) (hl : 0 ≤ ell)
    (hlam : 0 < lam) (ha : 0 < (h - 1) / 2 * p - 2 * ell - 2 * h / p) :
    2 < lam + 2 * ell + p ∧ Real.log 2 < Real.log (lam + 2 * ell + p) := by
  exact HeredityCostProofs.drive_floor (h := h) (ell := ell) (p := p) (lam := lam) (hh := hh) (hp := hp) (hl := hl) (hlam := hlam) (ha := ha)

/-- On the polarized branch, `η < 2(2ℓ + p)`. -/
theorem K_lt_two_c {h ell p : ℝ} (hh : 1 < h) (hp : 0 < p) (hl : 0 ≤ ell)
    (ha : 0 < (h - 1) / 2 * p - 2 * ell - 2 * h / p) :
    eta h ell p < 2 * (2 * ell + p) := by
  exact HeredityCostProofs.K_lt_two_c (h := h) (ell := ell) (p := p) (hh := hh) (hp := hp) (hl := hl) (ha := ha)

/-- Write `u = λ`, `K = η`, `c = 2ℓ + p`. For `u, c > 0`, the work
`w(u) = (1 + K/u) log(u + c)` has derivative `w′(u) = F(u)/(u²(u + c))`, where
`F(u) = u(u + K) − K(u + c) log(u + c)`. Critical points satisfy `F(u) = 0`. At each
such point with `K < 2c` the checked inequality gives `F′(u) = 2u − K log(u + c) > 0`. -/
theorem slope_pos_at_critical {u K c L : ℝ} (hu : 0 < u) (hc : 0 < c) (hK : K < 2 * c)
    (hzero : u * (u + K) = K * (u + c) * L) : 0 < 2 * u - K * L := by
  exact HeredityCostProofs.slope_pos_at_critical (u := u) (K := K) (c := c) (L := L) (hu := hu) (hc := hc) (hK := hK) (hzero := hzero)

/-- **Unique optimal growth rate.** On a polarized ray (`h > 1`, `p > 0`, `ℓ ≥ 0`
and positive contrast `a > 0`), the work per inherited molecule
`φ log b = (1 + η/λ) log(λ + 2ℓ + p)` has exactly one minimizer `λ* > 0`. -/
theorem unique_optimal_growth {h ell p : ℝ} (hh : 1 < h) (hp : 0 < p) (hl : 0 ≤ ell)
    (ha : 0 < (h - 1) / 2 * p - 2 * ell - 2 * h / p) :
    ∃! lam : ℝ, 0 < lam ∧ ∀ mu : ℝ, 0 < mu →
      phi h ell p lam * Real.log (lam + 2 * ell + p) ≤
        phi h ell p mu * Real.log (mu + 2 * ell + p) := by
  exact HeredityCostProofs.unique_optimal_growth (h := h) (ell := ell) (p := p) (hh := hh) (hp := hp) (hl := hl) (ha := ha)

/-- At `ℓ = 0` the work per inherited molecule
`(1 + C/(λ p)) log(λ + p)`, with `C = 2h/(h − 1)`, is symmetric in `(λ, p)`. -/
theorem ell_zero_symmetry (C lam p : ℝ) :
    (1 + C / (lam * p)) * Real.log (lam + p) = (1 + C / (p * lam)) * Real.log (p + lam) := by
  exact HeredityCostProofs.ell_zero_symmetry (C := C) (lam := lam) (p := p)

/-- The benchmark `h = 3`, `ℓ = 1/8`, `p = 4`, `λ = 3/4` (so `b = 5`) has
`η = 9/8` and `φ = 5/2`. -/
theorem benchmark_eta_phi : eta 3 (1 / 8) 4 = 9 / 8 ∧ phi 3 (1 / 8) 4 (3 / 4) = 5 / 2 := by
  exact HeredityCostProofs.benchmark_eta_phi

/-- **Necessary copy number.** For `k, T, L > 0`, assume the companion inequality
`k T 2^(−(2M + 1/k)) ≤ L`. Then `M ≥ (log₂(k T/L) − 1/k)/2`. With `L = −log(1 − δ)`
and the companion's risk range `0 < δ ≤ 1/2`, this is a necessary lower bound on
molecules per bit. Attainment at that copy number is a separate question. -/
theorem mission_copy_necessity {k T M L : ℝ} (hk : 0 < k) (hT : 0 < T) (hL : 0 < L)
    (h : k * T * (2 : ℝ) ^ (-(2 * M + 1 / k)) ≤ L) :
    (Real.logb 2 (k * T / L) - 1 / k) / 2 ≤ M := by
  exact HeredityCostProofs.mission_copy_necessity (k := k) (T := T) (M := M) (L := L) (hk := hk) (hT := hT) (hL := hL) (h := h)

/-! ## Section 3. Templates (Theorems 5 and 6, Proposition 7) -/

/-- Odds of the frozen tail at velocity `v`: `s_kin (v + ν_w)/(v + ν_c)`. -/
noncomputable def tailOdds (skin nuc nuw v : ℝ) : ℝ := skin * ((v + nuw) / (v + nuc))

/-- **Specificity ceiling.** If `0 < ν_c ≤ ν_w`, `s_kin > 0` and `v ≥ 0`, the tail
odds lie between `s_kin` (fast copying) and `s_kin ν_w/ν_c = s_en` (slow copying). -/
theorem tailOdds_between {skin nuc nuw v : ℝ} (hs : 0 < skin) (hc : 0 < nuc) (hcw : nuc ≤ nuw)
    (hv : 0 ≤ v) :
    skin ≤ tailOdds skin nuc nuw v ∧ tailOdds skin nuc nuw v ≤ skin * (nuw / nuc) := by
  exact HeredityCostProofs.tailOdds_between (skin := skin) (nuc := nuc) (nuw := nuw) (v := v) (hs := hs) (hc := hc) (hcw := hcw) (hv := hv)

/-- With `p = b k/(v + ν)`, `log(b K/p) = log(1 + v/ν)`, where `K = k/ν`. -/
theorem tail_log_ratio {b k nu v : ℝ} (hb : 0 < b) (hk : 0 < k) (hnu : 0 < nu) (hv : 0 ≤ v) :
    Real.log (b * (k / nu) / (b * k / (v + nu))) = Real.log (1 + v / nu) := by
  exact HeredityCostProofs.tail_log_ratio (b := b) (k := k) (nu := nu) (v := v) (hb := hb) (hk := hk) (hnu := hnu) (hv := hv)

/-- Zero-order growth criterion: `v = ν(b K − 1)` is positive exactly when
`b K > 1`. -/
theorem zero_order_velocity_pos {nu b K : ℝ} (hnu : 0 < nu) :
    0 < nu * (b * K - 1) ↔ 1 < b * K := by
  exact HeredityCostProofs.zero_order_velocity_pos (nu := nu) (b := b) (K := K) (hnu := hnu)

/-- The entropy production per incorporated unit, `Σ p_σ log(1 + v/ν_σ)`, is
non-negative for `v ≥ 0`, `p_σ ≥ 0` and `ν_σ > 0`. -/
theorem ep_per_unit_nonneg {ι : Type*} (s : Finset ι) (p nu : ι → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hnu : ∀ i ∈ s, 0 < nu i) :
    0 ≤ ∑ i ∈ s, p i * Real.log (1 + v / nu i) := by
  exact HeredityCostProofs.ep_per_unit_nonneg (ι := ι) (s := s) (p := p) (nu := nu) (v := v) (hv := hv) (hp := hp) (hnu := hnu)

/-- For a finite distribution with strictly positive removal rate `ν_i` on its support,
the entropy production per incorporated unit at zero velocity is `Σ_i p_i log(1 + 0/ν_i) = 0`. -/
theorem ep_per_unit_zero {ι : Type*} (s : Finset ι) (p nu : ι → ℝ) :
    ∑ i ∈ s, p i * Real.log (1 + 0 / nu i) = 0 := by
  exact HeredityCostProofs.ep_per_unit_zero (ι := ι) (s := s) (p := p) (nu := nu)

/-- **Cost per faithful copy.** Each attempt starts at the first site and aborts on the
first error. Conditional on reaching any site, its error probability is the same `0 < ε < 1`
on every attempt. Site `j + 1` is reached with probability `(1 − ε)^j`, and all `k` sites
succeed with probability `(1 − ε)^k`. Dividing the expected incorporations per attempt by
this success probability gives `((1 − ε)^(−k) − 1)/ε` incorporations per faithful copy,
including incorporations spent on failed attempts. -/
theorem abortion_cost_identity {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    (∑ j ∈ range k, (1 - ε) ^ j) / (1 - ε) ^ k = (((1 - ε) ^ k)⁻¹ - 1) / ε := by
  exact HeredityCostProofs.abortion_cost_identity (ε := ε) (hε := hε) (hε1 := hε1) (k := k)

/-- For a length-`k` copy that aborts on the first error and restarts at site one,
assume the error probability is `0 < ε < 1` conditional on reaching each site of each
attempt. The expected incorporation count per faithful copy, `((1 − ε)^(−k) − 1)/ε`,
is at least `(exp(k ε) − 1)/ε`. -/
theorem abortion_cost_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    (Real.exp (k * ε) - 1) / ε ≤ (((1 - ε) ^ k)⁻¹ - 1) / ε := by
  exact HeredityCostProofs.abortion_cost_lower (ε := ε) (hε := hε) (hε1 := hε1) (k := k)

/-- A discard stage that loses correct monomers with probability `x ∈ [0, 1)` and
discards wrong ones with odds at most `s₀ x/(1 − x)` has odds gain at most
`(1 − x)/(1/(1 + s₀ x/(1 − x))) = 1 − x + s₀ x`. -/
theorem discard_stage_gain {s0 x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hs : 0 < s0) :
    (1 - x) / (1 / (1 + s0 * x / (1 - x))) = 1 - x + s0 * x := by
  exact HeredityCostProofs.discard_stage_gain (s0 := s0) (x := x) (hx0 := hx0) (hx1 := hx1) (hs := hs)

/-- **Discard-stage gain.** If a stage discards correct monomers with probability
`x < 1` and wrong ones with probability `y < 1`, with discard odds `y/(1 − y) ≤ s₀ x/(1 − x)`,
then its odds gain `(1 − x)/(1 − y)` is at most `1 − x + s₀ x`. -/
theorem discard_gain_le {s0 x y : ℝ} (hx1 : x < 1) (hy1 : y < 1)
    (hodds : y / (1 - y) ≤ s0 * x / (1 - x)) :
    (1 - x) / (1 - y) ≤ 1 - x + s0 * x := by
  exact HeredityCostProofs.discard_gain_le (s0 := s0) (x := x) (y := y) (hx1 := hx1) (hy1 := hy1) (hodds := hodds)

/-- **Kinetic proofreading tax.** For any finite pipeline with loss probabilities
`x_i ∈ [0, 1)` and `s₀ ≥ 1`, `Σ log(1 − x_i + s₀ x_i) ≤ (s₀ − 1)(−log Π(1 − x_i))`. -/
theorem proofreading_tax {ι : Type*} (s : Finset ι) (x : ι → ℝ) {s0 : ℝ} (hs : 1 ≤ s0)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i < 1) :
    ∑ i ∈ s, Real.log (1 - x i + s0 * x i) ≤
      (s0 - 1) * (-Real.log (∏ i ∈ s, (1 - x i))) := by
  exact HeredityCostProofs.proofreading_tax (ι := ι) (s := s) (x := x) (s0 := s0) (hs := hs) (hx0 := hx0) (hx1 := hx1)

/-- If `s₀ > 1` and `log G ≤ (s₀ − 1)(−log S)`, then `log(1/S) ≥ log G/(s₀ − 1)`.
For a positive kept fraction `0 < S ≤ 1` and positive gain `G = X/s₀ > 0`, the cost
`1/S` in correct monomers incorporated per accepted correct monomer is at least `G^(1/(s₀ − 1))`. -/
theorem proofreading_cost_floor {S G s0 : ℝ} (hs : 1 < s0)
    (h : Real.log G ≤ (s0 - 1) * (-Real.log S)) :
    Real.log G / (s0 - 1) ≤ Real.log (1 / S) := by
  exact HeredityCostProofs.proofreading_cost_floor (S := S) (G := G) (s0 := s0) (hs := hs) (h := h)

/-- **The tax of a whole pipeline.** Take `s₀ > 1` and a finite pipeline in which
stage `i` discards correct monomers with probability `x_i ∈ [0, 1)` and wrong ones with
probability `y_i < 1`, with `y_i/(1 − y_i) ≤ s₀ x_i/(1 − x_i)`. If the pipeline raises the odds
from `s₀` to `X`, that is `X/s₀ = Π (1 − x_i)/(1 − y_i)`, then the kept fraction
`S = Π (1 − x_i)` satisfies `log(1/S) ≥ log(X/s₀)/(s₀ − 1)`. -/
theorem pipeline_cost_floor {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {s0 X : ℝ} (hs : 1 < s0)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i < 1) (hy1 : ∀ i ∈ s, y i < 1)
    (hodds : ∀ i ∈ s, y i / (1 - y i) ≤ s0 * x i / (1 - x i))
    (hX : X / s0 = ∏ i ∈ s, (1 - x i) / (1 - y i)) :
    Real.log (X / s0) / (s0 - 1) ≤ Real.log (1 / ∏ i ∈ s, (1 - x i)) := by
  exact HeredityCostProofs.pipeline_cost_floor (ι := ι) (s := s) (x := x) (y := y) (s0 := s0) (X := X) (hs := hs) (hx0 := hx0) (hx1 := hx1) (hy1 := hy1) (hodds := hodds) (hX := hX)

/-- Of the `2^m` fair-coin splits of `m ≥ 1` carriers, `2^m − 2` give each
daughter at least one carrier. -/
theorem nontrivial_split_card (m : ℕ) (hm : 1 ≤ m) :
    (((Finset.univ : Finset (Finset (Fin m))).erase ∅).erase Finset.univ).card = 2 ^ m - 2 := by
  exact HeredityCostProofs.nontrivial_split_card (m := m) (hm := hm)

/-- So both daughters receive a carrier with probability
`(2^m − 2)/2^m = 1 − (1/2)^{m−1}`. -/
theorem fair_coin_success (m : ℕ) (hm : 1 ≤ m) :
    ((2:ℝ) ^ m - 2) / 2 ^ m = 1 - (1 / 2 : ℝ) ^ (m - 1) := by
  exact HeredityCostProofs.fair_coin_success (m := m) (hm := hm)

/-- **Assortment necessity.** If `T` independent divisions, each failing with
probability `y < 1`, all succeed with probability at least `1 − δ` (`δ < 1`), then
`T y ≤ −log(1 − δ)`. -/
theorem assortment_necessity {y δ : ℝ} (T : ℕ) (hy1 : y < 1) (hδ1 : δ < 1)
    (h : 1 - δ ≤ (1 - y) ^ T) : T * y ≤ -Real.log (1 - δ) := by
  exact HeredityCostProofs.assortment_necessity (y := y) (δ := δ) (T := T) (hy1 := hy1) (hδ1 := hδ1) (h := h)

/-- **Assortment sufficiency.** If `y ≤ 1` and `T y ≤ δ`, then
`(1 − y)^T ≥ 1 − δ`. -/
theorem assortment_sufficiency {y δ : ℝ} (T : ℕ) (hy1 : y ≤ 1)
    (h : T * y ≤ δ) : 1 - δ ≤ (1 - y) ^ T := by
  exact HeredityCostProofs.assortment_sufficiency (y := y) (δ := δ) (T := T) (hy1 := hy1) (h := h)

/-! ## Section 4. Proofreading at finite fuel affinity (Theorems 8 to 11, Corollary 9) -/

/-- The quasistatic stage factor `g(t) = (b + t)/(1 + t)` lies in `[1, b]` for
`b ≥ 1` and `t ≥ 0`. -/
theorem stage_factor_bounds {b t : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ t) :
    1 ≤ (b + t) / (1 + t) ∧ (b + t) / (1 + t) ≤ b := by
  exact HeredityCostProofs.stage_factor_bounds (b := b) (t := t) (hb := hb) (ht := ht)

/-- `g` is non-increasing on `t ≥ 0` for `b ≥ 1`. -/
theorem stage_factor_antitone {b t t' : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ t) (htt : t ≤ t') :
    (b + t') / (1 + t') ≤ (b + t) / (1 + t) := by
  exact HeredityCostProofs.stage_factor_antitone (b := b) (t := t) (t' := t') (hb := hb) (ht := ht) (htt := htt)

/-- The polynomial identity behind the cap:
`(1 + ac)²(1 + t)(c² + a²t) − (a + c)²(c² + t)(1 + a²t) = (a² − 1)(c² − 1)(at − c)²`. -/
theorem sharp_cap_gap (a c t : ℝ) :
    (1 + a * c) ^ 2 * ((1 + t) * (c ^ 2 + a ^ 2 * t)) -
        (a + c) ^ 2 * ((c ^ 2 + t) * (1 + a ^ 2 * t)) =
      (a ^ 2 - 1) * (c ^ 2 - 1) * (a * t - c) ^ 2 := by
  exact HeredityCostProofs.sharp_cap_gap (a := a) (c := c) (t := t)

/-- **Sharp cap.** For `a, c ≥ 1` and `t ≥ 0`,
`g(t)/g(a²t) ≤ ((1 + ac)/(a + c))²` with `b = c²`. By `sharp_cap_gap`, equality holds at `t = c/a`. -/
theorem sharp_stage_cap {a c t : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) (ht : 0 ≤ t) :
    ((c ^ 2 + t) / (1 + t)) / ((c ^ 2 + a ^ 2 * t) / (1 + a ^ 2 * t)) ≤
      ((1 + a * c) / (a + c)) ^ 2 := by
  exact HeredityCostProofs.sharp_stage_cap (a := a) (c := c) (t := t) (ha := ha) (hc := hc) (ht := ht)

/-- **The cap is attained.** For `a, c ≥ 1`, at `t = c/a` the ratio equals
`((1 + ac)/(a + c))²`. -/
theorem sharp_stage_cap_attained {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    ((c ^ 2 + c / a) / (1 + c / a)) / ((c ^ 2 + a ^ 2 * (c / a)) / (1 + a ^ 2 * (c / a))) =
      ((1 + a * c) / (a + c)) ^ 2 := by
  exact HeredityCostProofs.sharp_stage_cap_attained (a := a) (c := c) (ha := ha) (hc := hc)

/-- The sharp cap in the variables of the paper: for `s, b ≥ 1` and `t ≥ 0`,
`((b + t)/(1 + t))/((b + s t)/(1 + s t)) ≤ G*(s, b) = ((1 + √s √b)/(√s + √b))²`. -/
theorem sharp_stage_cap_sb {s b t : ℝ} (hs : 1 ≤ s) (hb : 1 ≤ b) (ht : 0 ≤ t) :
    ((b + t) / (1 + t)) / ((b + s * t) / (1 + s * t)) ≤
      ((1 + √s * √b) / (√s + √b)) ^ 2 := by
  exact HeredityCostProofs.sharp_stage_cap_sb (s := s) (b := b) (t := t) (hs := hs) (hb := hb) (ht := ht)

/-- **Reattachment under cycle balance.** Assume the binding/discard cycle and its
reattachment/release reverse obey `(b k)d = b(d⁻ u)`. With `b ≠ 0` and `u ≠ 0` this
forces the reattachment rate `d⁻ = (k/u)d`. -/
theorem reattach_forced {b k u d dm : ℝ} (hb : b ≠ 0) (hu : u ≠ 0)
    (h : (b * k) * d = b * (dm * u)) : dm = k / u * d := by
  exact HeredityCostProofs.reattach_forced (b := b) (k := k) (u := u) (d := d) (dm := dm) (hb := hb) (hu := hu) (h := h)

/-- The occupancy of a bound monomer relative to the empty site is
`(b k + K d)/(u + d + ω)` with `K = k/u`. At lock-in rate `ω = 0` it equals `K g(d/u)` for `u > 0`
and `d ≥ 0`. -/
theorem occupancy_quasistatic {b k u d : ℝ} (hu : 0 < u) (hd : 0 ≤ d) :
    (b * k + k / u * d) / (u + d + 0) = k / u * ((b + d / u) / (1 + d / u)) := by
  exact HeredityCostProofs.occupancy_quasistatic (b := b) (k := k) (u := u) (d := d) (hu := hu) (hd := hd)

/-- **Cap for the stage model, quasistatic.** Take `s₀, b ≥ 1`, positive `k` and
`u` and non-negative `d` for both monomer types. Suppose the energetic discrimination satisfies
`K_c ≤ s₀ K_w` and the discard discrimination satisfies `t_w ≤ s₀ t_c`, with `t = d/u`. Then the
quasistatic odds of correct over wrong are at most `s₀ G*(s₀, b)`. -/
theorem stage_odds_quasistatic {s0 b kc kw uc uw dc dw : ℝ} (hs : 1 ≤ s0) (hb : 1 ≤ b)
    (hkc : 0 < kc) (hkw : 0 < kw) (huc : 0 < uc) (huw : 0 < uw) (hdc : 0 ≤ dc) (hdw : 0 ≤ dw)
    (hK : kc / uc ≤ s0 * (kw / uw)) (ht : dw / uw ≤ s0 * (dc / uc)) :
    ((b * kc + kc / uc * dc) / (uc + dc + 0)) / ((b * kw + kw / uw * dw) / (uw + dw + 0)) ≤
      s0 * ((1 + √s0 * √b) / (√s0 + √b)) ^ 2 := by
  exact HeredityCostProofs.stage_odds_quasistatic (s0 := s0) (b := b) (kc := kc) (kw := kw) (uc := uc) (uw := uw) (dc := dc) (dw := dw) (hs := hs) (hb := hb) (hkc := hkc) (hkw := hkw) (huc := huc) (huw := huw) (hdc := hdc) (hdw := hdw) (hK := hK) (ht := ht)

/-- **Finite speed.** Under the hypotheses of `stage_odds_quasistatic`, suppose
also `k_c ≤ s₀ k_w` and `t_c ≤ t_w`. Then at every lock-in rate `ω ≥ 0` the odds of the stage
are at most `s₀ G*(s₀, b)`. -/
theorem stage_odds_any_speed {s0 b kc kw uc uw dc dw ω : ℝ} (hs : 1 ≤ s0) (hb : 1 ≤ b)
    (hkc : 0 < kc) (hkw : 0 < kw) (huc : 0 < uc) (huw : 0 < uw) (hdc : 0 ≤ dc) (hdw : 0 ≤ dw)
    (hω : 0 ≤ ω) (hk : kc ≤ s0 * kw) (hK : kc / uc ≤ s0 * (kw / uw))
    (ht1 : dc / uc ≤ dw / uw) (ht : dw / uw ≤ s0 * (dc / uc)) :
    ((b * kc + kc / uc * dc) / (uc + dc + ω)) / ((b * kw + kw / uw * dw) / (uw + dw + ω)) ≤
      s0 * ((1 + √s0 * √b) / (√s0 + √b)) ^ 2 := by
  exact HeredityCostProofs.stage_odds_any_speed (s0 := s0) (b := b) (kc := kc) (kw := kw) (uc := uc) (uw := uw) (dc := dc) (dw := dw) (ω := ω) (hs := hs) (hb := hb) (hkc := hkc) (hkw := hkw) (huc := huc) (huw := huw) (hdc := hdc) (hdw := hdw) (hω := hω) (hk := hk) (hK := hK) (ht1 := ht1) (ht := ht)

/-- Odds `R (D_w + ω)/(D_c + ω)` with `R ≥ 0`, `D_c > 0` and `ω ≥ 0` never exceed
the larger of the endpoint values `R D_w/D_c` and `R`. -/
theorem finite_speed_odds {R Dc Dw κ : ℝ} (hR : 0 ≤ R) (hc : 0 < Dc) (hk : 0 ≤ κ) :
    R * ((Dw + κ) / (Dc + κ)) ≤ max (R * (Dw / Dc)) R := by
  exact HeredityCostProofs.finite_speed_odds (R := R) (Dc := Dc) (Dw := Dw) (κ := κ) (hR := hR) (hc := hc) (hk := hk)

/-- `(1 + ac)/(a + c) ≥ 1` for `a, c ≥ 1`, so `G* ≥ 1`. -/
theorem cap_ge_one {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) : 1 ≤ (1 + a * c) / (a + c) := by
  exact HeredityCostProofs.cap_ge_one (a := a) (c := c) (ha := ha) (hc := hc)

/-- `(1 + ac)/(a + c) ≤ c` for `a, c ≥ 1`, so `G* ≤ b`. -/
theorem cap_le_affinity {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) : (1 + a * c) / (a + c) ≤ c := by
  exact HeredityCostProofs.cap_le_affinity (a := a) (c := c) (ha := ha) (hc := hc)

/-- `(1 + ac)/(a + c) ≤ a` for `a, c ≥ 1`, so `G* ≤ s`. -/
theorem cap_le_specificity {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) : (1 + a * c) / (a + c) ≤ a := by
  exact HeredityCostProofs.cap_le_specificity (a := a) (c := c) (ha := ha) (hc := hc)

/-- At equilibrium (`c = 1`, that is `b = 1`), `(1 + a)/(a + 1) = 1`, so
`G* = 1`. -/
theorem cap_at_equilibrium {a : ℝ} (ha : 1 ≤ a) : (1 + a * 1) / (a + 1) = 1 := by
  exact HeredityCostProofs.cap_at_equilibrium (a := a) (ha := ha)

/-- `(1 + ac)/(a + c)` is non-decreasing in `a ≥ 1` for `c ≥ 1`. -/
theorem cap_mono {a a' c : ℝ} (ha : 1 ≤ a) (haa : a ≤ a') (hc : 1 ≤ c) :
    (1 + a * c) / (a + c) ≤ (1 + a' * c) / (a' + c) := by
  exact HeredityCostProofs.cap_mono (a := a) (a' := a') (c := c) (ha := ha) (haa := haa) (hc := hc)

/-- **Corollary 9 for `G*` itself.** For `s, b ≥ 1`, `1 ≤ G*(s, b) ≤ s`,
`G*(s, b) ≤ b`, and `G*(s, 1) = 1`. -/
theorem cap_sq_bounds {s b : ℝ} (hs : 1 ≤ s) (hb : 1 ≤ b) :
    1 ≤ ((1 + √s * √b) / (√s + √b)) ^ 2 ∧ ((1 + √s * √b) / (√s + √b)) ^ 2 ≤ s ∧
      ((1 + √s * √b) / (√s + √b)) ^ 2 ≤ b ∧ ((1 + √s * √1) / (√s + √1)) ^ 2 = 1 := by
  exact HeredityCostProofs.cap_sq_bounds (s := s) (b := b) (hs := hs) (hb := hb)

/-- Away from equilibrium the cap exceeds one: `G*(s, b) > 1` for `s, b > 1`. -/
theorem cap_sq_gt_one {s b : ℝ} (hs : 1 < s) (hb : 1 < b) :
    1 < ((1 + √s * √b) / (√s + √b)) ^ 2 := by
  exact HeredityCostProofs.cap_sq_gt_one (s := s) (b := b) (hs := hs) (hb := hb)

/-- `G*(s, b)` is non-decreasing in the specificity: `G*(s, b) ≤ G*(s', b)` for
`1 ≤ s ≤ s'` and `b ≥ 1`. -/
theorem cap_sq_mono {s s' b : ℝ} (hs : 1 ≤ s) (hss : s ≤ s') (hb : 1 ≤ b) :
    ((1 + √s * √b) / (√s + √b)) ^ 2 ≤ ((1 + √s' * √b) / (√s' + √b)) ^ 2 := by
  exact HeredityCostProofs.cap_sq_mono (s := s) (s' := s') (b := b) (hs := hs) (hss := hss) (hb := hb)

/-- **Power form of the cap.** For `s, b ≥ 1`, `G*(s, b) ≤ b^κ` with
`κ = (√s − 1)/(√s + 1)`. -/
theorem cap_le_rpow {s b : ℝ} (hs : 1 ≤ s) (hb : 1 ≤ b) :
    ((1 + √s * √b) / (√s + √b)) ^ 2 ≤ b ^ ((√s - 1) / (√s + 1)) := by
  exact HeredityCostProofs.cap_le_rpow (s := s) (b := b) (hs := hs) (hb := hb)

/-- **Kinetic limit.** For fixed `s ≥ 1`, `G*(s, b) → s` as `b → ∞`. -/
theorem cap_tendsto_specificity {s : ℝ} (hs : 1 ≤ s) :
    Tendsto (fun b : ℝ => ((1 + √s * √b) / (√s + √b)) ^ 2) atTop (𝓝 s) := by
  exact HeredityCostProofs.cap_tendsto_specificity (s := s) (hs := hs)

/-- **Stage count.** If `n` stages with gain at most `G > 1` each reach
`L ≤ n log G`, where `L = log(X/s₀)`, then `n ≥ L/log G`. -/
theorem stages_needed {n G L : ℝ} (hG : 1 < G) (h : L ≤ n * Real.log G) :
    L / Real.log G ≤ n := by
  exact HeredityCostProofs.stages_needed (n := n) (G := G) (L := L) (hG := hG) (h := h)

/-- If `1 < G ≤ b`, `L ≥ 0` and `L ≤ n log G`, then `n ≥ L/log b`. For a fixed positive
target log gain `L > 0`, this lower bound tends to infinity as `b ↓ 1` (`stages_bound_tendsto`). -/
theorem stages_diverge {n G b L : ℝ} (hG : 1 < G) (hGb : G ≤ b) (hL : 0 ≤ L)
    (h : L ≤ n * Real.log G) : L / Real.log b ≤ n := by
  exact HeredityCostProofs.stages_diverge (n := n) (G := G) (b := b) (L := L) (hG := hG) (hGb := hGb) (hL := hL) (h := h)

/-- For `L > 0`, `L/log b → ∞` as `b ↓ 1`. -/
theorem stages_bound_tendsto {L : ℝ} (hL : 0 < L) :
    Tendsto (fun b : ℝ => L / Real.log b) (𝓝[>] 1) atTop := by
  exact HeredityCostProofs.stages_bound_tendsto (L := L) (hL := hL)

/-- **Stage count against the cap.** For `s₀, b > 1`, if `n` stages reach
`L ≤ n log G*(s₀, b)`, then `n ≥ L/log G*(s₀, b)` and, for `L ≥ 0`, `n ≥ L/log b`. -/
theorem stage_count_cap {s0 b n L : ℝ} (hs : 1 < s0) (hb : 1 < b)
    (h : L ≤ n * Real.log (((1 + √s0 * √b) / (√s0 + √b)) ^ 2)) :
    L / Real.log (((1 + √s0 * √b) / (√s0 + √b)) ^ 2) ≤ n ∧
      (0 ≤ L → L / Real.log b ≤ n) := by
  exact HeredityCostProofs.stage_count_cap (s0 := s0) (b := b) (n := n) (L := L) (hs := hs) (hb := hb) (h := h)

/-- **Work floor.** Take `n ≥ 0` stages, each paying at least one fuel
molecule (`log b`) per accepted monomer, and suppose `L ≤ n log G` and `log G ≤ κ log b` with
`κ > 0`. Then the work satisfies `n log b ≥ L/κ`, a bound that does not depend on `b`. -/
theorem proofreading_work_floor {n G b L κ : ℝ} (hκ : 0 < κ) (hn : 0 ≤ n)
    (hreach : L ≤ n * Real.log G) (hcap : Real.log G ≤ κ * Real.log b) :
    L / κ ≤ n * Real.log b := by
  exact HeredityCostProofs.proofreading_work_floor (n := n) (G := G) (b := b) (L := L) (κ := κ) (hκ := hκ) (hn := hn) (hreach := hreach) (hcap := hcap)

/-- **Work floor against the cap.** For `s₀, b > 1` and `n ≥ 0`, if
`L ≤ n log G*(s₀, b)`, then `n log b ≥ L/κ` with `κ = (√s₀ − 1)/(√s₀ + 1)`. -/
theorem work_floor_cap {s0 b n L : ℝ} (hs : 1 < s0) (hb : 1 < b) (hn : 0 ≤ n)
    (h : L ≤ n * Real.log (((1 + √s0 * √b) / (√s0 + √b)) ^ 2)) :
    L / ((√s0 - 1) / (√s0 + 1)) ≤ n * Real.log b := by
  exact HeredityCostProofs.work_floor_cap (s0 := s0) (b := b) (n := n) (L := L) (hs := hs) (hb := hb) (hn := hn) (h := h)

/-- Without proofreading the work per monomer is `log b`, which tends to `0` as
`b → 1`. -/
theorem unproofread_free : Tendsto (fun b : ℝ => Real.log b) (nhds 1) (nhds 0) := by
  exact HeredityCostProofs.unproofread_free

/-! ## Section 5. The horizon (Theorem 12) -/

/-- **Neutral transmission.** If `N` copied sites with error `ε < 1` are all
correct with probability at least `1 − δ` (`δ < 1`), then `N ε ≤ −log(1 − δ)`. -/
theorem neutral_odds_required {ε δ : ℝ} (N : ℕ) (hε1 : ε < 1) (hδ1 : δ < 1)
    (h : 1 - δ ≤ (1 - ε) ^ N) : N * ε ≤ -Real.log (1 - δ) := by
  exact HeredityCostProofs.neutral_odds_required (ε := ε) (δ := δ) (N := N) (hε1 := hε1) (hδ1 := hδ1) (h := h)

/-- Then the odds satisfy `(1 − ε)/ε ≥ N/L − 1`, where `L = −log(1 − δ) > 0` and
`ε > 0`. -/
theorem neutral_odds_lower {ε L N : ℝ} (hε0 : 0 < ε) (hL : 0 < L) (h : N * ε ≤ L) :
    N / L - 1 ≤ (1 - ε) / ε := by
  exact HeredityCostProofs.neutral_odds_lower (ε := ε) (L := L) (N := N) (hε0 := hε0) (hL := hL) (h := h)

/-- **Template work envelope.** Fix `k, L > 0`, `s₀ > 1`,
`b > 1` and any `C`. For all large `T`, every odds `X ≥ kT/L − 1` makes the kinetic-tax work
`log b · (X/s₀)^{1/(s₀−1)}` exceed `C log T`. -/
theorem neutral_template_work_dominates {k L s0 b C : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hs : 1 < s0) (hb : 1 < b) :
    ∀ᶠ T in atTop, ∀ X : ℝ, k * T / L - 1 ≤ X →
      C * Real.log T < Real.log b * (X / s0) ^ (1 / (s0 - 1)) := by
  exact HeredityCostProofs.neutral_template_work_dominates (k := k) (L := L) (s0 := s0) (b := b) (C := C) (hk := hk) (hL := hL) (hs := hs) (hb := hb)

/-- **Selection.** If `ε ≤ 1` and `k ε ≤ 1 − q*`, then a `k`-site word is
faithful with probability at least `q*`. The requirement does not depend on `T`. -/
theorem selected_fidelity_suffices {ε q : ℝ} (k : ℕ) (hε1 : ε ≤ 1)
    (h : k * ε ≤ 1 - q) : q ≤ (1 - ε) ^ k := by
  exact HeredityCostProofs.selected_fidelity_suffices (ε := ε) (q := q) (k := k) (hε1 := hε1) (h := h)

/-- For positive integers k and M, a positive total count n ≤ 2kM and pressure D > 0,
take nonnegative counts summing to n and nonnegative rates b, ℓ, h. Summing the forward and reverse
event rates gives the displayed upper bound, linear in M at fixed k and chemistry. -/
theorem shared_clock_rate (k M : ℕ) (n D b ℓ h : ℝ) (x y : Fin k → ℝ)
    (hk : 0 < k) (hM : 0 < M) (hn : 0 < n) (hD : 0 < D)
    (hb : 0 ≤ b) (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (htot : ∑ i, (x i + y i) = n) (hstop : n ≤ 2 * k * M) :
    (b + ℓ) * n + D / n * (∑ i, (x i * (x i - 1) + y i * (y i - 1) + h * x i * y i)) +
      k * h * (n + 1) / D ≤
      (2 * k * (b + ℓ + (1 + h) * D) + 3 * (k : ℝ) ^ 2 * h / D) * M := by
  exact HeredityCostProofs.shared_clock_rate (k := k) (M := M) (n := n) (D := D) (b := b) (ℓ := ℓ) (h := h) (x := x) (y := y) (hk := hk) (hM := hM) (hn := hn) (hD := hD) (hb := hb) (hℓ := hℓ) (hh := hh) (hx := hx) (hy := hy) (htot := htot) (hstop := hstop)

/-- Mass at n of a Poisson proposal clock with mean a ≥ 0. -/
noncomputable def tickMass (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-a) * a ^ n / n.factorial

/-- Iterate a good-return kernel. A missing transition ends the mission in failure. -/
noncomputable def missionSurvival {S : Type*} [Fintype S] (K : S → S → ℝ) (T : ℕ) : S → ℝ :=
  Nat.rec (motive := fun _ => S → ℝ) (fun _ => 1)
    (fun _ previous x => ∑ y, K x y * previous y) T

/-- If nonnegative failure f(n) decreases with the number of ticks and
has mean d under a Poisson clock of mean a ≥ 0, then f(N) ≤ 2d when 2a ≤ N+1. -/
theorem tick_cutoff_failure (f : ℕ → ℝ) (a d : ℝ) (N : ℕ)
    (ha : 0 ≤ a) (hN : 2 * a ≤ N + 1) (hf : ∀ n, 0 ≤ f n) (hm : Antitone f)
    (havg : HasSum (fun n => tickMass a n * f n) d) : f N ≤ 2 * d := by
  exact HeredityCostProofs.tick_cutoff_failure (f := f) (a := a) (d := d) (N := N) (ha := ha) (hN := hN) (hf := hf) (hm := hm) (havg := havg)

/-- q(x,n,y) is the joint mass of a successful two-sister return by n
ticks with tracked newborn y. Suppose its rows are nonnegative, have mass at most one, and gain mass
with n. From each prepared x the one-cycle failure averaged over a Poisson clock of mean a ≥ 0
is at most e ≥ 0. If 2a ≤ N+1 and 2Te ≤ δ, the N-tick policy survives T divisions from x with
probability at least 1−δ. Successive divisions need no independence assumption. -/
theorem clocked_mission_budget {S : Type*} [Fintype S] (q : S → ℕ → S → ℝ)
    (a e δ : ℝ) (N T : ℕ) (ha : 0 ≤ a) (he : 0 ≤ e) (hN : 2 * a ≤ (N : ℝ) + 1)
    (hq : ∀ x n y, 0 ≤ q x n y) (hsub : ∀ x n, ∑ y, q x n y ≤ 1)
    (hmono : ∀ x, Monotone (fun n => ∑ y, q x n y))
    (hwindow : ∀ x, ∃ d ≤ e, HasSum (fun n => tickMass a n * (1 - ∑ y, q x n y)) d)
    (hbudget : (T : ℝ) * (2 * e) ≤ δ) (x : S) :
    1 - δ ≤ missionSurvival (fun u v => q u N v) T x := by
  have result := HeredityCostProofs.clocked_mission_budget (S := S) (q := q) (a := a) (e := e) (δ := δ) (N := N) (T := T) (ha := ha) (he := he) (hN := hN) (hq := hq) (hsub := hsub) (hmono := hmono) (hwindow := hwindow) (hbudget := hbudget) (x := x)
  unfold HeredityCostProofs.missionSurvival at result
  unfold missionSurvival
  exact result

/-- For positive word length k and positive horizon T, charge all signed
net fuel increments over at most N ticks per division. If every increment is at most one and b > 1,
the work in units of kBT per scheduled bit per division is at most N log(b)/k. Pad stopped or failed
traces with zeros. -/
theorem tick_trace_work (T N k : ℕ) (b : ℝ) (hT : 0 < T) (hk : 0 < k) (hb : 1 < b)
    (fuel : Fin T → Fin N → ℝ) (hcharge : ∀ t j, fuel t j ≤ 1) :
    (∑ t, ∑ j, fuel t j) * Real.log b / (k * T) ≤ N * Real.log b / k := by
  exact HeredityCostProofs.tick_trace_work (T := T) (N := N) (k := k) (b := b) (hT := hT) (hk := hk) (hb := hb) (fuel := fuel) (hcharge := hcharge)

/-- At s,b > 1, gain G > 0, correct-unit survival S > 0 and δ ≤ 1,
assume the discard tax log G ≤ (s−1)(−log S) and delivered yield 1−δ ≤ S u for u paid
attempts per scheduled bit. Then u log b ≥ (1−δ) log(b) G^(1/(s−1)). -/
theorem discard_mission_price {s G S b δ u : ℝ} (hs : 1 < s) (hG : 0 < G)
    (hS : 0 < S) (hb : 1 < b) (hδ : δ ≤ 1)
    (hgain : Real.log G ≤ (s - 1) * (-Real.log S))
    (hyield : 1 - δ ≤ S * u) :
    (1 - δ) * (Real.log b * G ^ (1 / (s - 1))) ≤ u * Real.log b := by
  exact HeredityCostProofs.discard_mission_price (s := s) (G := G) (S := S) (b := b) (δ := δ) (u := u) (hs := hs) (hG := hG) (hS := hS) (hb := hb) (hδ := hδ) (hgain := hgain) (hyield := hyield)

/-- Fix k ≥ 1, 0 < δ < 1, b,s > 1, A,c > 0 and 0 ≤ 2a ≤ B.
Assume nonempty finite prepared states for M ≥ M₀, and nonnegative good-return kernels with
nondecreasing row masses at most one. From every prepared state the one-cycle failure averaged
over a Poisson clock of mean aM is at most A exp(−cM). For all sufficiently large integer T there
is a copy number M ≥ M₀ for which the BM-tick policy succeeds for T divisions with probability
at least 1−δ from every prepared state. Its budget BM log(b)/k is at most C log T for a fixed C.
It is strictly below u log(b) for every template with per-site error 0 < ε < 1 meeting
(1−ε)^(kT) ≥ 1−δ, correct survival S > 0, log(((1−ε)/ε)/s) ≤ (s−1)(−log S), and yield S u ≥ 1−δ.
Both budgets count fuel per scheduled binary bit per division, including failures. -/
theorem clocked_neutral_comparison {S : ℕ → Type*} [∀ M, Fintype (S M)]
    (q : (M : ℕ) → S M → ℕ → S M → ℝ) (k B M₀ : ℕ) (a A c δ b s : ℝ)
    (hk : 0 < k) (ha : 0 ≤ a) (hB : 2 * a ≤ B) (hA : 0 < A) (hc : 0 < c)
    (hd : 0 < δ) (hd' : δ < 1) (hb : 1 < b) (hs : 1 < s)
    (prepared : ∀ M ≥ M₀, Nonempty (S M))
    (hq : ∀ M x n y, 0 ≤ q M x n y) (hsub : ∀ M x n, ∑ y, q M x n y ≤ 1)
    (hmono : ∀ M x, Monotone (fun n => ∑ y, q M x n y))
    (hwindow : ∀ M ≥ M₀, ∀ x, ∃ d ≤ A * Real.exp (-c * M),
      HasSum (fun n => tickMass (a * M) n * (1 - ∑ y, q M x n y)) d) :
    ∃ C : ℝ, ∀ᶠ T : ℕ in Filter.atTop, ∃ M ≥ M₀, Nonempty (S M) ∧
      (∀ x, 1 - δ ≤ missionSurvival (fun u v => q M u (B * M) v) T x) ∧
      (B * M : ℕ) * Real.log b / k ≤ C * Real.log T ∧
      ∀ ε Skeep u : ℝ, 0 < ε → ε < 1 → 0 < Skeep →
        1 - δ ≤ (1 - ε) ^ (k * T) →
        Real.log (((1 - ε) / ε) / s) ≤ (s - 1) * (-Real.log Skeep) →
        1 - δ ≤ Skeep * u → (B * M : ℕ) * Real.log b / k < u * Real.log b := by
  have result := HeredityCostProofs.clocked_neutral_comparison (S := S) (q := q) (k := k) (B := B) (M₀ := M₀) (a := a) (A := A) (c := c) (δ := δ) (b := b) (s := s) (hk := hk) (ha := ha) (hB := hB) (hA := hA) (hc := hc) (hd := hd) (hd' := hd') (hb := hb) (hs := hs) (prepared := prepared) (hq := hq) (hsub := hsub) (hmono := hmono) (hwindow := hwindow)
  unfold HeredityCostProofs.missionSurvival at result
  unfold missionSurvival
  exact result

/-! ## Section 6. Holding a bit (Theorem 13, Proposition 14, Corollary 15) -/

/-- For positive `a_i, b_i` on a finite non-empty set,
`Σ (a_i − b_i) log(a_i/b_i) ≥ (A − B) log(A/B)` with `A = Σ a_i` and `B = Σ b_i`. -/
theorem mirror_floor {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) (hs : s.Nonempty) :
    ((∑ i ∈ s, a i) - ∑ i ∈ s, b i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, (a i - b i) * Real.log (a i / b i) := by
  exact HeredityCostProofs.mirror_floor (ι := ι) (s := s) (a := a) (b := b) (ha := ha) (hb := hb) (hs := hs)

/-- Every reversible edge contributes `(a − b) log(a/b) ≥ 0` for `a, b > 0`. -/
theorem edge_term_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * Real.log (a / b) := by
  exact HeredityCostProofs.edge_term_nonneg (a := a) (b := b) (ha := ha) (hb := hb)

/-- Restricting to a subset of the edges can only lower the entropy production: for
positive fluxes `a, b` on a finite edge set `E` and `F ⊆ E`,
`Σ_F (a − b) log(a/b) ≤ Σ_E (a − b) log(a/b)`. -/
theorem partial_ep_le {ι : Type*} (E F : Finset ι) (hFE : F ⊆ E) (a b : ι → ℝ)
    (ha : ∀ i ∈ E, 0 < a i) (hb : ∀ i ∈ E, 0 < b i) :
    ∑ i ∈ F, (a i - b i) * Real.log (a i / b i) ≤
      ∑ i ∈ E, (a i - b i) * Real.log (a i / b i) := by
  exact HeredityCostProofs.partial_ep_le (ι := ι) (E := E) (F := F) (hFE := hFE) (a := a) (b := b) (ha := ha) (hb := hb)

/-- **Holding floor for any network.** Take a finite support `A` with positive
probabilities `P`, counts `X, Y` and an interconversion move `mv`. Suppose `mv` maps the states
with `X ≥ 1` one-to-one onto the states with `Y ≥ 1`. Then the entropy production of the
interconversion edges, with forward flux `ℓ X_i P_i` and reverse flux `ℓ Y_{mv i} P_{mv i}`, is
at least `ℓ (E X − E Y) log(E X/E Y)`. -/
theorem network_holding_floor {S : Type*} (A : Finset S) (P : S → ℝ) (X Y : S → ℕ) (mv : S → S)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hP : ∀ i ∈ A, 0 < P i)
    (hmaps : ∀ i ∈ A.filter (fun i => 1 ≤ X i), mv i ∈ A.filter (fun j => 1 ≤ Y j))
    (hinj : Set.InjOn mv ↑(A.filter (fun i => 1 ≤ X i)))
    (hsurj : Set.SurjOn mv ↑(A.filter (fun i => 1 ≤ X i)) ↑(A.filter (fun j => 1 ≤ Y j)))
    (hne : (A.filter (fun i => 1 ≤ X i)).Nonempty) :
    ℓ * ((∑ i ∈ A, (X i : ℝ) * P i) - ∑ i ∈ A, (Y i : ℝ) * P i) *
        Real.log ((∑ i ∈ A, (X i : ℝ) * P i) / ∑ i ∈ A, (Y i : ℝ) * P i) ≤
      ∑ i ∈ A.filter (fun i => 1 ≤ X i),
        (ℓ * X i * P i - ℓ * Y (mv i) * P (mv i)) *
          Real.log ((ℓ * X i * P i) / (ℓ * Y (mv i) * P (mv i))) := by
  exact HeredityCostProofs.network_holding_floor (S := S) (A := A) (P := P) (X := X) (Y := Y) (mv := mv) (ℓ := ℓ) (hℓ := hℓ) (hP := hP) (hmaps := hmaps) (hinj := hinj) (hsurj := hsurj) (hne := hne)

/-- For `n > 0` and `−1 < r < 1` both means `E X = n(1 + r)/2` and `E Y = n(1 − r)/2`
are positive. Then `(E X − E Y) log(E X/E Y) = n r log((1 + r)/(1 − r))`. In ordinary
real notation the right side is `2 n r artanh r`. -/
theorem contrast_form {n r : ℝ} (hn : 0 < n) (hr1 : r < 1) :
    (n * (1 + r) / 2 - n * (1 - r) / 2) * Real.log ((n * (1 + r) / 2) / (n * (1 - r) / 2)) =
      n * r * Real.log ((1 + r) / (1 - r)) := by
  exact HeredityCostProofs.contrast_form (n := n) (r := r) (hn := hn) (hr1 := hr1)

/-- **Fuel bound.** If the work is `W = S + D₁ − D₀` (ensemble ledger), the
entropy production over time `τ` is `S ≥ R τ`, and `D₁ ≥ −c`, then `W ≥ R τ − D₀ − c`. -/
theorem housekeeping_work {W S D0 D1 R τ c : ℝ} (hW : W = S + D1 - D0) (hS : R * τ ≤ S)
    (hD : -c ≤ D1) : R * τ - D0 - c ≤ W := by
  exact HeredityCostProofs.housekeeping_work (W := W) (S := S) (D0 := D0) (D1 := D1) (R := R) (τ := τ) (c := c) (hW := hW) (hS := hS) (hD := hD)

/-- **Without fuel** (`W = 0`) and with `R > 0`, the memory lasts at most
`τ ≤ (D₀ + c)/R`. -/
theorem zero_fuel_survival {S D0 D1 R τ c : ℝ} (hR : 0 < R) (hW : 0 = S + D1 - D0)
    (hS : R * τ ≤ S) (hD : -c ≤ D1) : τ ≤ (D0 + c) / R := by
  exact HeredityCostProofs.zero_fuel_survival (S := S) (D0 := D0) (D1 := D1) (R := R) (τ := τ) (c := c) (hR := hR) (hW := hW) (hS := hS) (hD := hD)

/-- For the supplied pump concentration ratio `X/Y = (ℓ + χ b)/(ℓ + χ)` with
`ℓ, χ > 0`, the signed gap `b − X/Y` equals `ℓ(b − 1)/(ℓ + χ)`. -/
theorem pump_gap {ell kappa b : ℝ} (hl : 0 < ell) (hk : 0 < kappa) :
    b - (ell + kappa * b) / (ell + kappa) = ell * (b - 1) / (ell + kappa) := by
  exact HeredityCostProofs.pump_gap (ell := ell) (kappa := kappa) (b := b) (hl := hl) (hk := hk)

/-- For fixed interconversion rate `ℓ > 0` and bath ratio `b > 0`,
`ℓ(b − 1)/(ℓ + χ) → 0` as the pump rate `χ → ∞`. Thus the supplied concentration
ratio tends to `b`. The paper's argument about dissipation uses additional flux information. -/
theorem pump_gap_tendsto {ell b : ℝ} :
    Tendsto (fun chi : ℝ => ell * (b - 1) / (ell + chi)) atTop (𝓝 0) := by
  exact HeredityCostProofs.pump_gap_tendsto (ell := ell) (b := b)

/-- **Forced takeover.** Cost lines `A_t + B_t τ` and `A_c + B_c τ` with `B_t < B_c`
cross at `τ* = (A_t − A_c)/(B_c − B_t)`. Beyond it the template is cheaper. -/
theorem forced_after {At Bt Ac Bc τ : ℝ} (hB : Bt < Bc)
    (hτ : (At - Ac) / (Bc - Bt) < τ) : At + Bt * τ < Ac + Bc * τ := by
  exact HeredityCostProofs.forced_after (At := At) (Bt := Bt) (Ac := Ac) (Bc := Bc) (τ := τ) (hB := hB) (hτ := hτ)

/-- **Reversal.** If `B_c < B_t`, composition is cheaper for all
`τ > (A_c − A_t)/(B_t − B_c)`. -/
theorem reversal_after {At Bt Ac Bc τ : ℝ} (hB : Bc < Bt)
    (hτ : (Ac - At) / (Bt - Bc) < τ) : Ac + Bc * τ < At + Bt * τ := by
  exact HeredityCostProofs.reversal_after (At := At) (Bt := Bt) (Ac := Ac) (Bc := Bc) (τ := τ) (hB := hB) (hτ := hτ)

/-- **Reversal length.** With positive `m ℓ_seq f log b`, the template slope
`m k ℓ_seq f log b` exceeds `M h` exactly when `k > M h/(m ℓ_seq f log b)`. -/
theorem reversal_length {M h m lseq f lnb k : ℝ} (hd : 0 < m * lseq * f * lnb) :
    M * h < m * k * lseq * f * lnb ↔ M * h / (m * lseq * f * lnb) < k := by
  exact HeredityCostProofs.reversal_length (M := M) (h := h) (m := m) (lseq := lseq) (f := f) (lnb := lnb) (k := k) (hd := hd)

/-- **40-site cost witness.** At `k = 40` and `ε = 10/91` (`s₀ = 8.1`),
the abort-and-restart model with conditional error probability `ε` at each reached site
costs more than 900 incorporations per faithful copy. -/
theorem abortion_witness_k40 : (900 : ℚ) < (((91 : ℚ) / 81) ^ 40 - 1) / (10 / 91) := by
  exact HeredityCostProofs.abortion_witness_k40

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
  exact HeredityCostProofs.specificity_reversal_k48

/-- **Witness.** `m = 17` fair-coin carriers fail `T = 1000` divisions at
`δ = 1/100`: `(1 − 2^{−16})^{1000} < 0.99`. -/
theorem fair_coin_m17_fails : ((1 : ℝ) - (1 / 2) ^ 16) ^ 1000 < 99 / 100 := by
  exact HeredityCostProofs.fair_coin_m17_fails

/-! ## Section 7. Laboratory formulas (Section 8 of the paper: Propositions 16 and 17) -/

/-- **Eigen's length.** A master of length `L` with selective advantage `σ > 0` and
error `ε ∈ (0, 1)` per site survives (`σ(1 − ε)^L ≥ 1`) exactly when
`L ≤ log σ/(−log(1 − ε))`. -/
theorem eigen_length {ε σ : ℝ} (L : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) :
    1 ≤ σ * (1 - ε) ^ L ↔ (L : ℝ) ≤ Real.log σ / (-Real.log (1 - ε)) := by
  exact HeredityCostProofs.eigen_length (ε := ε) (σ := σ) (L := L) (hε0 := hε0) (hε1 := hε1) (hσ := hσ)

/-- **Odds that selection requires.** For `σ > 1`, odds
`X = (1 − ε)/ε ≥ L/log σ` suffice for the master to survive, and survival forces
`X ≥ L/log σ − 1`. -/
theorem selection_odds_bracket {ε σ : ℝ} (L : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 1 < σ) :
    ((L : ℝ) / Real.log σ ≤ (1 - ε) / ε → 1 ≤ σ * (1 - ε) ^ L) ∧
      (1 ≤ σ * (1 - ε) ^ L → (L : ℝ) / Real.log σ - 1 ≤ (1 - ε) / ε) := by
  exact HeredityCostProofs.selection_odds_bracket (ε := ε) (σ := σ) (L := L) (hε0 := hε0) (hε1 := hε1) (hσ := hσ)

/-- **Four letters.** When a positive error probability `0 < ε ≤ 1` is shared equally by
three competitors, the finite odds against each competitor are `(1 − ε)/(ε/3)`,
three times the aggregate correct-to-error odds `(1 − ε)/ε`. -/
theorem per_competitor_odds (ε : ℝ) : (1 - ε) / (ε / 3) = 3 * ((1 - ε) / ε) := by
  exact HeredityCostProofs.per_competitor_odds (ε := ε)

/-- **Stoichiometric floor.** At steady state an active form is made at rate
`J_r` and lost by decay `k_d C` and by any other non-negative loss. If each reactivation uses at
least one fuel molecule (`J_r ≤ J_F`), then `J_F ≥ k_d C`. -/
theorem stoichiometric_floor {kd C Jr Jloss JF : ℝ} (hloss : 0 ≤ Jloss)
    (hss : Jr - kd * C - Jloss = 0) (hfuel : Jr ≤ JF) : kd * C ≤ JF := by
  exact HeredityCostProofs.stoichiometric_floor (kd := kd) (C := C) (Jr := Jr) (Jloss := Jloss) (JF := JF) (hloss := hloss) (hss := hss) (hfuel := hfuel)

/-- A fuel stock `F₀` spent at rate at least `k_d C > 0` lasts at most `F₀/(k_d C)`. -/
theorem batch_lifetime {kd C F0 τ : ℝ} (hrate : 0 < kd * C) (hbudget : kd * C * τ ≤ F0) :
    τ ≤ F0 / (kd * C) := by
  exact HeredityCostProofs.batch_lifetime (kd := kd) (C := C) (F0 := F0) (τ := τ) (hrate := hrate) (hbudget := hbudget)

end HeredityCost
