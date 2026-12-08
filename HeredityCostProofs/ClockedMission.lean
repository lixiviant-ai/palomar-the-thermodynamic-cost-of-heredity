module

public import HeredityCostProofs.LedgerExtensions
import HeredityCostProofs.ReversibleCopolymer
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic

/-! # A fuel-budgeted neutral mission

Uniformization represents a stopped reaction chain by an independent Poisson clock and
a discrete jump kernel with idle ticks. Each tick can consume at most one fuel molecule.
Both sisters are inspected at each division and one prescribed sister is followed.
The fixed-time, one-cycle return estimate is the external input from the companion paper.
-/

@[expose] public section

namespace HeredityCostProofs

open Real Finset Filter Topology

/-- A uniformization rate for all nonterminal states below the division threshold
2kM in the shared-volume chain. The two directions of each interconversion, both
autocatalytic birth/loss pairs, and the pair input/loss reaction are included. -/
theorem shared_clock_rate (k M : ℕ) (n D b ℓ h : ℝ) (x y : Fin k → ℝ)
    (hk : 0 < k) (hM : 0 < M) (hn : 0 < n) (hD : 0 < D)
    (hb : 0 ≤ b) (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (htot : ∑ i, (x i + y i) = n) (hstop : n ≤ 2 * k * M) :
    (b + ℓ) * n + D / n * (∑ i, (x i * (x i - 1) + y i * (y i - 1) + h * x i * y i)) +
      k * h * (n + 1) / D ≤
      (2 * k * (b + ℓ + (1 + h) * D) + 3 * (k : ℝ) ^ 2 * h / D) * M := by
  have hxy (i : Fin k) : x i + y i ≤ n := by
    rw [← htot]
    exact Finset.single_le_sum (fun j _ => add_nonneg (hx j) (hy j)) (Finset.mem_univ i)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin k) _ => show
      x i * (x i - 1) + y i * (y i - 1) + h * x i * y i ≤
        ((1 + h) * n) * (x i + y i) by
    have hxi : x i ≤ n := by linarith [hxy i, hy i]
    have hyi : y i ≤ n := by linarith [hxy i, hx i]
    nlinarith [mul_nonneg (hx i) (sub_nonneg.mpr hxi),
      mul_nonneg (hy i) (sub_nonneg.mpr hyi),
      mul_nonneg (mul_nonneg hh (hx i)) (sub_nonneg.mpr hyi),
      mul_nonneg (mul_nonneg hh hn.le) (hy i), hx i, hy i])
  rw [← Finset.mul_sum, htot] at hs
  have hz := mul_le_mul_of_nonneg_left hs (div_nonneg hD.le hn.le)
  have hid : D / n * ((1 + h) * n * n) = (1 + h) * D * n := by field_simp
  rw [hid] at hz
  have hkM : (1 : ℝ) ≤ k * (M : ℝ) := by exact_mod_cast (Nat.mul_pos hk hM)
  have hbirth := mul_le_mul_of_nonneg_left hstop
    (show 0 ≤ b + ℓ + (1 + h) * D by positivity)
  have hpair := mul_le_mul_of_nonneg_left (show n + 1 ≤ 3 * (k : ℝ) * M by linarith)
    (show 0 ≤ (k : ℝ) * h / D by positivity)
  simp only [div_eq_mul_inv] at hz hpair ⊢
  linear_combination hz + hbirth + hpair

/-- Probability of exactly `n` proposals in a fixed time window of Poisson mean `a`. -/
noncomputable def tickMass (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-a) * a ^ n / n.factorial

/-- Probability of completing all inspections, with missing row mass counted as failure. -/
noncomputable def missionSurvival {S : Type*} [Fintype S] (K : S → S → ℝ) (T : ℕ) : S → ℝ :=
  Nat.rec (motive := fun _ => S → ℝ) (fun _ => 1)
    (fun _ previous x => ∑ y, K x y * previous y) T

private theorem poisson_mass_mean {a : ℝ} (ha : 0 ≤ a) :
    HasSum (tickMass a) 1 ∧ HasSum (fun n : ℕ => tickMass a n * n) a := by
  have mass : HasSum (tickMass a) 1 :=
    ProbabilityTheory.hasSum_one_poissonMeasure ⟨a, ha⟩
  refine ⟨mass, ?_⟩
  have shift : HasSum (fun n : ℕ => tickMass a (n + 1) * ↑(n + 1)) a := by
    convert mass.mul_left a using 1
    · funext n
      simp only [tickMass, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp
    · ring
  apply (hasSum_nat_add_iff' 1).mp
  simpa using shift

/-- With non-increasing failure after n ticks, a cutoff at twice the mean retains
a one-cycle failure bound within a factor of two. -/
theorem tick_cutoff_failure (f : ℕ → ℝ) (a d : ℝ) (N : ℕ)
    (ha : 0 ≤ a) (hN : 2 * a ≤ N + 1) (hf : ∀ n, 0 ≤ f n) (hm : Antitone f)
    (havg : HasSum (fun n => tickMass a n * f n) d) : f N ≤ 2 * d := by
  obtain ⟨hp, he⟩ := poisson_mass_mean ha
  have hpt (n : ℕ) : tickMass a n * (((N : ℝ) + 1) * f N) ≤
      ((N : ℝ) + 1) * (tickMass a n * f n) + f N * (tickMass a n * n) := by
    have hn : 0 ≤ tickMass a n := by unfold tickMass; positivity
    have base : ((N : ℝ) + 1) * f N ≤ ((N : ℝ) + 1) * f n + f N * n := by
      rcases le_or_gt n N with h | h
      · nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) + 1 by positivity) (sub_nonneg.mpr (hm h)),
          mul_nonneg (hf N) (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
      · have h' : (N : ℝ) + 1 ≤ n := by exact_mod_cast h
        nlinarith [mul_nonneg (hf N) (sub_nonneg.mpr h'),
          mul_nonneg (show 0 ≤ (N : ℝ) + 1 by positivity) (hf n)]
    linarith only [mul_le_mul_of_nonneg_left base hn]
  have h := hasSum_le hpt (hp.mul_right (((N : ℝ) + 1) * f N))
    ((havg.mul_left ((N : ℝ) + 1)).add (he.mul_left (f N)))
  by_contra! bad
  nlinarith [mul_nonneg (sub_nonneg.mpr hN) (hf N),
    mul_pos (show 0 < (N : ℝ) + 1 by positivity) (sub_pos.mpr bad)]

private theorem survival_union {S : Type*} [Fintype S] (K : S → S → ℝ) (e : ℝ)
    (he : 0 ≤ e) (hK : ∀ x y, 0 ≤ K x y)
    (hlo : ∀ x, 1 - e ≤ ∑ y, K x y) (hhi : ∀ x, ∑ y, K x y ≤ 1) (T : ℕ) :
    ∀ x, 1 - (T : ℝ) * e ≤ missionSurvival K T x := by
  induction T with
  | zero => simp [missionSurvival]
  | succ t ih =>
    intro x
    have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
      mul_le_mul_of_nonneg_left (ih y) (hK x y))
    rw [← Finset.sum_mul] at h
    change 1 - ((t + 1 : ℕ) : ℝ) * e ≤ ∑ y, K x y * missionSurvival K t y
    rw [Nat.cast_succ]
    nlinarith [hlo x, mul_nonneg (sub_nonneg.mpr (hhi x))
      (mul_nonneg (Nat.cast_nonneg t : 0 ≤ (t : ℝ)) he)]

/-- The work in kBT per bit per scheduled division of any padded T by N tick trace,
including its failed prefix, priced in net fuel at the common bath ratio. -/
theorem tick_trace_work (T N k : ℕ) (b : ℝ) (hT : 0 < T) (hk : 0 < k) (hb : 1 < b)
    (fuel : Fin T → Fin N → ℝ) (hcharge : ∀ t j, fuel t j ≤ 1) :
    (∑ t, ∑ j, fuel t j) * Real.log b / (k * T) ≤ N * Real.log b / k := by
  have h : (∑ t, ∑ j, fuel t j) ≤ (T : ℝ) * N := by
    calc
      _ ≤ ∑ t : Fin T, ∑ _j : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ => hcharge t j
      _ = _ := by simp
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  rw [div_le_div_iff₀ (mul_pos hk' hT') hk']
  nlinarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.log_pos hb).le) hk'.le]

/-- Fix a prepared copy number and stop each inspected division after N proposal ticks.
The input is a fixed-time one-cycle estimate; the conclusion concerns the actual
T-fold kernel of the cutoff policy. -/
theorem clocked_mission_budget {S : Type*} [Fintype S] (q : S → ℕ → S → ℝ)
    (a e δ : ℝ) (N T : ℕ) (ha : 0 ≤ a) (he : 0 ≤ e) (hN : 2 * a ≤ (N : ℝ) + 1)
    (hq : ∀ x n y, 0 ≤ q x n y) (hsub : ∀ x n, ∑ y, q x n y ≤ 1)
    (hmono : ∀ x, Monotone (fun n => ∑ y, q x n y))
    (hwindow : ∀ x, ∃ d ≤ e, HasSum (fun n => tickMass a n * (1 - ∑ y, q x n y)) d)
    (hbudget : (T : ℝ) * (2 * e) ≤ δ) (x : S) :
    1 - δ ≤ missionSurvival (fun u v => q u N v) T x := by
  have row (u : S) : 1 - 2 * e ≤ ∑ y, q u N y := by
    obtain ⟨d, hd, havg⟩ := hwindow u
    have h := tick_cutoff_failure (fun n => 1 - ∑ y, q u n y) a d N ha hN
      (fun n => sub_nonneg.mpr (hsub u n))
      (fun i j hij => sub_le_sub_left (hmono u hij) 1) havg
    linarith
  exact le_trans (by linarith) (survival_union _ (2 * e) (by positivity)
    (fun u v => hq u N v) row (fun u => hsub u N) T x)

/-- If each paid attempt supplies at most S correct retained units in expectation,
a mission delivering all scheduled bits with probability at least 1-δ must
pay for at least (1-δ)/S attempts per scheduled bit. -/
theorem discard_mission_price {s G S b δ u : ℝ} (hs : 1 < s) (hG : 0 < G)
    (hS : 0 < S) (hb : 1 < b) (hδ : δ ≤ 1)
    (hgain : Real.log G ≤ (s - 1) * (-Real.log S))
    (hyield : 1 - δ ≤ S * u) :
    (1 - δ) * (Real.log b * G ^ (1 / (s - 1))) ≤ u * Real.log b := by
  have hlog := proofreading_cost_floor hs hgain
  have hr : G ^ (1 / (s - 1)) ≤ 1 / S := by
    rw [Real.rpow_def_of_pos hG, ← Real.exp_log (show 0 < 1 / S by positivity)]
    apply Real.exp_le_exp.mpr
    simpa only [one_div, div_eq_mul_inv, one_mul] using hlog
  have hu : (1 - δ) * (1 / S) ≤ u := by
    rw [mul_one_div, div_le_iff₀ hS]
    linarith
  have ht := (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hδ)).trans hu
  nlinarith [mul_le_mul_of_nonneg_right ht (Real.log_pos hb).le]

/-- At fixed k, risk, bath and specificity, a finite tick budget delivers both
the compositional reliability target and a strict shared-unit price comparison.
The only stochastic return input is a fixed-time one-division estimate for every
prepared newborn at each sufficiently large copy number. -/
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
  let D : ℝ := 2 / c
  let w : ℝ := (B : ℝ) * Real.log b / k
  let C : ℝ := w * ((M₀ : ℝ) + 1 + D)
  let L := -Real.log (1 - δ)
  have hL : 0 < L := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd1 : 0 < 1 - δ := by linarith
  have hw : 0 ≤ w := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hb).le) hk'.le
  have hD : 0 < D := by dsimp [D]; positivity
  have castlim : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  refine ⟨C, ?_⟩
  filter_upwards [castlim.eventually (neutral_template_work_dominates (C := C / (1 - δ))
      hk' hL hs hb), castlim.eventually (eventually_ge_atTop (Real.exp 1)),
      castlim.eventually (eventually_ge_atTop (2 * A / δ))] with T dom hl ht
  have hT : 0 < (T : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hl
  have hlog : 1 ≤ Real.log T := by
    simpa using Real.log_le_log (Real.exp_pos _) hl
  let M := M₀ + ⌈D * Real.log T⌉₊
  have hm : M₀ ≤ M := Nat.le_add_right _ _
  have hlow : D * Real.log T ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [Nat.le_ceil (D * Real.log T), Nat.cast_nonneg M₀ (α := ℝ)]
  have hhigh : (M : ℝ) ≤ ((M₀ : ℝ) + 1 + D) * Real.log T := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ D * Real.log T by positivity)
    dsimp [M]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (M₀ : ℝ) + 1 by positivity) (sub_nonneg.mpr hlog)]
  have hscale : c * (D * Real.log T) = 2 * Real.log T := by
    dsimp [D]; field_simp
  have hexp : Real.exp (-c * M) ≤ ((T : ℝ) * T)⁻¹ := by
    calc
      _ ≤ Real.exp (-(Real.log T + Real.log T)) := Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_left hlow hc.le])
      _ = _ := by rw [Real.exp_neg, Real.exp_add, Real.exp_log hT]
  have hbudget : (T : ℝ) * (2 * (A * Real.exp (-c * M))) ≤ δ := by
    have hmul := mul_le_mul_of_nonneg_left hexp (show 0 ≤ (T : ℝ) * (2 * A) by positivity)
    have hid : (T : ℝ) * (2 * A) * ((T : ℝ) * T)⁻¹ = 2 * A / T := by field_simp
    have hdiv : 2 * A / T ≤ δ := (div_le_iff₀ hT).mpr (by
      linarith [(div_le_iff₀ hd).mp ht])
    linarith
  have hcut : 2 * (a * (M : ℝ)) ≤ ((B * M : ℕ) : ℝ) + 1 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg M : 0 ≤ (M : ℝ))]
  have price : ((B * M : ℕ) : ℝ) * Real.log b / k ≤ C * Real.log T := by
    dsimp [C,w]
    push_cast
    convert mul_le_mul_of_nonneg_left hhigh hw using 1 <;> dsimp [w] <;> ring
  refine ⟨M, hm, prepared M hm, ?_, price, ?_⟩
  · exact clocked_mission_budget (q M) _ _ δ (B*M) T (by positivity) (by positivity)
      hcut (hq M) (hsub M) (hmono M) (hwindow M hm) hbudget
  · intro ε Skeep u he he' hS hrel hgain hyield
    have hneed := neutral_odds_required (k*T) he' hd' hrel
    push_cast at hneed
    have hX := neutral_odds_lower he hL hneed
    have hsep := dom ((1-ε)/ε) hX
    have hmul := mul_lt_mul_of_pos_left hsep hd1
    have hid : (1-δ) * (C / (1-δ) * Real.log T) = C * Real.log T := by field_simp
    rw [hid] at hmul
    exact (price.trans_lt hmul).trans_le (discard_mission_price hs
      (div_pos (div_pos (by linarith) he) (by linarith)) hS hb hd'.le hgain hyield)

end HeredityCostProofs
