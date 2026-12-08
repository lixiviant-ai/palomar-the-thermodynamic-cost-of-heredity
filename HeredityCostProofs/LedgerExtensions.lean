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
public import HeredityCostProofs.CrossoverPhase
public import HeredityCostProofs.ProofreadingDuality

/-!
# Sections 1, 2, 5, 6 and 7 (continued). Ensemble ledger, network holding floor, budgets
and laboratory formulas

* **Ensemble ledger on a finite path law.** If every path satisfies the pathwise ledger, then
  `E W_F = E Σ + D(P_τ‖Π) - D(P_0‖Π)`, where `Σ` is the total entropy production: the medium
  part plus the change of stochastic system entropy.
* **Boundary term.** `D(P‖Π) ≥ -log Z` whenever the weights of the support sum to at most `Z`.
  The weights of level `n` of the compositional chain sum to `(2/p)^n`.
* **Network holding floor.** If interconversion maps the states that hold an `X` one-to-one onto
  the states that hold a `Y`, then the entropy production of the interconversion edges is at least
  `ℓ (E X - E Y) log (E X / E Y)`. Every other reversible edge adds a non-negative term.
* **Stoichiometric floor** for an irreversibly decaying active form, and the lifetime of a fuel
  batch.
* **Copy budget.** The mission necessity bound `M ≥ (log₂ (kT/L) - 1/k)/2`.
* **Neutral horizon.** Any odds `X` that meet the neutral requirement `X ≥ kT/L - 1` make the
  kinetic-tax work `log b · (X/s₀)^{1/(s₀-1)}` exceed every multiple of `log T` for large `T`.
* **Laboratory formulas.** Eigen's maximal length, the bracket for the odds that selection
  requires, and the per-competitor odds for four letters.
-/

@[expose] public section

namespace HeredityCostProofs

open Real Finset Filter

section Ensemble

variable {Γ S : Type*} [DecidableEq S]

/-- Marginal law of `e` under the path weights `Q` on the finite path set `G`. -/
noncomputable def marginal (G : Finset Γ) (Q : Γ → ℝ) (e : Γ → S) (x : S) : ℝ :=
  ∑ γ ∈ G.filter (fun γ => e γ = x), Q γ

/-- Relative entropy `D(P‖Π) = Σ P log (P/Π)` on a finite support `A`. -/
noncomputable def relEnt (A : Finset S) (P Pi : S → ℝ) : ℝ :=
  ∑ x ∈ A, P x * Real.log (P x / Pi x)

/-- Expectation of a function of an endpoint equals its average under the marginal. -/
theorem expect_marginal (G : Finset Γ) (Q : Γ → ℝ) (e : Γ → S) (f : S → ℝ) :
    ∑ γ ∈ G, Q γ * f (e γ) = ∑ x ∈ G.image e, marginal G Q e x * f x := by
  have h := Finset.sum_fiberwise_of_maps_to (s := G) (t := G.image e) (g := e)
    (fun γ hγ => Finset.mem_image_of_mem e hγ) (fun γ => Q γ * f (e γ))
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  rw [marginal, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro γ hγ
  rw [(Finset.mem_filter.mp hγ).2]

theorem marginal_pos (G : Finset Γ) (Q : Γ → ℝ) (e : Γ → S) (hQ : ∀ γ ∈ G, 0 < Q γ)
    {γ : Γ} (hγ : γ ∈ G) : 0 < marginal G Q e (e γ) := by
  unfold marginal
  apply Finset.sum_pos' (fun i hi => (hQ i (Finset.mem_filter.mp hi).1).le)
  exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, rfl⟩, hQ γ hγ⟩

/-- **Ensemble ledger on a finite path law.** Let paths `γ ∈ G` have positive weights `Q γ`,
start `x₀ γ`, end `x_τ γ`, fuel work `W γ` and medium entropy production `med γ`. Suppose every
path satisfies the pathwise ledger `med = W + log Π(x_τ) - log Π(x₀)`. Then the fuel work
equals the total entropy production (the medium part plus the change of stochastic system
entropy) plus `D(P_τ‖Π) - D(P₀‖Π)`. -/
theorem ensemble_ledger (G : Finset Γ) (Q : Γ → ℝ) (hQ : ∀ γ ∈ G, 0 < Q γ) (x0 xt : Γ → S)
    (Pi : S → ℝ) (hPi : ∀ x, 0 < Pi x) (W med : Γ → ℝ)
    (hpath : ∀ γ ∈ G, med γ = W γ + Real.log (Pi (xt γ)) - Real.log (Pi (x0 γ))) :
    ∑ γ ∈ G, Q γ * W γ =
      ∑ γ ∈ G, Q γ * (med γ + Real.log (marginal G Q x0 (x0 γ)) -
          Real.log (marginal G Q xt (xt γ))) +
        relEnt (G.image xt) (marginal G Q xt) Pi - relEnt (G.image x0) (marginal G Q x0) Pi := by
  have h0 := expect_marginal G Q x0 (fun x => Real.log (marginal G Q x0 x / Pi x))
  have h1 := expect_marginal G Q xt (fun x => Real.log (marginal G Q xt x / Pi x))
  unfold relEnt
  rw [← h0, ← h1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro γ hγ
  rw [hpath γ hγ, Real.log_div (marginal_pos G Q xt hQ hγ).ne' (hPi (xt γ)).ne',
    Real.log_div (marginal_pos G Q x0 hQ hγ).ne' (hPi (x0 γ)).ne']
  ring

omit [DecidableEq S] in
/-- **Boundary term.** For a probability law `P` on a finite support whose weights sum to at
most `Z`, `D(P‖Π) ≥ -log Z`. -/
theorem relEnt_ge_neg_log (A : Finset S) (P Pi : S → ℝ) (hP : ∀ x ∈ A, 0 < P x)
    (hPi : ∀ x ∈ A, 0 < Pi x) (hA : A.Nonempty) (hsum : ∑ x ∈ A, P x = 1) {Z : ℝ}
    (hZ : ∑ x ∈ A, Pi x ≤ Z) : -Real.log Z ≤ relEnt A P Pi := by
  have h := log_sum_inequality A P Pi hP hPi hA
  rw [hsum, one_mul] at h
  have hB : 0 < ∑ x ∈ A, Pi x := Finset.sum_pos hPi hA
  have hlog : Real.log (1 / ∑ x ∈ A, Pi x) = -Real.log (∑ x ∈ A, Pi x) := by
    rw [one_div, Real.log_inv]
  have hmono : Real.log (∑ x ∈ A, Pi x) ≤ Real.log Z := Real.log_le_log hB hZ
  unfold relEnt
  linarith

/-- For dilution `p > 0` and count `n ≥ 0`, the one-slot reference weights
`n! p^(−n)/(x! (n−x)!)` sum to `(2/p)^n` over `x + y = n`. The geometric normalizer
`Σ_n (2/p)^n` converges for `p > 2`. -/
theorem level_weight_sum (p : ℝ) (n : ℕ) :
    ∑ x ∈ Finset.range (n + 1),
        (n.factorial : ℝ) / ((x.factorial : ℝ) * ((n - x).factorial : ℝ)) * (p ^ n)⁻¹ =
      (2 / p) ^ n := by
  have hch : ∀ x ∈ Finset.range (n + 1),
      (n.factorial : ℝ) / ((x.factorial : ℝ) * ((n - x).factorial : ℝ)) = (n.choose x : ℝ) := by
    intro x hx
    rw [Nat.cast_choose ℝ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
  have hs : ∑ x ∈ Finset.range (n + 1), (n.choose x : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc ∑ x ∈ Finset.range (n + 1),
        (n.factorial : ℝ) / ((x.factorial : ℝ) * ((n - x).factorial : ℝ)) * (p ^ n)⁻¹
      = ∑ x ∈ Finset.range (n + 1), (n.choose x : ℝ) * (p ^ n)⁻¹ :=
        Finset.sum_congr rfl (fun x hx => by rw [hch x hx])
    _ = (∑ x ∈ Finset.range (n + 1), (n.choose x : ℝ)) * (p ^ n)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = (2 / p) ^ n := by rw [hs, div_pow, div_eq_mul_inv]

end Ensemble

section NetworkFloor

/-- Each reversible edge contributes a non-negative term `(a - b) log (a/b)`. -/
theorem edge_term_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * Real.log (a / b) := by
  rcases le_total b a with h | h
  · exact mul_nonneg (sub_nonneg.mpr h) (Real.log_nonneg ((one_le_div hb).mpr h))
  · have hl : Real.log (a / b) ≤ 0 := Real.log_nonpos (div_pos ha hb).le ((div_le_one hb).mpr h)
    nlinarith

/-- **Network holding floor.** Take a finite support `A` with positive probabilities `P`, counts
`X, Y` and an interconversion move `mv`. Suppose `mv` maps the states with `X ≥ 1` one-to-one
onto the states with `Y ≥ 1`. On the interconversion edge out of state `i` the forward flux is
`ℓ X_i P_i` and the reverse flux is `ℓ Y_{mv i} P_{mv i}`. Then the entropy production of these
edges is at least `ℓ (E X - E Y) log (E X / E Y)`. -/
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
  have ha : ∀ i ∈ A.filter (fun i => 1 ≤ X i), 0 < ℓ * (X i : ℝ) * P i := by
    intro i hi
    have hm := Finset.mem_filter.mp hi
    have hX : (1 : ℝ) ≤ X i := by exact_mod_cast hm.2
    exact mul_pos (mul_pos hℓ (by linarith)) (hP i hm.1)
  have hb : ∀ i ∈ A.filter (fun i => 1 ≤ X i), 0 < ℓ * (Y (mv i) : ℝ) * P (mv i) := by
    intro i hi
    have hm := Finset.mem_filter.mp (hmaps i hi)
    have hY : (1 : ℝ) ≤ Y (mv i) := by exact_mod_cast hm.2
    exact mul_pos (mul_pos hℓ (by linarith)) (hP (mv i) hm.1)
  have hfl := mirror_floor (A.filter (fun i => 1 ≤ X i)) (fun i => ℓ * (X i : ℝ) * P i)
    (fun i => ℓ * (Y (mv i) : ℝ) * P (mv i)) ha hb hne
  have hSa : ∑ i ∈ A.filter (fun i => 1 ≤ X i), ℓ * (X i : ℝ) * P i =
      ℓ * ∑ i ∈ A, (X i : ℝ) * P i := by
    rw [Finset.mul_sum, Finset.sum_filter_of_ne]
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · intro i _ hne0
      by_contra hlt
      have h0 : X i = 0 := by omega
      apply hne0
      rw [h0]
      simp
  have hSb : ∑ i ∈ A.filter (fun i => 1 ≤ X i), ℓ * (Y (mv i) : ℝ) * P (mv i) =
      ℓ * ∑ i ∈ A, (Y i : ℝ) * P i := by
    rw [Finset.sum_nbij mv hmaps hinj hsurj (g := fun j => ℓ * (Y j : ℝ) * P j)
      (fun _ _ => rfl)]
    rw [Finset.mul_sum, Finset.sum_filter_of_ne]
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · intro i _ hne0
      by_contra hlt
      have h0 : Y i = 0 := by omega
      apply hne0
      rw [h0]
      simp
  rw [hSa, hSb, mul_div_mul_left _ _ hℓ.ne'] at hfl
  have e : ℓ * ((∑ i ∈ A, (X i : ℝ) * P i) - ∑ i ∈ A, (Y i : ℝ) * P i) =
      ℓ * ∑ i ∈ A, (X i : ℝ) * P i - ℓ * ∑ i ∈ A, (Y i : ℝ) * P i := by ring
  rw [e]
  exact hfl

end NetworkFloor

section Budgets

/-- **Stoichiometric holding floor.** At steady state the active form is made at rate `J_r` and
lost by decay `k_d C` and by any other non-negative loss. If each reactivation consumes at least
one fuel molecule (`J_r ≤ J_F`), then `J_F ≥ k_d C`. -/
theorem stoichiometric_floor {kd C Jr Jloss JF : ℝ} (hloss : 0 ≤ Jloss)
    (hss : Jr - kd * C - Jloss = 0) (hfuel : Jr ≤ JF) : kd * C ≤ JF := by
  linarith

/-- A fuel stock `F₀` that pays at least `k_d C` per unit time lasts at most `F₀/(k_d C)`. -/
theorem batch_lifetime {kd C F0 τ : ℝ} (hrate : 0 < kd * C) (hbudget : kd * C * τ ≤ F0) :
    τ ≤ F0 / (kd * C) := by
  rw [le_div_iff₀ hrate]
  linarith

/-- **Necessary copy number.** For `k, T, L > 0`, assume the companion inequality
`k T 2^(−(2M + 1/k)) ≤ L`. Then `M ≥ (log₂(k T/L) − 1/k)/2`. With `L = −log(1 − δ)`
and the companion's risk range `0 < δ ≤ 1/2`, this is a necessary lower bound on
molecules per bit. Attainment at that copy number is a separate question. -/
theorem mission_copy_necessity {k T M L : ℝ} (hk : 0 < k) (hT : 0 < T) (hL : 0 < L)
    (h : k * T * (2 : ℝ) ^ (-(2 * M + 1 / k)) ≤ L) :
    (Real.logb 2 (k * T / L) - 1 / k) / 2 ≤ M := by
  have hkT : 0 < k * T := mul_pos hk hT
  have hpos : 0 < k * T * (2 : ℝ) ^ (-(2 * M + 1 / k)) := by positivity
  have hlog := Real.log_le_log hpos h
  rw [Real.log_mul hkT.ne' (by positivity), Real.log_rpow two_pos] at hlog
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, Real.log_div hkT.ne' hL.ne', div_le_iff₀ (two_pos : (0:ℝ) < 2),
    sub_le_iff_le_add, div_le_iff₀ hl2]
  nlinarith

end Budgets

section Horizon

/-- The neutral requirement `N ε ≤ L` gives odds `(1-ε)/ε ≥ N/L - 1`. -/
theorem neutral_odds_lower {ε L N : ℝ} (hε0 : 0 < ε) (hL : 0 < L) (h : N * ε ≤ L) :
    N / L - 1 ≤ (1 - ε) / ε := by
  have h1 : N / L ≤ 1 / ε := by
    rw [div_le_div_iff₀ hL hε0]
    linarith
  have h2 : (1 - ε) / ε = 1 / ε - 1 := by rw [sub_div, div_self hε0.ne']
  linarith

/-- **Neutral horizon.** Fix `k, L > 0`, `s₀ > 1`, `b > 1` and any `C`. For all large `T`,
every odds `X ≥ kT/L - 1` gives `C log T < log b · (X/s₀)^{1/(s₀-1)}`. -/
theorem neutral_template_work_dominates {k L s0 b C : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hs : 1 < s0) (hb : 1 < b) :
    ∀ᶠ T in atTop, ∀ X : ℝ, k * T / L - 1 ≤ X →
      C * Real.log T < Real.log b * (X / s0) ^ (1 / (s0 - 1)) := by
  have hγ : 0 < 1 / (s0 - 1) := by
    have : 0 < s0 - 1 := by linarith
    positivity
  have hs0 : 0 < s0 := by linarith
  have hc0 : 0 < k / (2 * L * s0) := by positivity
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hc' : 0 < Real.log b * (k / (2 * L * s0)) ^ (1 / (s0 - 1)) :=
    mul_pos hlb (Real.rpow_pos_of_pos hc0 _)
  filter_upwards [eventually_log_lt_rpow (C := C / (Real.log b * (k / (2 * L * s0)) ^
      (1 / (s0 - 1)))) hγ, eventually_ge_atTop (2 * L / k), eventually_gt_atTop (0 : ℝ)]
    with T hT hT2 hT0
  intro X hX
  have h2L : 2 * L ≤ k * T := by
    have h := mul_le_mul_of_nonneg_left hT2 hk.le
    have e : k * (2 * L / k) = 2 * L := by field_simp
    linarith
  have hhalf : 1 ≤ k * T / (2 * L) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsplit : k * T / L = 2 * (k * T / (2 * L)) := by
    field_simp
  have hcX : k / (2 * L * s0) * T ≤ X / s0 := by
    rw [le_div_iff₀ hs0]
    have e : k / (2 * L * s0) * T * s0 = k * T / (2 * L) := by
      field_simp
    linarith
  have hmono : (k / (2 * L * s0) * T) ^ (1 / (s0 - 1)) ≤ (X / s0) ^ (1 / (s0 - 1)) :=
    Real.rpow_le_rpow (by positivity) hcX hγ.le
  have hsplit2 : (k / (2 * L * s0) * T) ^ (1 / (s0 - 1)) =
      (k / (2 * L * s0)) ^ (1 / (s0 - 1)) * T ^ (1 / (s0 - 1)) :=
    Real.mul_rpow hc0.le hT0.le
  have hne : Real.log b * (k / (2 * L * s0)) ^ (1 / (s0 - 1)) ≠ 0 := hc'.ne'
  have e1 : Real.log b * (k / (2 * L * s0)) ^ (1 / (s0 - 1)) *
      (C / (Real.log b * (k / (2 * L * s0)) ^ (1 / (s0 - 1))) * Real.log T) =
        C * Real.log T := by
    field_simp
  have h3 := mul_lt_mul_of_pos_left hT hc'
  rw [e1] at h3
  have h4 : Real.log b * (k / (2 * L * s0)) ^ (1 / (s0 - 1)) * T ^ (1 / (s0 - 1)) ≤
      Real.log b * (X / s0) ^ (1 / (s0 - 1)) := by
    rw [mul_assoc, ← hsplit2]
    exact mul_le_mul_of_nonneg_left hmono hlb.le
  linarith

end Horizon

section Laboratory

/-- **Eigen's maximal length.** A master sequence of length `L` with selective advantage `σ`
and per-site error `ε` survives (`σ (1-ε)^L ≥ 1`) exactly when
`L ≤ log σ / (-log (1-ε))`. -/
theorem eigen_length {ε σ : ℝ} (L : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) :
    1 ≤ σ * (1 - ε) ^ L ↔ (L : ℝ) ≤ Real.log σ / (-Real.log (1 - ε)) := by
  have h1 : 0 < 1 - ε := by linarith
  have hl : Real.log (1 - ε) < 0 := Real.log_neg h1 (by linarith)
  have hpos : 0 < σ * (1 - ε) ^ L := by positivity
  rw [← Real.log_le_log_iff one_pos hpos, Real.log_one, Real.log_mul hσ.ne' (pow_pos h1 L).ne',
    Real.log_pow, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **Odds that selection requires.** With odds `X = (1-ε)/ε`, `X ≥ L/log σ` suffices for a
master of length `L` to survive, and survival forces `X ≥ L/log σ - 1`. -/
theorem selection_odds_bracket {ε σ : ℝ} (L : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 1 < σ) :
    ((L : ℝ) / Real.log σ ≤ (1 - ε) / ε → 1 ≤ σ * (1 - ε) ^ L) ∧
      (1 ≤ σ * (1 - ε) ^ L → (L : ℝ) / Real.log σ - 1 ≤ (1 - ε) / ε) := by
  have h1 : 0 < 1 - ε := by linarith
  have hneg : 0 < -Real.log (1 - ε) := by
    have := Real.log_neg h1 (by linarith); linarith
  have hlnσ : 0 < Real.log σ := Real.log_pos hσ
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  constructor
  · intro hX
    rw [eigen_length L hε0 hε1 (by linarith), le_div_iff₀ hneg]
    have hA : (L : ℝ) * ε ≤ (1 - ε) * Real.log σ := by
      rw [div_le_div_iff₀ hlnσ hε0] at hX
      linarith
    have hB : -Real.log (1 - ε) ≤ ε / (1 - ε) := by
      have h := Real.one_sub_inv_le_log_of_pos h1
      have e : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by
        rw [eq_div_iff h1.ne', sub_mul, inv_mul_cancel₀ h1.ne']
        ring
      linarith
    have hC : (L : ℝ) * (ε / (1 - ε)) ≤ Real.log σ := by
      rw [mul_div_assoc', div_le_iff₀ h1]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hB hL0]
  · intro h
    rw [eigen_length L hε0 hε1 (by linarith), le_div_iff₀ hneg] at h
    have hB : ε ≤ -Real.log (1 - ε) := by
      have := Real.log_le_sub_one_of_pos h1
      linarith
    have hA : (L : ℝ) * ε ≤ Real.log σ := by nlinarith [mul_le_mul_of_nonneg_left hB hL0]
    have h2 : (L : ℝ) / Real.log σ ≤ 1 / ε := by
      rw [div_le_div_iff₀ hlnσ hε0]
      linarith
    have h3 : (1 - ε) / ε = 1 / ε - 1 := by rw [sub_div, div_self hε0.ne']
    linarith

/-- **Four letters.** When a positive error probability `0 < ε ≤ 1` is shared equally by
three competitors, the finite odds against each competitor are `(1 − ε)/(ε/3)`,
three times the aggregate correct-to-error odds `(1 − ε)/ε`. -/
theorem per_competitor_odds (ε : ℝ) : (1 - ε) / (ε / 3) = 3 * ((1 - ε) / ε) := by
  ring

end Laboratory

end HeredityCostProofs
