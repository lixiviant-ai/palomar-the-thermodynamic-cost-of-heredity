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
# Section 3 (continued). Fair-coin assortment of indivisible carriers

* Of the `2^m` fair-coin splits of `m` carriers, `2^m − 2` give each daughter a carrier.
* The success probability is `1 − 2^(1−m)`.
* Necessity over `T` divisions at risk `δ`: `T · 2^(1−m) ≤ −log(1−δ)`.
* Sufficiency (Bernoulli): `T · 2^(1−m) ≤ δ` implies survival with probability at least `1 − δ`.
-/

@[expose] public section

namespace HeredityCostProofs

open Real Finset

/-- Splits in which both sisters receive at least one carrier: all subsets except `∅` and `univ`. -/
theorem nontrivial_split_card (m : ℕ) (hm : 1 ≤ m) :
    (((Finset.univ : Finset (Finset (Fin m))).erase ∅).erase Finset.univ).card = 2 ^ m - 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hne : (Finset.univ : Finset (Fin m)) ≠ ∅ := Finset.univ_nonempty.ne_empty
  have h1 : (Finset.univ : Finset (Fin m)) ∈ (Finset.univ : Finset (Finset (Fin m))).erase ∅ :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  omega

/-- Fair-coin success probability `(2^m - 2)/2^m = 1 - 2^(1-m)` (written with `(1/2)^(m-1)`). -/
theorem fair_coin_success (m : ℕ) (hm : 1 ≤ m) :
    ((2:ℝ) ^ m - 2) / 2 ^ m = 1 - (1 / 2 : ℝ) ^ (m - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h2 : (2:ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [pow_succ, one_div_pow]
  field_simp

/-- Necessity: surviving `T` independent fair-coin divisions with probability `≥ 1-δ` forces
`T · y ≤ -log (1-δ)` where `y = 2^(1-m)` is the per-division failure probability. -/
theorem assortment_necessity {y δ : ℝ} (T : ℕ) (hy1 : y < 1) (hδ1 : δ < 1)
    (h : 1 - δ ≤ (1 - y) ^ T) : T * y ≤ -Real.log (1 - δ) := by
  have hpos : 0 < 1 - δ := by linarith
  have hlog := Real.log_le_log hpos h
  rw [Real.log_pow] at hlog
  have hl : Real.log (1 - y) ≤ -y := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - y by linarith); linarith
  have hT : (0:ℝ) ≤ T := Nat.cast_nonneg T
  nlinarith

/-- Necessity in carrier units: `T (1/2)^(m-1) ≤ c` with `c > 0` gives
`log (T/c) ≤ (m-1) log 2`. -/
theorem assortment_necessity_log {c : ℝ} (T : ℕ) (m : ℕ) (hT : 0 < T) (hc : 0 < c)
    (h : (T:ℝ) * (1 / 2 : ℝ) ^ (m - 1) ≤ c) :
    Real.log (T / c) ≤ ((m - 1 : ℕ) : ℝ) * Real.log 2 := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hp : (0:ℝ) < (1 / 2 : ℝ) ^ (m - 1) := pow_pos (by norm_num) _
  have hlog := Real.log_le_log (mul_pos hTpos hp) h
  rw [Real.log_mul hTpos.ne' hp.ne', Real.log_pow, one_div, Real.log_inv] at hlog
  rw [Real.log_div hTpos.ne' hc.ne']
  linarith

/-- Sufficiency (Bernoulli): `T y ≤ δ` with `0 ≤ y ≤ 1` gives survival `≥ 1 - δ`. -/
theorem assortment_sufficiency {y δ : ℝ} (T : ℕ) (hy1 : y ≤ 1)
    (h : T * y ≤ δ) : 1 - δ ≤ (1 - y) ^ T := by
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -y by linarith) T
  have : (1:ℝ) + T * -y = 1 - T * y := by ring
  rw [this, show (1:ℝ) + -y = 1 - y by ring] at hb
  linarith

end HeredityCostProofs
