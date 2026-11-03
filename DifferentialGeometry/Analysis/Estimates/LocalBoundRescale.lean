module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Filter.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Filter
open scoped ENNReal
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem eventually_le_mul_of_ball_le
    {X : ℕ → Type*} {e : ∀ n, X n → X n → ℝ≥0∞} {f : ∀ n, X n → ℝ}
    {y : ∀ n, X n} {R R' : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (hR : ∀ n, 0 < R n) (hR' : ∀ n, 0 < R' n)
    (hle : ∀ᶠ n in atTop, R' n ≤ C * R n)
    (h : ∀ A, 0 < A → ∃ Q, 2 ≤ Q ∧ ∀ᶠ n in atTop, ∀ z,
      e n z (y n) < ENNReal.ofReal (A * Real.sqrt C / Real.sqrt (R' n)) →
        f n z ≤ Q * R' n) :
    ∀ A, 0 < A → ∃ Q, 2 ≤ Q ∧ ∀ᶠ n in atTop, ∀ z,
      e n z (y n) < ENNReal.ofReal (A / Real.sqrt (R n)) → f n z ≤ Q * R n := by
  intro A hA
  obtain ⟨Q, hQ, hev⟩ := h A hA
  refine ⟨max 2 (Q * C), le_max_left _ _, ?_⟩
  filter_upwards [hev, hle] with n hn hlen
  intro z hz
  have hsR : 0 < Real.sqrt (R n) := Real.sqrt_pos.mpr (hR n)
  have hsR' : 0 < Real.sqrt (R' n) := Real.sqrt_pos.mpr (hR' n)
  have hsq : Real.sqrt (R' n) ≤ Real.sqrt C * Real.sqrt (R n) := by
    rw [← Real.sqrt_mul hC.le]
    exact Real.sqrt_le_sqrt hlen
  have hrad : A / Real.sqrt (R n) ≤ A * Real.sqrt C / Real.sqrt (R' n) := by
    rw [div_le_div_iff₀ hsR hsR']
    calc A * Real.sqrt (R' n) ≤ A * (Real.sqrt C * Real.sqrt (R n)) :=
          mul_le_mul_of_nonneg_left hsq hA.le
      _ = A * Real.sqrt C * Real.sqrt (R n) := by ring
  have h1 := hn z (lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal hrad))
  have hQ0 : 0 ≤ Q := by linarith
  calc f n z ≤ Q * R' n := h1
    _ ≤ Q * (C * R n) := mul_le_mul_of_nonneg_left hlen hQ0
    _ = Q * C * R n := by ring
    _ ≤ max 2 (Q * C) * R n :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (hR n).le

end DifferentialGeometry.Analysis
