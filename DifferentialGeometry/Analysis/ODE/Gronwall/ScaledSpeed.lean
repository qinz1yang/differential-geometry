module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Analysis.ODE

theorem scaled_speed_gronwall_bound (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    {F F' : ℝ → ℝ} (L : ℝ)
    (hF : ∀ q ∈ Set.Icc 0 L, 0 ≤ F q)
    (hderiv : ∀ q ∈ Set.Icc 0 L, HasDerivAt F (F' q) q)
    (hbound : ∀ q ∈ Set.Icc 0 L,
      |F' q| ≤ 4 * A * q ^ 2 * Real.sqrt (F q) + 4 * (n : ℝ) ^ 2 * q * F q)
    (hL : L ≤ 1) :
    ∀ q ∈ Set.Icc 0 L,
      F q ≤ Real.exp ((1 + 2 * A + 4 * (n : ℝ) ^ 2) * q) * (F 0 + 1) := by
  by_cases hL0 : 0 ≤ L
  · let C : ℝ := 1 + 2 * A + 4 * (n : ℝ) ^ 2
    have hlinear (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) L) : |F' q| ≤ C * F q + C := by
      have hq1 : q ≤ 1 := hq.2.trans hL
      have hq2 : q ^ 2 ≤ 1 := by nlinarith only [hq.1, hq1]
      have hFq := hF q hq
      have hsqrt : 2 * Real.sqrt (F q) ≤ F q + 1 := by
        have hsquare := Real.sq_sqrt hFq
        nlinarith only [hsquare, sq_nonneg (Real.sqrt (F q) - 1)]
      have hgradScale := mul_le_mul_of_nonneg_right hq2
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA) (Real.sqrt_nonneg (F q)))
      have hricScale := mul_le_mul_of_nonneg_right hq1
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (n : ℝ))) hFq)
      have hYoung := mul_le_mul_of_nonneg_left hsqrt
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA)
      have hraw := hbound q hq
      dsimp only [C]
      nlinarith only [hraw, hgradScale, hricScale, hYoung, hFq, hA, sq_nonneg (n : ℝ)]
    have hcont : ContinuousOn (fun q : ℝ => F q + 1) (Set.Icc (0 : ℝ) L) := by
      intro q hq
      exact ((hderiv q hq).continuousAt.add continuousAt_const).continuousWithinAt
    have hderiv' : ∀ q ∈ Set.Ico (0 : ℝ) L,
        HasDerivWithinAt (fun r : ℝ => F r + 1) (F' q) (Set.Ici q) q := by
      intro q hq
      exact ((hderiv q ⟨hq.1, hq.2.le⟩).add_const 1).hasDerivWithinAt
    have hbound' : ∀ q ∈ Set.Ico (0 : ℝ) L, ‖F' q‖ ≤ C * ‖F q + 1‖ + 0 := by
      intro q hq
      have hqIcc : q ∈ Set.Icc (0 : ℝ) L := ⟨hq.1, hq.2.le⟩
      have hFn : 0 ≤ F q + 1 := by linarith [hF q hqIcc]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hFn, add_zero]
      calc
        |F' q| ≤ C * F q + C := hlinear q hqIcc
        _ = C * (F q + 1) := by ring
    have hmain := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun r : ℝ => F r + 1) (f' := F') (a := 0) (b := L)
      (δ := F 0 + 1) (K := C) (ε := 0) hcont hderiv'
      (by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hF 0 ⟨le_rfl, hL0⟩])])
      hbound'
    intro q hq
    have hq' := hmain q hq
    rw [gronwallBound_ε0, sub_zero] at hq'
    have hFn : 0 ≤ F q + 1 := by linarith [hF q hq]
    have hnorm : ‖F q + 1‖ = F q + 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hFn]
    rw [hnorm] at hq'
    dsimp only [C] at hq' ⊢
    calc
      F q ≤ (F 0 + 1) * Real.exp ((1 + 2 * A + 4 * (n : ℝ) ^ 2) * q) := by linarith
      _ = Real.exp ((1 + 2 * A + 4 * (n : ℝ) ^ 2) * q) * (F 0 + 1) := by ring
  · intro q hq
    exact absurd hq.1 (not_le.mpr (lt_of_le_of_lt hq.2 (not_le.mp hL0)))

end DifferentialGeometry.Analysis.ODE
