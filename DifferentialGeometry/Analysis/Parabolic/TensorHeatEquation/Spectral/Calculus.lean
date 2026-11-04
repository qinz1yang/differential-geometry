module

public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Spectral.Bounds

@[expose] public section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.HeatEquation

lemma abs_pow_mul_exp_neg_sub_add_le_heatPowerCoeffBound_mul_sq
    (k : ℕ) {t : ℝ} (ht : 0 < t) {h : ℝ} (hh : |h| ≤ t / 2)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    |lam ^ k * (Real.exp (-(lam * (t + h))) - Real.exp (-(lam * t)) +
        lam * h * Real.exp (-(lam * t)))| ≤
      heatPowerCoeffBound (k + 2) (t / 2) * h ^ 2 := by
  have h_factor :
      Real.exp (-(lam * (t + h))) - Real.exp (-(lam * t)) +
          lam * h * Real.exp (-(lam * t)) =
        Real.exp (-(lam * t)) *
          (Real.exp (-(lam * h)) - 1 - (-(lam * h))) := by
    rw [show -(lam * (t + h)) = -(lam * t) + -(lam * h) from by ring,
      Real.exp_add]
    ring
  rw [h_factor]
  have h_taylor : ∀ s : ℝ, |Real.exp s - 1 - s| ≤ s ^ 2 * Real.exp |s| := by
    intro s
    have hc :=
      Complex.norm_exp_sub_sum_le_norm_mul_exp (s : ℂ) 2
    have h_sum : ∑ m ∈ Finset.range 2, (s : ℂ) ^ m / (m.factorial : ℂ) =
        1 + (s : ℂ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [h_sum] at hc
    have h_eq : Complex.exp (s : ℂ) - (1 + (s : ℂ)) =
        ((Real.exp s - 1 - s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]
      push_cast
      ring
    have h_lhs_norm : ‖((Real.exp s - 1 - s : ℝ) : ℂ)‖ =
        |Real.exp s - 1 - s| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h_rhs_norm : ‖(s : ℂ)‖ = |s| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h_eq, h_lhs_norm, h_rhs_norm] at hc
    simpa only [sq_abs] using hc
  have h_step1 := h_taylor (-(lam * h))
  rw [show (-(lam * h)) ^ 2 = (lam * h) ^ 2 from by ring, abs_neg, abs_mul,
    abs_of_nonneg hlam] at h_step1
  have h_exp_t_pos : 0 < Real.exp (-(lam * t)) := Real.exp_pos _
  rw [show lam ^ k * (Real.exp (-(lam * t)) *
      (Real.exp (-(lam * h)) - 1 - (-(lam * h)))) =
      Real.exp (-(lam * t)) *
      (lam ^ k * (Real.exp (-(lam * h)) - 1 - (-(lam * h)))) from by ring,
    abs_mul, abs_of_pos h_exp_t_pos, abs_mul,
    abs_of_nonneg (pow_nonneg hlam k)]
  have h_step2 :
      Real.exp (-(lam * t)) *
        (lam ^ k * |Real.exp (-(lam * h)) - 1 - (-(lam * h))|) ≤
      Real.exp (-(lam * t)) *
        (lam ^ k * ((lam * h) ^ 2 * Real.exp (lam * |h|))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h_step1 (pow_nonneg hlam k)) (Real.exp_pos _).le
  refine le_trans h_step2 ?_
  have h_t_minus_h_ge : t / 2 ≤ t - |h| := by linarith only [hh]
  have h_combine : Real.exp (-(lam * t)) *
      (lam ^ k * ((lam * h) ^ 2 * Real.exp (lam * |h|))) =
      lam ^ (k + 2) * h ^ 2 * Real.exp (-(lam * (t - |h|))) := by
    rw [show -(lam * (t - |h|)) = -(lam * t) + lam * |h| from by ring,
      Real.exp_add, show (lam * h) ^ 2 = lam ^ 2 * h ^ 2 from by ring, pow_add]
    ring
  rw [h_combine]
  have h_lam_pow_exp_le :
      lam ^ (k + 2) * Real.exp (-(lam * (t - |h|))) ≤
        lam ^ (k + 2) * Real.exp (-(lam * (t / 2))) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left h_t_minus_h_ge hlam)))
      (pow_nonneg hlam (k + 2))
  have h_h_sq_nn : 0 ≤ h ^ 2 := sq_nonneg _
  have h_step3 : lam ^ (k + 2) * h ^ 2 * Real.exp (-(lam * (t - |h|))) ≤
      lam ^ (k + 2) * Real.exp (-(lam * (t / 2))) * h ^ 2 := by
    rw [show lam ^ (k + 2) * h ^ 2 * Real.exp (-(lam * (t - |h|))) =
        lam ^ (k + 2) * Real.exp (-(lam * (t - |h|))) * h ^ 2 from by ring]
    exact mul_le_mul_of_nonneg_right h_lam_pow_exp_le h_h_sq_nn
  refine le_trans h_step3 ?_
  have h_t2_pos : 0 < t / 2 := half_pos ht
  have h_final :
      lam ^ (k + 2) * Real.exp (-(lam * (t / 2))) ≤
        heatPowerCoeffBound (k + 2) (t / 2) :=
    pow_mul_exp_neg_le_heatPowerCoeffBound (k + 2) h_t2_pos hlam
  exact mul_le_mul_of_nonneg_right h_final h_h_sq_nn

end DifferentialGeometry.Analysis.HeatEquation
