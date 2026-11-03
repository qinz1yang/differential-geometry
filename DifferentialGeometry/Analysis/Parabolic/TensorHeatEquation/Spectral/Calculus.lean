module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.Order.Star.Real
public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity
public import DifferentialGeometry.Analysis.Integration.L2.CompactSupport
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.LowerAllUpperIndices
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private noncomputable def tensorHeatPowerCoeffBoundCalc (k : ℕ) (t : ℝ) : ℝ :=
  (k / t : ℝ) ^ k * Real.exp (-(k : ℝ))

private lemma tensorHeatPowerCoeffBoundCalc_nonneg (k : ℕ) {t : ℝ}
    (ht : 0 < t) : 0 ≤ tensorHeatPowerCoeffBoundCalc k t := by
  unfold tensorHeatPowerCoeffBoundCalc
  exact mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) ht.le) k) (Real.exp_pos _).le

private lemma tensor_lambda_pow_mul_exp_le_calc
    (k : ℕ) {t : ℝ} (ht : 0 < t) {lam : ℝ} (hlam : 0 ≤ lam) :
    lam ^ k * Real.exp (-(lam * t)) ≤ tensorHeatPowerCoeffBoundCalc k t := by
  unfold tensorHeatPowerCoeffBoundCalc
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · subst hk0
    simp only [pow_zero, one_mul, Nat.cast_zero, neg_zero, Real.exp_zero,
      mul_one]
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hlam ht.le)
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have h_tk_pos : (0 : ℝ) < t / k := div_pos ht hk_real_pos
  have h_aux : lam * Real.exp (-((t / (k : ℝ)) * lam)) ≤
      (k / t : ℝ) * Real.exp (-1) := by
    let s : ℝ := (t / k : ℝ) * lam
    have hs_def : s = (t / k : ℝ) * lam := rfl
    have hs_bound : s * Real.exp (-s) ≤ Real.exp (-1) := by
      have h1 : s ≤ Real.exp (s - 1) := by
        simpa only [sub_add_cancel] using Real.add_one_le_exp (s - 1)
      have h_mul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-s)).le
      rwa [← Real.exp_add, show s - 1 + -s = -1 from by ring] at h_mul
    have h_kt : (k / t : ℝ) * (t / k) = 1 := by
      rw [div_mul_div_comm, mul_comm (k : ℝ) t,
        div_self (mul_ne_zero ht.ne' hk_real_pos.ne')]
    have h_lam_eq : lam = (k / t : ℝ) * s := by
      rw [hs_def, ← mul_assoc, h_kt, one_mul]
    have h_arg_eq : -((t / k : ℝ) * lam) = -s := by rw [hs_def]
    rw [h_arg_eq, h_lam_eq]
    calc (k / t : ℝ) * s * Real.exp (-s)
        = (k / t : ℝ) * (s * Real.exp (-s)) := by ring
      _ ≤ (k / t : ℝ) * Real.exp (-1) :=
            mul_le_mul_of_nonneg_left hs_bound (div_nonneg hk_real_pos.le ht.le)
  have h_lhs_nn : 0 ≤ lam * Real.exp (-((t / (k : ℝ)) * lam)) :=
    mul_nonneg hlam (Real.exp_pos _).le
  have h_pow_le : (lam * Real.exp (-((t / (k : ℝ)) * lam))) ^ k ≤
      ((k / t : ℝ) * Real.exp (-1)) ^ k :=
    pow_le_pow_left₀ h_lhs_nn h_aux k
  have h_lhs_eq : (lam * Real.exp (-((t / (k : ℝ)) * lam))) ^ k =
      lam ^ k * Real.exp (-(lam * t)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have h_arg : (k : ℝ) * -((t / (k : ℝ)) * lam) = -(lam * t) := by
      rw [mul_neg, ← mul_assoc, mul_div_cancel₀ t hk_real_pos.ne',
        mul_comm (t : ℝ) lam]
    rw [h_arg]
  have h_rhs_eq : ((k / t : ℝ) * Real.exp (-1)) ^ k =
      (k / t : ℝ) ^ k * Real.exp (-(k : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_neg, mul_one]
  rwa [h_lhs_eq, h_rhs_eq] at h_pow_le

private lemma tensor_exp_neg_taylor_bound
    (k : ℕ) {t : ℝ} (ht : 0 < t) {h : ℝ} (hh : |h| ≤ t / 2)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    |lam ^ k * (Real.exp (-(lam * (t + h))) - Real.exp (-(lam * t)) +
        lam * h * Real.exp (-(lam * t)))| ≤
      tensorHeatPowerCoeffBoundCalc (k + 2) (t / 2) * h ^ 2 := by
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
        tensorHeatPowerCoeffBoundCalc (k + 2) (t / 2) :=
    tensor_lambda_pow_mul_exp_le_calc (k + 2) h_t2_pos hlam
  exact mul_le_mul_of_nonneg_right h_final h_h_sq_nn

end TensorHeatEquation
end Parabolic
end Analysis
end DifferentialGeometry

end
