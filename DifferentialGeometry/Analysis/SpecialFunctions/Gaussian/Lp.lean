module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.Lp

@[expose] public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace SpecialFunctions

open DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem baseHeat_pow_eq {p : ℝ} (x : V) :
    (baseHeat x) ^ p =
      ((baseHeatMass V)⁻¹) ^ p *
        Real.exp (-((4 : ℝ)⁻¹ * p) * ‖x‖ ^ 2) := by
  unfold baseHeat
  rw [Real.mul_rpow (inv_nonneg.mpr (baseHeatMass_pos (V := V)).le)
    (Real.exp_pos _).le]
  rw [← Real.exp_mul]
  congr 2
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem heatKernel_pow_eq {t p : ℝ} (ht : 0 < t) (x : V) :
    (heatKernel t x) ^ p =
      ((((heatScale t) ^ Module.finrank ℝ V)⁻¹) ^ p) *
        (baseHeat ((heatScale t)⁻¹ • x)) ^ p := by
  unfold heatKernel
  rw [Real.mul_rpow
    (inv_nonneg.mpr (pow_nonneg (heatScale_pos ht).le _))
    (show 0 ≤ baseHeat ((heatScale t)⁻¹ • x) from mul_nonneg (inv_nonneg.mpr (baseHeatMass_pos (V := V)).le) (Real.exp_pos _).le)]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem heatScale_factor {t p : ℝ} (ht : 0 < t) :
    ((((heatScale t) ^ Module.finrank ℝ V)⁻¹) ^ p) *
        (heatScale t) ^ Module.finrank ℝ V =
      t ^ ((Module.finrank ℝ V : ℝ) * (1 - p) / 2) := by
  unfold heatScale
  rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_neg_eq_inv_rpow]
  rw [← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
    ← Real.rpow_add ht]
  congr 1
  ring

theorem heatKernel_pow_integral {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ∫ x : V, (heatKernel t x) ^ p =
      t ^ ((Module.finrank ℝ V : ℝ) * (1 - p) / 2) *
        (((baseHeatMass V)⁻¹) ^ p *
          (Real.pi / ((4 : ℝ)⁻¹ * p)) ^ (Module.finrank ℝ V / 2 : ℝ)) := by
  have hbase : ∫ x : V, (baseHeat x) ^ p =
      ((baseHeatMass V)⁻¹) ^ p *
        (Real.pi / ((4 : ℝ)⁻¹ * p)) ^ (Module.finrank ℝ V / 2 : ℝ) := by
    simp_rw [baseHeat_pow_eq (V := V)]
    rw [integral_const_mul,
      GaussianFourier.integral_rexp_neg_mul_sq_norm
        (mul_pos (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹) hp)]
  simp_rw [heatKernel_pow_eq (V := V) ht]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V)
      (fun x : V => (baseHeat x) ^ p) (heatScale_pos ht).le,
    hbase]
  simp only [smul_eq_mul]
  calc
    ((((heatScale t) ^ Module.finrank ℝ V)⁻¹) ^ p) *
        ((heatScale t) ^ Module.finrank ℝ V *
          (((baseHeatMass V)⁻¹) ^ p *
            (Real.pi / ((4 : ℝ)⁻¹ * p)) ^ (Module.finrank ℝ V / 2 : ℝ))) =
      (((((heatScale t) ^ Module.finrank ℝ V)⁻¹) ^ p) *
        (heatScale t) ^ Module.finrank ℝ V) *
        (((baseHeatMass V)⁻¹) ^ p *
          (Real.pi / ((4 : ℝ)⁻¹ * p)) ^ (Module.finrank ℝ V / 2 : ℝ)) := by
      rw [mul_assoc]
    _ = _ := by rw [heatScale_factor (V := V) ht]

end SpecialFunctions
end Analysis
end DifferentialGeometry

end
