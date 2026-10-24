import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.Lp
import DifferentialGeometry.Analysis.SpecialFunctions.Gaussian.Lp

noncomputable section

open MeasureTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def basePowMass (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : ℝ) : ℝ :=
  ((baseHeatMass V)⁻¹) ^ p *
    (Real.pi / ((4 : ℝ)⁻¹ * p)) ^ (Module.finrank ℝ V / 2 : ℝ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem baseHeat_pow {p : ℝ} (x : V) :
    (baseHeat x) ^ p =
      ((baseHeatMass V)⁻¹) ^ p *
        Real.exp (-((4 : ℝ)⁻¹ * p) * ‖x‖ ^ 2) := by
  unfold baseHeat
  rw [Real.mul_rpow (inv_nonneg.mpr (baseHeatMass_pos (V := V)).le)
    (Real.exp_pos _).le]
  rw [← Real.exp_mul]
  congr 2
  ring

theorem baseHeatPow_mem {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : V => (baseHeat x) ^ p) := by
  simp_rw [baseHeat_pow (V := V)]
  exact (gauss_integrable (V := V)
    (mul_pos (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹) hp)).const_mul _

omit [Nontrivial V] in
theorem baseHeatPow_int {p : ℝ} (hp : 0 < p) :
    ∫ x : V, (baseHeat x) ^ p = basePowMass V p := by
  simpa [basePowMass, heatKernel, heatScale] using
    DifferentialGeometry.Analysis.SpecialFunctions.heatKernel_pow_integral
      (V := V) (t := 1) (p := p) one_pos hp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem heatKernel_pow {t p : ℝ} (ht : 0 < t) (x : V) :
    (heatKernel t x) ^ p =
      ((((heatScale t) ^ Module.finrank ℝ V)⁻¹) ^ p) *
        (baseHeat ((heatScale t)⁻¹ • x)) ^ p := by
  unfold heatKernel
  rw [Real.mul_rpow
    (inv_nonneg.mpr (pow_nonneg (heatScale_pos ht).le _))
    (baseHeat_nonneg _)]

theorem heatKernelPow_mem {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    Integrable (fun x : V => (heatKernel t x) ^ p) := by
  simp_rw [heatKernel_pow (V := V) ht]
  exact ((baseHeatPow_mem (V := V) hp).comp_smul
    (inv_ne_zero (heatScale_pos ht).ne')).const_mul _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V] in
theorem heatPow_scale {t p : ℝ} (ht : 0 < t) :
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

omit [Nontrivial V] in
theorem heatKernelPow_int {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ∫ x : V, (heatKernel t x) ^ p =
      ((((heatScale t) ^ Module.finrank ℝ V)⁻¹) ^ p) *
        (heatScale t) ^ Module.finrank ℝ V * basePowMass V p := by
  calc
    ∫ x : V, (heatKernel t x) ^ p =
        t ^ ((Module.finrank ℝ V : ℝ) * (1 - p) / 2) * basePowMass V p := by
      simpa [basePowMass] using
        DifferentialGeometry.Analysis.SpecialFunctions.heatKernel_pow_integral
          (V := V) ht hp
    _ = ((((heatScale t) ^ Module.finrank ℝ V)⁻¹) ^ p) *
          (heatScale t) ^ Module.finrank ℝ V * basePowMass V p := by
      rw [← heatPow_scale (V := V) ht]

omit [Nontrivial V] in
theorem heatPow_int_eq {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ∫ x : V, (heatKernel t x) ^ p =
      t ^ ((Module.finrank ℝ V : ℝ) * (1 - p) / 2) * basePowMass V p := by
  simpa [basePowMass] using
    DifferentialGeometry.Analysis.SpecialFunctions.heatKernel_pow_integral
      (V := V) ht hp

omit [Nontrivial V] in
theorem heatPow_shift {t p : ℝ} (ht : 0 < t) (hp : 0 < p) (x : V) :
    ∫ y : V, (heatKernel t (x - y)) ^ p =
      t ^ ((Module.finrank ℝ V : ℝ) * (1 - p) / 2) * basePowMass V p := by
  rw [integral_sub_left_eq_self
    (fun y : V => (heatKernel t y) ^ p) (volume : Measure V) x]
  exact heatPow_int_eq (V := V) ht hp

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
