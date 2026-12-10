module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Analysis.SpecialFunctions.Exp

public section

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Analysis.Integration.Measure

theorem lintegral_exp_eq_inv_two_mul_of_map_eq_two_smul
    {N M' : Type*} [MeasurableSpace N] [MeasurableSpace M']
    (ν : Measure N) (μ : Measure M') (φ : N → M') (hφ : Measurable φ)
    {f : N → ℝ} {g : M' → ℝ}
    (hg : Measurable fun y => ENNReal.ofReal (Real.exp (-g y)))
    (hmap : Measure.map φ ν = (2 : ENNReal) • μ)
    (hgf : ∀ x, g (φ x) = f x) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-g y)) ∂μ =
      (2 : ENNReal)⁻¹ * ∫⁻ x, ENNReal.ofReal (Real.exp (-f x)) ∂ν := by
  have h2 : (2 : ENNReal) * (∫⁻ y, ENNReal.ofReal (Real.exp (-g y)) ∂μ)
      = ∫⁻ x, ENNReal.ofReal (Real.exp (-f x)) ∂ν := by
    calc (2 : ENNReal) * (∫⁻ y, ENNReal.ofReal (Real.exp (-g y)) ∂μ)
        = ∫⁻ y, ENNReal.ofReal (Real.exp (-g y)) ∂((2 : ENNReal) • μ) :=
          (lintegral_smul_measure (2 : ENNReal) _).symm
      _ = ∫⁻ y, ENNReal.ofReal (Real.exp (-g y)) ∂(Measure.map φ ν) := by rw [← hmap]
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-g (φ x))) ∂ν := lintegral_map hg hφ
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-f x)) ∂ν :=
          lintegral_congr (fun x => by rw [hgf x])
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (-g y)) ∂μ
      = 1 * (∫⁻ y, ENNReal.ofReal (Real.exp (-g y)) ∂μ) := (one_mul _).symm
    _ = ((2 : ENNReal)⁻¹ * 2) * (∫⁻ y, ENNReal.ofReal (Real.exp (-g y)) ∂μ) := by
          rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    _ = (2 : ENNReal)⁻¹ *
          ((2 : ENNReal) * (∫⁻ y, ENNReal.ofReal (Real.exp (-g y)) ∂μ)) := by
          rw [mul_assoc]
    _ = (2 : ENNReal)⁻¹ * ∫⁻ x, ENNReal.ofReal (Real.exp (-f x)) ∂ν := by rw [h2]

end DifferentialGeometry.Analysis.Integration.Measure
