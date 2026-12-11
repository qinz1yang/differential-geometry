module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Lp
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Derivatives.Cancellation

@[expose] public section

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

theorem baseHeatPow_mem {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : V => (baseHeat x) ^ p) := by
  simp_rw [HeatKernel.baseHeat_pow_eq (V := V)]
  exact (gauss_integrable (V := V)
    (mul_pos (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹) hp)).const_mul _

omit [Nontrivial V] in
theorem baseHeatPow_int {p : ℝ} (hp : 0 < p) :
    ∫ x : V, (baseHeat x) ^ p = basePowMass V p := by
  simpa [basePowMass, heatKernel, heatScale] using
    DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.heatKernel_pow_integral
      (V := V) (t := 1) (p := p) one_pos hp

theorem heatKernelPow_mem {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    Integrable (fun x : V => (heatKernel t x) ^ p) := by
  simp_rw [HeatKernel.heatKernel_pow_eq (V := V) ht]
  exact ((baseHeatPow_mem (V := V) hp).comp_smul
    (inv_ne_zero (heatScale_pos ht).ne')).const_mul _

omit [Nontrivial V] in
theorem heatKernelPow_int {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ∫ x : V, (heatKernel t x) ^ p =
      ((((heatScale t) ^ Module.finrank ℝ V)⁻¹) ^ p) *
        (heatScale t) ^ Module.finrank ℝ V * basePowMass V p := by
  calc
    ∫ x : V, (heatKernel t x) ^ p =
        t ^ ((Module.finrank ℝ V : ℝ) * (1 - p) / 2) * basePowMass V p := by
      simpa [basePowMass] using
        DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.heatKernel_pow_integral
          (V := V) ht hp
    _ = ((((heatScale t) ^ Module.finrank ℝ V)⁻¹) ^ p) *
          (heatScale t) ^ Module.finrank ℝ V * basePowMass V p := by
      rw [← HeatKernel.heatScale_factor (V := V) ht]

omit [Nontrivial V] in
theorem heatPow_int_eq {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ∫ x : V, (heatKernel t x) ^ p =
      t ^ ((Module.finrank ℝ V : ℝ) * (1 - p) / 2) * basePowMass V p := by
  simpa [basePowMass] using
    DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.heatKernel_pow_integral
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

noncomputable section

open MeasureTheory Real
open scoped NNReal ENNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

section LinearPull

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def linPull (L : V ≃L[ℝ] V) (f : V → F) : V → F :=
  f ∘ L

def linHalfConst (L : V ≃L[ℝ] V) (K : ℝ≥0) : ℝ≥0 :=
  K * ‖(L : V →L[ℝ] V)‖₊ ^ (1 / 2 : ℝ)

omit [FiniteDimensional ℝ V]
  [MeasurableSpace V]
  [BorelSpace V]
  [Nontrivial V]
  [NormedSpace ℝ F]
  [CompleteSpace F] in
theorem linPull_holder (L : V ≃L[ℝ] V) {K : ℝ≥0} {f : V → F}
    (hf : HolderWith K (1 / 2 : ℝ≥0) f) :
    HolderWith (linHalfConst L K) (1 / 2 : ℝ≥0) (linPull L f) := by
  have hL : HolderWith ‖(L : V →L[ℝ] V)‖₊ 1 L :=
    L.lipschitzWith.holderWith
  simpa [linPull, linHalfConst] using hf.comp hL

def linD2Cancel (L : V ≃L[ℝ] V) (t : ℝ) (v w : V)
    (f : V → F) (x : V) : F :=
  heatD2Cancel t (L.symm v) (L.symm w) (linPull L f) (L.symm x)

omit [CompleteSpace F] in
theorem linD2Cancel_norm (L : V ≃L[ℝ] V) {t : ℝ} (ht : 0 < t)
    {K : ℝ≥0} {f : V → F} (hf : HolderWith K (1 / 2 : ℝ≥0) f)
    (v w x : V) :
    ‖linD2Cancel L t v w f x‖ ≤
      ‖L.symm v‖ * ‖L.symm w‖ * (linHalfConst L K : ℝ) *
        heatScaleThreeQuartersInv t * heatC2Half V := by
  unfold linD2Cancel
  exact heatD2Cancel_norm ht (linPull_holder L hf) (L.symm v) (L.symm w) (L.symm x)

omit [CompleteSpace F] in
theorem linD2Cancel_op (L : V ≃L[ℝ] V) {t : ℝ} (ht : 0 < t)
    {K : ℝ≥0} {f : V → F} (hf : HolderWith K (1 / 2 : ℝ≥0) f)
    (v w x : V) :
    ‖linD2Cancel L t v w f x‖ ≤
      (‖(L.symm : V →L[ℝ] V)‖ * ‖v‖) *
        (‖(L.symm : V →L[ℝ] V)‖ * ‖w‖) *
        (linHalfConst L K : ℝ) * heatScaleThreeQuartersInv t * heatC2Half V := by
  refine (linD2Cancel_norm L ht hf v w x).trans ?_
  have hv : ‖L.symm v‖ ≤ ‖(L.symm : V →L[ℝ] V)‖ * ‖v‖ :=
    (L.symm : V →L[ℝ] V).le_opNorm v
  have hw : ‖L.symm w‖ ≤ ‖(L.symm : V →L[ℝ] V)‖ * ‖w‖ :=
    (L.symm : V →L[ℝ] V).le_opNorm w
  have hvw : ‖L.symm v‖ * ‖L.symm w‖ ≤
      (‖(L.symm : V →L[ℝ] V)‖ * ‖v‖) *
        (‖(L.symm : V →L[ℝ] V)‖ * ‖w‖) :=
    mul_le_mul hv hw (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hs : 0 ≤ heatScaleThreeQuartersInv t := by
    unfold heatScaleThreeQuartersInv
    exact (Real.rpow_pos_of_pos ht _).le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hvw (NNReal.coe_nonneg _)) hs)
    (heatC2Half_nonneg (V := V))

end LinearPull

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry
