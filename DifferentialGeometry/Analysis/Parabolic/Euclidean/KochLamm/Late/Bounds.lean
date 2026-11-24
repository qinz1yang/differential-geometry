module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Late.Mass
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Late.Near

@[expose] public section

section LateScaleBody

noncomputable section

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def kochLammTermMassCore (t : ℝ) : ℝ :=
  ((t / 2) ^ (kochLammHeatExp V + 1) / (kochLammHeatExp V + 1)) *
    basePowMass V (kochLammQDual V)

def kochLammTermRoot (t : ℝ) : ℝ :=
  (kochLammTermMassCore (V := V) t) ^ (1 / kochLammQDual V)

def kochLammLate0C (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    : ℝ :=
  kochLammTermRoot (V := V) 1

omit [FiniteDimensional ℝ V] in
theorem kochLammTermCore_pos {t : ℝ} (ht : 0 < t) :
    0 < kochLammTermMassCore (V := V) t := by
  have ha : 0 < kochLammHeatExp V + 1 := by
    linarith [kochLammHeatExp_gt (V := V)]
  unfold kochLammTermMassCore
  exact mul_pos
    (div_pos (Real.rpow_pos_of_pos (half_pos ht) _) ha)
    (kochLammBasePow_pos (V := V) (kochLammQ_holder (V := V)).pos)

omit [FiniteDimensional ℝ V] in
theorem kochLammTermCore_scale {R : ℝ} (hR : 0 < R) :
    kochLammTermMassCore (V := V) (R ^ 2) =
      (kochLammLqScaleR (V := V) R) ^ kochLammQDual V *
        kochLammTermMassCore (V := V) 1 := by
  have hp : 0 < kochLammQDual V := (kochLammQ_holder (V := V)).pos
  have hexp :
      2 * (kochLammHeatExp V + 1) =
        (4 / (Module.finrank ℝ V + 4 : ℝ)) * kochLammQDual V := by
    have hdiv := kochLammTermScale_exp (V := V)
    have hmul : kochLammHeatExp V + 1 =
        (2 / (Module.finrank ℝ V + 4 : ℝ)) * kochLammQDual V :=
      (div_eq_iff hp.ne').mp hdiv
    rw [hmul]
    ring
  have hscalePow :
      (kochLammLqScaleR (V := V) R) ^ kochLammQDual V =
        R ^ ((4 / (Module.finrank ℝ V + 4 : ℝ)) * kochLammQDual V) := by
    simpa only [kochLammLqScaleR, kochLammDim] using
      (Real.rpow_mul hR.le
        (4 / (Module.finrank ℝ V + 4 : ℝ)) (kochLammQDual V)).symm
  have hpow :
      (R ^ 2 / 2) ^ (kochLammHeatExp V + 1) =
        (kochLammLqScaleR (V := V) R) ^ kochLammQDual V *
          ((1 : ℝ) / 2) ^ (kochLammHeatExp V + 1) := by
    rw [show R ^ 2 / 2 = R ^ 2 * ((1 : ℝ) / 2) by ring]
    rw [Real.mul_rpow (sq_nonneg R) (by positivity)]
    rw [← Real.rpow_natCast_mul hR.le 2 (kochLammHeatExp V + 1)]
    rw [hscalePow]
    norm_num only [Nat.cast_ofNat]
    rw [hexp]
  unfold kochLammTermMassCore
  rw [hpow]
  norm_num only [one_div, one_pow]
  ring

omit [FiniteDimensional ℝ V] in
theorem kochLammTermRoot_scale {R : ℝ} (hR : 0 < R) :
    kochLammTermRoot (V := V) (R ^ 2) =
      kochLammLate0C V * kochLammLqScaleR (V := V) R := by
  have hp : 0 < kochLammQDual V := (kochLammQ_holder (V := V)).pos
  have hs : 0 < kochLammLqScaleR (V := V) R :=
    Real.rpow_pos_of_pos hR _
  have hc : 0 < kochLammTermMassCore (V := V) 1 :=
    kochLammTermCore_pos (V := V) one_pos
  have hpinv : kochLammQDual V * (1 / kochLammQDual V) = 1 := by
    field_simp [hp.ne']
  unfold kochLammLate0C kochLammTermRoot
  rw [kochLammTermCore_scale (V := V) hR]
  rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) hc.le]
  rw [← Real.rpow_mul hs.le, hpinv, Real.rpow_one]
  ring

section Measured

variable [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem kochLammTermNorm_scale {R : ℝ} (hR : 0 < R) (x : V) :
    (kochLammTermPowMass (V := V) (R ^ 2) x) ^ (1 / kochLammQDual V) =
      kochLammLate0C V * kochLammLqScaleR (V := V) R := by
  rw [kochLammTermPowMass_eq (V := V) (sq_pos_of_pos hR) x]
  exact kochLammTermRoot_scale (V := V) hR

end Measured

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end

end LateScaleBody


noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

section Factor

variable {X F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F]

theorem realLpFactor_eq {μ : Measure X} {q : ℝ} (hq : 0 < q)
    {f : X → F} (hf : MemLp f (ENNReal.ofReal q) μ) :
    (∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q) =
      (eLpNorm f (ENNReal.ofReal q) μ).toReal := by
  have he := hf.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hq.le] at he
  have hInt : 0 ≤ ∫ x, ‖f x‖ ^ q ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hfac : 0 ≤ (∫ x, ‖f x‖ ^ q ∂μ) ^ q⁻¹ :=
    Real.rpow_nonneg hInt _
  apply_fun ENNReal.toReal at he
  rw [ENNReal.toReal_ofReal hfac] at he
  simpa only [one_div] using he.symm

end Factor

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem kochLammLateKernel_integral_rpow_le {R : ℝ} (hR : 0 < R) (x : V) :
    (∫ z in kochLammLateCylinder x R,
        ‖kochLammTermKernel (R ^ 2) x z‖ ^ kochLammQDual V
          ∂(kochLammVolume : Measure (ℝ × V))) ^ (1 / kochLammQDual V) ≤
      kochLammLate0C V * kochLammLqScaleR (V := V) R := by
  have hp : 0 < kochLammQDual V := (kochLammQ_holder (V := V)).pos
  have hi : Integrable
      (fun z : ℝ × V ↦ ‖kochLammTermKernel (R ^ 2) x z‖ ^ kochLammQDual V)
      (kochLammTermMeasure (V := V) (R ^ 2)) := by
    have hm :=
      (kochLammTermKernel_memLp (V := V) (t := R ^ 2) x).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp.le] using hm
  have hmono :
      (∫ z in kochLammLateCylinder x R,
          ‖kochLammTermKernel (R ^ 2) x z‖ ^ kochLammQDual V
            ∂(kochLammVolume : Measure (ℝ × V))) ≤
        kochLammTermPowMass (V := V) (R ^ 2) x := by
    unfold kochLammTermPowMass
    exact integral_mono_measure (kochLammLateMeasure_le (V := V) x R)
      (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hi
  calc
    (∫ z in kochLammLateCylinder x R,
        ‖kochLammTermKernel (R ^ 2) x z‖ ^ kochLammQDual V
          ∂(kochLammVolume : Measure (ℝ × V))) ^ (1 / kochLammQDual V) ≤
        (kochLammTermPowMass (V := V) (R ^ 2) x) ^ (1 / kochLammQDual V) := by
      exact Real.rpow_le_rpow
        (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _) hmono
        (by positivity)
    _ = kochLammLate0C V * kochLammLqScaleR (V := V) R :=
      kochLammTermNorm_scale (V := V) hR x

omit [Nontrivial V] [NormedSpace ℝ F] in
theorem kochLammLateSource_integral_rpow_le {T R : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) :
    (∫ z in kochLammLateCylinder x R, ‖f z‖ ^ kochLammQReal V
        ∂(kochLammVolume : Measure (ℝ × V))) ^ (1 / kochLammQReal V) ≤
      (kochLammLqScaleR (V := V) R)⁻¹ * (A_q : ℝ) := by
  let μ := (kochLammVolume : Measure (ℝ × V)).restrict (kochLammLateCylinder x R)
  have hq : 0 < kochLammQReal V := (kochLammQ_holder (V := V)).symm.pos
  have hf : MemLp f (ENNReal.ofReal (kochLammQReal V)) μ := by
    simpa only [kochLammQReal_ofReal] using
      (kochLammLateSource_memLp (V := V) h x hR hRT)
  have hfactor := realLpFactor_eq hq hf
  have hnorm := kochLammLateSource_norm (V := V) h x hR hRT
  have hs : 0 < kochLammLqScaleR (V := V) R :=
    Real.rpow_pos_of_pos hR _
  have hs0 : kochLammLqScale (V := V) R ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hs).ne'
  have htop :
      (kochLammLqScale (V := V) R)⁻¹ * (A_q : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hs0) ENNReal.coe_ne_top
  have hreal := ENNReal.toReal_mono htop hnorm
  rw [kochLammQReal_ofReal] at hfactor
  rw [hfactor]
  simpa only [kochLammLqScale, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hs.le, ENNReal.coe_toReal] using hreal

theorem kochLammLateNear_norm {T R : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) :
    ‖kochLammLateNear0 R f x‖ ≤ kochLammLate0C V * (A_q : ℝ) := by
  have hk := kochLammLateKernel_integral_rpow_le (V := V) hR x
  have hf := kochLammLateSource_integral_rpow_le (V := V) h x hR hRT
  have hh := kochLammLateNear_holder (V := V) h x hR hRT
  have hs : 0 < kochLammLqScaleR (V := V) R :=
    Real.rpow_pos_of_pos hR _
  have hc : 0 < kochLammLate0C V := by
    unfold kochLammLate0C kochLammTermRoot
    exact Real.rpow_pos_of_pos (kochLammTermCore_pos (V := V) one_pos) _
  calc
    ‖kochLammLateNear0 R f x‖ ≤
        (∫ z in kochLammLateCylinder x R,
            ‖kochLammTermKernel (R ^ 2) x z‖ ^ kochLammQDual V
              ∂(kochLammVolume : Measure (ℝ × V))) ^ (1 / kochLammQDual V) *
          (∫ z in kochLammLateCylinder x R, ‖f z‖ ^ kochLammQReal V
              ∂(kochLammVolume : Measure (ℝ × V))) ^ (1 / kochLammQReal V) := hh
    _ ≤ (kochLammLate0C V * kochLammLqScaleR (V := V) R) *
          ((kochLammLqScaleR (V := V) R)⁻¹ * (A_q : ℝ)) :=
      mul_le_mul hk hf
        (Real.rpow_nonneg
          (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
        (mul_nonneg hc.le hs.le)
    _ = kochLammLate0C V * (A_q : ℝ) := by
      calc
        (kochLammLate0C V * kochLammLqScaleR (V := V) R) *
              ((kochLammLqScaleR (V := V) R)⁻¹ * (A_q : ℝ)) =
            kochLammLate0C V *
              (kochLammLqScaleR (V := V) R *
                (kochLammLqScaleR (V := V) R)⁻¹) * (A_q : ℝ) := by ring
        _ = kochLammLate0C V * (A_q : ℝ) := by
          rw [mul_inv_cancel₀ hs.ne', mul_one]

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
