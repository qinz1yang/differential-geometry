module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Late.Kernel

@[expose] public section

section

noncomputable section

open MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {X F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem integral_holder {μ : Measure X} {p q : ℝ}
    (hpq : p.HolderConjugate q) (k : X → ℝ) (f : X → F)
    (hk : MemLp k (ENNReal.ofReal p) μ)
    (hf : MemLp f (ENNReal.ofReal q) μ) :
    ‖∫ y, k y • f y ∂μ‖ ≤
      (∫ y, ‖k y‖ ^ p ∂μ) ^ (1 / p) *
        (∫ y, ‖f y‖ ^ q ∂μ) ^ (1 / q) := by
  calc
    ‖∫ y, k y • f y ∂μ‖ ≤ ∫ y, ‖k y • f y‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = ∫ y, ‖k y‖ * ‖(fun z ↦ ‖f z‖) y‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [norm_smul, norm_norm]
    _ ≤ (∫ y, ‖k y‖ ^ p ∂μ) ^ (1 / p) *
        (∫ y, ‖(fun z ↦ ‖f z‖) y‖ ^ q ∂μ) ^ (1 / q) :=
      integral_mul_norm_le_Lp_mul_Lq hpq hk hf.norm
    _ = (∫ y, ‖k y‖ ^ p ∂μ) ^ (1 / p) *
        (∫ y, ‖f y‖ ^ q ∂μ) ^ (1 / q) := by
      simp only [norm_norm]

section HeatKernel

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem heatShift_memLp {t p : ℝ} (ht : 0 < t) (hp : 0 < p) (x : V) :
    MemLp (fun y : V ↦ heatKernel t (x - y)) (ENNReal.ofReal p)
      (volume : Measure V) := by
  have hcont : Continuous (fun y : V ↦ heatKernel t (x - y)) := by
    have hkcont : Continuous (heatKernel t : V → ℝ) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (heatKernel_hasFDeriv z).continuousAt
    exact hkcont.comp (continuous_const.sub continuous_id)
  apply (integrable_norm_rpow_iff hcont.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  have hpow : Integrable (fun y : V ↦ (heatKernel t (x - y)) ^ p) :=
    (heatKernelPow_mem (V := V) ht hp).comp_sub_left x
  simpa [ENNReal.toReal_ofReal hp.le,
    Real.norm_of_nonneg (heatKernel_nonneg ht _)] using hpow

omit [CompleteSpace F] in
theorem heatConvolution_holder {t p q : ℝ} (ht : 0 < t)
    (hpq : p.HolderConjugate q) (x : V) (f : V → F)
    (hf : MemLp f (ENNReal.ofReal q) (volume : Measure V)) :
    ‖∫ y : V, heatKernel t (x - y) • f y‖ ≤
      (t ^ ((Module.finrank ℝ V : ℝ) * (1 - p) / 2) *
          basePowMass V p) ^ (1 / p) *
        (∫ y : V, ‖f y‖ ^ q) ^ (1 / q) := by
  have h := integral_holder hpq (fun y : V ↦ heatKernel t (x - y)) f
    (heatShift_memLp (V := V) ht hpq.pos x) hf
  simp_rw [Real.norm_of_nonneg (heatKernel_nonneg ht _)] at h
  rw [heatPow_shift (V := V) ht hpq.pos x] at h
  exact h

end HeatKernel

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end

end

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [Nontrivial V] in
theorem kochLammLateMeasure_le (x : V) (R : ℝ) :
    (kochLammVolume : Measure (ℝ × V)).restrict (kochLammLateCylinder x R) ≤
      kochLammTermMeasure (V := V) (R ^ 2) := by
  unfold kochLammVolume kochLammLateCylinder kochLammTermMeasure
  rw [Measure.restrict_prod_eq_prod_univ]
  exact Measure.restrict_mono
    (Set.prod_mono (subset_refl _) (Set.subset_univ _)) le_rfl

omit [Nontrivial V] [NormedSpace ℝ F] [CompleteSpace F] in
theorem kochLammLateSource_memLp {T R : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) :
    MemLp f (kochLammQ V)
      ((kochLammVolume : Measure (ℝ × V)).restrict (kochLammLateCylinder x R)) := by
  have hb := h.late_lq x R hR hRT
  have hs0 : kochLammLqScale (V := V) R ≠ 0 :=
    (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos hR (4 / (kochLammDim V + 4)))).ne'
  have hmul : kochLammLqScale (V := V) R *
      eLpNorm f (kochLammQ V)
        ((kochLammVolume : Measure (ℝ × V)).restrict (kochLammLateCylinder x R)) < ∞ :=
    lt_of_le_of_lt hb ENNReal.coe_lt_top
  exact ENNReal.lt_top_of_mul_ne_top_right hmul.ne hs0

omit [Nontrivial V] [NormedSpace ℝ F] [CompleteSpace F] in
theorem kochLammLateSource_norm {T R : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) :
    eLpNorm f (kochLammQ V)
        ((kochLammVolume : Measure (ℝ × V)).restrict (kochLammLateCylinder x R)) ≤
      (kochLammLqScale (V := V) R)⁻¹ * (A_q : ℝ≥0∞) := by
  have hs0 : kochLammLqScale (V := V) R ≠ 0 :=
    (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos hR (4 / (kochLammDim V + 4)))).ne'
  have hsT : kochLammLqScale (V := V) R ≠ ∞ := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_le_iff_le_inv hs0 hsT).mp
    (h.late_lq x R hR hRT)

def kochLammLateNear0 (R : ℝ) (f : ℝ × V → F) (x : V) : F :=
  ∫ z in kochLammLateCylinder x R,
    kochLammTermKernel (R ^ 2) x z • f z ∂(kochLammVolume : Measure (ℝ × V))

omit [CompleteSpace F] in
theorem kochLammLateNear_holder {T R : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) :
    ‖kochLammLateNear0 R f x‖ ≤
      (∫ z in kochLammLateCylinder x R,
          ‖kochLammTermKernel (R ^ 2) x z‖ ^ kochLammQDual V
            ∂(kochLammVolume : Measure (ℝ × V))) ^ (1 / kochLammQDual V) *
        (∫ z in kochLammLateCylinder x R, ‖f z‖ ^ kochLammQReal V
            ∂(kochLammVolume : Measure (ℝ × V))) ^ (1 / kochLammQReal V) := by
  let μ := (kochLammVolume : Measure (ℝ × V)).restrict (kochLammLateCylinder x R)
  have hk : MemLp (kochLammTermKernel (R ^ 2) x)
      (ENNReal.ofReal (kochLammQDual V)) μ :=
    (kochLammTermKernel_memLp (V := V) (t := R ^ 2) x).mono_measure
      (kochLammLateMeasure_le (V := V) x R)
  have hf : MemLp f (ENNReal.ofReal (kochLammQReal V)) μ := by
    simpa only [kochLammQReal_ofReal] using
      (kochLammLateSource_memLp (V := V) h x hR hRT)
  simpa only [kochLammLateNear0, μ] using
    (integral_holder (kochLammQ_holder (V := V))
      (kochLammTermKernel (R ^ 2) x) f hk hf)

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
