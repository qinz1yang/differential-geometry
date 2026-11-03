module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Derivatives.Cancellation

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

section TimeKernel

def heatScaleHalfInv (t : ℝ) : ℝ :=
  t ^ (-(1 : ℝ) / 2)

theorem heatScaleHalfInv_eq {t : ℝ} (ht : 0 < t) :
    heatScaleHalfInv t = (heatScale t)⁻¹ := by
  unfold heatScaleHalfInv heatScale
  rw [Real.sqrt_eq_rpow]
  convert Real.rpow_neg ht.le (1 / 2 : ℝ) using 1
  ring_nf

theorem scale12_intble {t : ℝ} :
    IntervalIntegrable (fun s : ℝ => heatScaleHalfInv (t - s)) volume 0 t := by
  have hpow : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 2)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have href := hpow.symm.comp_sub_left t
  simpa only [heatScaleHalfInv, sub_self, sub_zero] using href

theorem intervalIntegral_heatScaleHalfInv_comp_sub {t : ℝ} :
    ∫ s : ℝ in 0..t, heatScaleHalfInv (t - s) =
      2 * t ^ (1 / 2 : ℝ) := by
  unfold heatScaleHalfInv
  rw [intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => u ^ (-(1 : ℝ) / 2)) t]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by norm_num))]
  have hexp : -(1 : ℝ) / 2 + 1 = 1 / 2 := by ring
  rw [hexp, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  ring

theorem scale34_intble {t : ℝ} :
    IntervalIntegrable (fun s : ℝ => heatScaleThreeQuartersInv (t - s)) volume 0 t := by
  have hpow : IntervalIntegrable (fun u : ℝ => u ^ (-(3 : ℝ) / 4)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have href := hpow.symm.comp_sub_left t
  simpa only [heatScaleThreeQuartersInv, sub_self, sub_zero] using href

theorem intervalIntegral_heatScaleThreeQuartersInv_comp_sub {t : ℝ} :
    ∫ s : ℝ in 0..t, heatScaleThreeQuartersInv (t - s) =
      4 * t ^ (1 / 4 : ℝ) := by
  unfold heatScaleThreeQuartersInv
  rw [intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => u ^ (-(3 : ℝ) / 4)) t]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by norm_num))]
  have hexp : -(3 : ℝ) / 4 + 1 = 1 / 4 := by ring
  rw [hexp, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  ring

end TimeKernel

section Duhamel

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def d2DuhamelConst (v w : V) (K : ℝ≥0) : ℝ :=
  ‖v‖ * ‖w‖ * (K : ℝ) * heatC2Half V

def d2DuhamelMajor (v w : V) (K : ℝ≥0) (t s : ℝ) : ℝ :=
  d2DuhamelConst v w K * heatScaleThreeQuartersInv (t - s)

omit [Nontrivial V] in
theorem d2DuhamelMajor_intble {t : ℝ} (v w : V) (K : ℝ≥0) :
    IntervalIntegrable (d2DuhamelMajor v w K t) volume 0 t := by
  exact (scale34_intble).const_mul (d2DuhamelConst v w K)

omit [Nontrivial V] in
theorem d2DuhamelMajor_int {t : ℝ} (v w : V) (K : ℝ≥0) :
    ∫ s : ℝ in 0..t, d2DuhamelMajor v w K t s =
      d2DuhamelConst v w K * (4 * t ^ (1 / 4 : ℝ)) := by
  unfold d2DuhamelMajor
  rw [intervalIntegral.integral_const_mul, intervalIntegral_heatScaleThreeQuartersInv_comp_sub]

def heatD2Duhamel (t : ℝ) (v w : V) (f : ℝ → V → F) (x : V) : F :=
  ∫ s : ℝ in 0..t, heatD2Convolution (t - s) v w (f s) x

omit [Nontrivial V] [CompleteSpace F] in
theorem heatD2Duhamel_comm (t : ℝ) (v w : V) (f : ℝ → V → F) (x : V) :
    heatD2Duhamel t v w f x = heatD2Duhamel t w v f x := by
  unfold heatD2Duhamel
  apply intervalIntegral.integral_congr
  intro s _
  exact heatD2Convolution_comm (t - s) v w (f s) x

theorem heatD2Duhamel_int {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    (f : ℝ → V → F)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HolderWith K (1 / 2 : ℝ≥0) (f s))
    (v w x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : ℝ => heatD2Convolution (t - s) v w (f s) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t))) :
    IntervalIntegrable
      (fun s : ℝ => heatD2Convolution (t - s) v w (f s) x) volume 0 t := by
  apply (d2DuhamelMajor_intble v w K).mono_fun' hmeas
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (s := Set.uIoc (0 : ℝ) t) hne] with s hs hst
  rw [Set.uIoc_of_le ht.le] at hs
  have hstlt : s < t := lt_of_le_of_ne hs.2 hst
  rw [heatD2Convolution_eq_cancel (sub_pos.mpr hstlt) (hf s ⟨hs.1.le, hs.2⟩) v w x]
  refine (heatD2Cancel_norm (sub_pos.mpr hstlt)
    (hf s ⟨hs.1.le, hs.2⟩) v w x).trans_eq ?_
  unfold d2DuhamelMajor d2DuhamelConst
  ring

theorem heatD2Duhamel_norm {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    (f : ℝ → V → F)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HolderWith K (1 / 2 : ℝ≥0) (f s))
    (v w x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : ℝ => heatD2Convolution (t - s) v w (f s) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t))) :
    ‖heatD2Duhamel t v w f x‖ ≤
      d2DuhamelConst v w K * (4 * t ^ (1 / 4 : ℝ)) := by
  have hint := heatD2Duhamel_int ht f hf v w x hmeas
  unfold heatD2Duhamel
  calc
    ‖∫ s : ℝ in 0..t, heatD2Convolution (t - s) v w (f s) x‖
        ≤ ∫ s : ℝ in 0..t, ‖heatD2Convolution (t - s) v w (f s) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.le
    _ ≤ ∫ s : ℝ in 0..t, d2DuhamelMajor v w K t s := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le hint.norm
        (d2DuhamelMajor_intble v w K)
      intro s hs
      rw [heatD2Convolution_eq_cancel (sub_pos.mpr hs.2)
        (hf s ⟨hs.1.le, hs.2.le⟩) v w x]
      refine (heatD2Cancel_norm (sub_pos.mpr hs.2)
        (hf s ⟨hs.1.le, hs.2.le⟩) v w x).trans_eq ?_
      unfold d2DuhamelMajor d2DuhamelConst
      ring
    _ = d2DuhamelConst v w K * (4 * t ^ (1 / 4 : ℝ)) :=
      d2DuhamelMajor_int v w K

end Duhamel

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
