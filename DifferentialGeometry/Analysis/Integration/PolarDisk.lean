module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import DifferentialGeometry.Analysis.Integration.Polar

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_ball_zero_eq_integral_circle
    {F : ℂ → E} {R : ℝ} (hF : IntegrableOn F (Metric.ball (0 : ℂ) R)) :
    (∫ z in Metric.ball (0 : ℂ) R, F z) =
      ∫ r in Ioo (0 : ℝ) R, r • ∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 r θ) := by
  let s : Set ℝ := Iio R ∩ Ioi 0
  have hs : MeasurableSet s := measurableSet_Iio.inter measurableSet_Ioi
  have hs0 : s ⊆ Ioi 0 := inter_subset_right
  have hset : {z : ℂ | ‖z‖ ∈ s} =ᵐ[volume] Metric.ball (0 : ℂ) R := by
    rw [ae_eq_set]
    constructor
    · apply measure_mono_null _ (measure_singleton (0 : ℂ))
      intro z hz
      have hmem := hz.1
      have hball : z ∈ Metric.ball (0 : ℂ) R := by
        simpa only [mem_Iio, Metric.mem_ball, dist_zero_right] using hmem.1
      exact (hz.2 hball).elim
    · apply measure_mono_null _ (measure_singleton (0 : ℂ))
      intro z hz
      by_cases hz0 : z = 0
      · exact hz0
      · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hlt : ‖z‖ < R := by
          simpa only [Metric.mem_ball, dist_zero_right] using hz.1
        exact (hz.2 ⟨hlt, hpos⟩).elim
  have hF' : IntegrableOn F {z : ℂ | ‖z‖ ∈ s} :=
    (integrableOn_congr_set_ae hset).mpr hF
  rw [← setIntegral_congr_set hset]
  rw [integral_radial_set_eq_integral_circle F hs hs0 hF']
  have hs_eq : s = Ioo (0 : ℝ) R := by
    ext r
    simp only [s, mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]
    tauto
  rw [hs_eq]

variable [CompleteSpace E]

theorem integral_unit_disk_eq_of_circle_integral
    {F : ℂ → E} (hF : IntegrableOn F (Metric.ball (0 : ℂ) 1))
    (n : ℕ) (c : E)
    (hcircle : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 r θ)) = r ^ n • c) :
    (∫ z in Metric.ball (0 : ℂ) 1, F z) = (1 / ((n : ℝ) + 2)) • c := by
  rw [integral_ball_zero_eq_integral_circle hF]
  have hradial : (∫ r in Ioo (0 : ℝ) 1, r • ∫ θ in Ioo (-Real.pi) Real.pi,
      F (circleMap 0 r θ)) = ∫ r in Ioo (0 : ℝ) 1, r ^ (n + 1) • c := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    change r • (∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 r θ)) = r ^ (n + 1) • c
    rw [hcircle r hr, smul_smul, pow_succ']
  rw [hradial, integral_smul_const]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp [integral_pow, Nat.cast_add, Nat.cast_one]
  ring

theorem integral_unit_disk_eq_of_complex_circle_integral
    {F : ℂ → ℂ} (hF : IntegrableOn F (Metric.ball (0 : ℂ) 1))
    (n : ℕ) (c : ℂ)
    (hcircle : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 r θ)) = c * (r : ℂ) ^ n) :
    (∫ z in Metric.ball (0 : ℂ) 1, F z) = c / ((n : ℂ) + 2) := by
  have hc : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 r θ)) = r ^ n • c := by
    intro r hr
    rw [hcircle r hr, Complex.real_smul, Complex.ofReal_pow, mul_comm]
  rw [integral_unit_disk_eq_of_circle_integral hF n c hc, Complex.real_smul]
  push_cast
  ring

end DifferentialGeometry.Analysis

end
