import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.MeanValue
import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous
import DifferentialGeometry.Analysis.Sobolev.Interval.Anchor

section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem lipschitz_circle_parameter :
    LipschitzWith ⟨2 * Real.pi, by positivity⟩
      (fun t : ℝ => circleMap 0 1 (2 * Real.pi * t - Real.pi)) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => circleMap 0 1 (2 * Real.pi * t - Real.pi))
      ((2 * Real.pi) • (circleMap 0 1 (2 * Real.pi * t - Real.pi) * Complex.I)) t := by
    have hθ : HasDerivAt (fun t : ℝ => 2 * Real.pi * t - Real.pi) (2 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sub_const Real.pi
    exact (hasDerivAt_circleMap 0 1 (2 * Real.pi * t - Real.pi)).scomp t hθ
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hd t).differentiableAt)
  intro t
  change ‖deriv (fun t : ℝ => circleMap 0 1 (2 * Real.pi * t - Real.pi)) t‖ ≤ _
  rw [(hd t).deriv]
  simp [abs_of_pos Real.pi_pos]

private theorem norm_sub_start_sq_le_integral_deriv_sq
    {b : ℝ → F} {C : ℝ≥0} (hb : LipschitzWith C b)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖b t - b 0‖ ^ 2 ≤ ∫ s in Icc (0 : ℝ) 1, ‖deriv b s‖ ^ 2 := by
  have hmain := DifferentialGeometry.Analysis.Sobolev.norm_sub_sq_le_mul_integral_deriv_sq
    (F := F) hb (a := 0) (t := t) ht.1
  have hcont : IntervalIntegrable (fun s : ℝ => ‖deriv b s‖ ^ 2) volume 0 1 := by
    have hd : MemLp (deriv b) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
      MemLp.of_bound (aestronglyMeasurable_deriv b _) C
        (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hb)
    have hint : IntegrableOn (fun s : ℝ => ‖deriv b s‖ ^ 2) (Icc (0 : ℝ) 1) volume :=
      hd.norm.integrable_sq
    rw [intervalIntegrable_iff, uIoc_of_le zero_le_one]
    exact hint.mono_set Ioc_subset_Icc_self
  have hmono : (∫ s in (0 : ℝ)..t, ‖deriv b s‖ ^ 2) ≤
      ∫ s in (0 : ℝ)..1, ‖deriv b s‖ ^ 2 := by
    exact intervalIntegral.integral_mono_interval (c := 0) (d := 1)
      le_rfl ht.1 ht.2 (Eventually.of_forall fun _ => sq_nonneg _) hcont
  have hb0 : 0 ≤ ∫ s in (0 : ℝ)..t, ‖deriv b s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  have hstep : ‖b t - b 0‖ ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, ‖deriv b s‖ ^ 2 := by
    simpa only [sub_zero] using hmain
  calc
    _ ≤ t * ∫ s in (0 : ℝ)..t, ‖deriv b s‖ ^ 2 := hstep
    _ ≤ 1 * ∫ s in (0 : ℝ)..1, ‖deriv b s‖ ^ 2 :=
      mul_le_mul ht.2 hmono hb0 zero_le_one
    _ = _ := by
      rw [one_mul, intervalIntegral.integral_of_le zero_le_one,
        integral_Icc_eq_integral_Ioc]

private theorem integral_norm_sub_start_sq_le_integral_deriv_sq
    {b : ℝ → F} {C : ℝ≥0} (hb : LipschitzWith C b) :
    (∫ t in Icc (0 : ℝ) 1, ‖b t - b 0‖ ^ 2) ≤
      ∫ s in Icc (0 : ℝ) 1, ‖deriv b s‖ ^ 2 := by
  have hv : IntegrableOn (fun t => ‖b t - b 0‖ ^ 2) (Icc (0 : ℝ) 1) :=
    ((hb.continuous.sub continuous_const).norm.pow 2).integrableOn_Icc
  have h := setIntegral_mono_on hv
    (integrableOn_const (by simp : volume (Icc (0 : ℝ) 1) ≠ ∞)) measurableSet_Icc
    (fun t ht => norm_sub_start_sq_le_integral_deriv_sq hb ht)
  simpa only [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] using h

private theorem exists_unit_circle_parameter {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, circleMap 0 1 (2 * Real.pi * t - Real.pi) = z := by
  have hmem : z ∈ range (circleMap 0 1) := by
    rw [range_circleMap, Metric.mem_sphere, dist_zero_right]
    simpa using hz
  rw [← (periodic_circleMap 0 1).image_Ioc Real.two_pi_pos (-Real.pi)] at hmem
  obtain ⟨θ, hθ, hθz⟩ := hmem
  refine ⟨(θ + Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith [hθ.1]) (by positivity)
  · exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [hθ.2])
  · have heq : 2 * Real.pi * ((θ + Real.pi) / (2 * Real.pi)) - Real.pi = θ := by
      field_simp
      ring
    rwa [heq]

theorem norm_sq_le_boundary_energy_of_circle_anchor
    {u : ℂ → F} {C : ℝ≥0} (hu : LipschitzWith C u) (p : F)
    (hanchor : u (circleMap 0 1 (-Real.pi)) = p)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖u z - p‖ ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun s => u (circleMap 0 1 (2 * Real.pi * s - Real.pi))) t‖ ^ 2 := by
  let b : ℝ → F := fun t => u (circleMap 0 1 (2 * Real.pi * t - Real.pi))
  have hb : LipschitzWith (C * ⟨2 * Real.pi, by positivity⟩) b :=
    hu.comp lipschitz_circle_parameter
  have hb0 : b 0 = p := by simpa only [b, mul_zero, zero_sub] using hanchor
  obtain ⟨t, ht, htz⟩ := exists_unit_circle_parameter hz
  have he := norm_sub_start_sq_le_integral_deriv_sq hb ht
  rw [hb0] at he
  simpa only [b, htz] using he

theorem integral_norm_sq_le_boundary_energy_of_circle_anchor
    {u : ℂ → F} {C : ℝ≥0} (hu : LipschitzWith C u) (p : F)
    (hanchor : u (circleMap 0 1 (-Real.pi)) = p) :
    (∫ t in Icc (0 : ℝ) 1,
      ‖u (circleMap 0 1 (2 * Real.pi * t - Real.pi)) - p‖ ^ 2) ≤
      ∫ t in Icc (0 : ℝ) 1,
        ‖deriv (fun s => u (circleMap 0 1 (2 * Real.pi * s - Real.pi))) t‖ ^ 2 := by
  let b : ℝ → F := fun t => u (circleMap 0 1 (2 * Real.pi * t - Real.pi))
  have hb : LipschitzWith (C * ⟨2 * Real.pi, by positivity⟩) b :=
    hu.comp lipschitz_circle_parameter
  have hb0 : b 0 = p := by simpa only [b, mul_zero, zero_sub] using hanchor
  have he := integral_norm_sub_start_sq_le_integral_deriv_sq hb
  rw [hb0] at he
  exact he

end DifferentialGeometry.Analysis

end

end
