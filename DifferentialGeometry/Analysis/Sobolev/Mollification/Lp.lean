module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

private lemma isNegInvariant_of_isAddHaarMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] : μ.IsNegInvariant := by
  have : SecondCountableTopology E := inferInstance
  have : SigmaFinite μ := SigmaFinite.of_isFiniteMeasureOnCompacts μ
  have hmem : (0 : E) ∈ interior (Metric.closedBall (0 : E) 1) :=
    Metric.ball_subset_interior_closedBall (by simp : (0 : E) ∈ Metric.ball (0 : E) 1)
  have : Regular μ :=
    regular_of_isAddLeftInvariant (μ := μ) (K := Metric.closedBall (0 : E) 1)
      (isCompact_closedBall 0 1) ⟨0, hmem⟩
      (IsFiniteMeasureOnCompacts.lt_top_of_isCompact (isCompact_closedBall 0 1)).ne
  exact IsAddHaarMeasure.isNegInvariant_of_regular (G := E) (μ := μ)

theorem eLpNorm_convolution_le_of_integral_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {η u : E → ℝ} (hη_cont : Continuous η) (hη_cs : HasCompactSupport η)
    (hη_nonneg : ∀ x, 0 ≤ η x) (hη_int : ∫ x, η x ∂μ = 1)
    (hu : MemLp u 2 μ) :
    eLpNorm (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) 2 μ ≤ eLpNorm u 2 μ := by
  classical
  have : μ.IsNegInvariant := isNegInvariant_of_isAddHaarMeasure μ
  have : SigmaFinite μ := SigmaFinite.of_isFiniteMeasureOnCompacts μ
  have hη_integrable : Integrable η μ := hη_cont.integrable_of_hasCompactSupport hη_cs
  classical
  have hu_aestrong : AEStronglyMeasurable u μ := hu.aestronglyMeasurable
  have h_pt_jensen : ∀ x : E,
      ‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x‖ ^ (2 : ℝ) ≤
      ((fun y => ‖u y‖ ^ (2 : ℝ))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] η) x := by
    intro x
    set h_norm_sq : E → ℝ := fun y => ‖u y‖ ^ (2 : ℝ) with hh_norm_sq_def
    set ρ : E → ℝ≥0∞ := fun y => ENNReal.ofReal (η y) with hρ_def
    set ν : Measure E := μ.withDensity ρ with hν_def
    have hρ_meas : Measurable ρ := hη_cont.measurable.ennreal_ofReal
    have hρ_lt_top : ∀ᵐ y ∂μ, ρ y < ∞ := by
      filter_upwards with y
      simp [ρ]
    have hν_prob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      rw [hν_def, withDensity_apply _ MeasurableSet.univ]
      rw [Measure.restrict_univ]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hη_integrable
        (Filter.Eventually.of_forall hη_nonneg)]
      rw [hη_int]
      simp
    have hu_local : LocallyIntegrable u μ :=
      hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hce_u : ConvolutionExistsAt η u x
        (ContinuousLinearMap.lsmul ℝ ℝ) μ :=
      hη_cs.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hη_cont hu_local x
    have hconv_ν :
        ((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x) =
          ∫ y, u (x - y) ∂ν := by
      rw [hν_def]
      rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt_top]
      rw [MeasureTheory.convolution_def]
      refine integral_congr_ae ?_
      filter_upwards with y
      simp [ρ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hη_nonneg y]
    have h_norm_sq_int_vol : Integrable (fun y => (ρ y).toReal * ‖u (x - y)‖)
      μ := by
      refine hce_u.integrable.norm.congr ?_
      filter_upwards with y
      simp [ρ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hη_nonneg y]
    have h_norm_int : Integrable (fun y => ‖u (x - y)‖) ν := by
      exact (MeasureTheory.integrable_withDensity_iff_integrable_smul' hρ_meas hρ_lt_top).2 <| by
        simpa [ρ, hη_nonneg] using h_norm_sq_int_vol
    have hu_sq_local : LocallyIntegrable (fun y => ‖u y‖ ^ (2 : ℝ)) μ := by
      have hh_int : Integrable (fun y => ‖u y‖ ^ (2 : ℝ)) μ := by
        have := hu.integrable_norm_rpow (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        simpa using this
      exact hh_int.locallyIntegrable
    have hce_h : ConvolutionExistsAt η h_norm_sq x
        (ContinuousLinearMap.lsmul ℝ ℝ) μ :=
      hη_cs.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hη_cont hu_sq_local x
    have h_rpow_int_vol :
        Integrable (fun y => (ρ y).toReal * ‖u (x - y)‖ ^ (2 : ℝ)) μ := by
      refine hce_h.integrable.congr ?_
      filter_upwards with y
      simp [ρ, h_norm_sq, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        hη_nonneg y]
    have h_rpow_int : Integrable (fun y => ‖u (x - y)‖ ^ (2 : ℝ)) ν := by
      exact (MeasureTheory.integrable_withDensity_iff_integrable_smul' hρ_meas hρ_lt_top).2 <| by
        simpa [ρ, hη_nonneg] using h_rpow_int_vol
    have hnorm_le_int : ‖((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)‖ ≤
        ∫ y, ‖u (x - y)‖ ∂ν := by
      rw [hconv_ν]
      exact MeasureTheory.norm_integral_le_integral_norm _
    have hJensen_ν : (∫ y, ‖u (x - y)‖ ∂ν) ^ (2 : ℝ) ≤ ∫ y, ‖u (x - y)‖ ^ (2 : ℝ) ∂ν := by
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (2 : ℝ)) :=
        convexOn_rpow (by norm_num : (1 : ℝ) ≤ 2)
      have hcont : ContinuousOn (fun t : ℝ => t ^ (2 : ℝ)) (Set.Ici (0 : ℝ)) :=
        continuousOn_id.rpow_const (fun t _ => Or.inr (by norm_num : (0 : ℝ) ≤ 2))
      have hmem : ∀ᵐ y ∂ν, ‖u (x - y)‖ ∈ Set.Ici (0 : ℝ) := by
        filter_upwards with y
        exact norm_nonneg _
      exact hconv.map_integral_le hcont isClosed_Ici hmem h_norm_int h_rpow_int
    calc
      ‖((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)‖ ^ (2 : ℝ)
          ≤ (∫ y, ‖u (x - y)‖ ∂ν) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_le_int (by norm_num : (0 : ℝ) ≤ 2)
      _ ≤ ∫ y, ‖u (x - y)‖ ^ (2 : ℝ) ∂ν := hJensen_ν
      _ = ∫ y, η y * ‖u (x - y)‖ ^ (2 : ℝ) ∂μ := by
            rw [hν_def]
            rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt_top]
            refine integral_congr_ae ?_
            filter_upwards with y
            simp [ρ, hη_nonneg y]
      _ = ((fun y => ‖u y‖ ^ (2 : ℝ))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] η) x := by
            have hMP : MeasurePreserving (fun y : E => x - y) μ
                μ := by
              have h_neg : MeasurePreserving (fun t : E => -t) μ
                  μ :=
                Measure.measurePreserving_neg μ
              have h_addL : MeasurePreserving (fun t : E => x + t) μ
                  μ :=
                measurePreserving_add_left μ x
              have heq : (fun y : E => x - y) = (fun y : E => x + (-y)) := by
                funext y; rw [sub_eq_add_neg]
              rw [heq]; exact h_addL.comp h_neg
            have h_subst : ∫ y, η y * ‖u (x - y)‖ ^ (2 : ℝ) ∂μ =
                ∫ t, η (x - t) * ‖u (x - (x - t))‖ ^ (2 : ℝ) ∂μ :=
              (hMP.integral_comp (Homeomorph.subLeft x).measurableEmbedding
                (fun y : E => η y * ‖u (x - y)‖ ^ (2 : ℝ))).symm
            rw [h_subst]
            have h_rearr : ∀ t : E,
                η (x - t) * ‖u (x - (x - t))‖ ^ (2 : ℝ) =
                ‖u t‖ ^ (2 : ℝ) * η (x - t) := by
              intro t
              have h_simp : x - (x - t) = t := by abel
              rw [h_simp]
              ring
            rw [convolution_def]
            refine integral_congr_ae ?_
            filter_upwards with t
            rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
            exact h_rearr t
  have hu_local : LocallyIntegrable u μ :=
    hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hu_sq_int : Integrable (fun y => ‖u y‖ ^ (2 : ℝ)) μ := by
    have := hu.integrable_norm_rpow (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa using this
  have hconv_cont : Continuous
      (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u :
        E → ℝ) :=
    hη_cs.continuous_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      hη_cont hu_local
  have hh_convergence_int : Integrable
      ((fun y => ‖u y‖ ^ (2 : ℝ))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] η)
      μ :=
    hu_sq_int.integrable_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hη_integrable
  have hpow_int : Integrable
      (fun x => ‖((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)‖
        ^ (2 : ℝ)) μ := by
    refine Integrable.mono' hh_convergence_int ?_ ?_
    · exact (hconv_cont.norm.rpow_const
        (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 2))).aestronglyMeasurable
    · filter_upwards with x
      have h_nn :
          0 ≤ ‖((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)‖
            ^ (2 : ℝ) :=
        Real.rpow_nonneg (norm_nonneg _) _
      rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
      exact h_pt_jensen x
  have h_int_le :
      ∫ x, ‖((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)‖ ^ (2 : ℝ)
        ∂μ ≤
      ∫ x, ((fun y => ‖u y‖ ^ (2 : ℝ))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] η) x
        ∂μ := by
    refine integral_mono_ae hpow_int hh_convergence_int ?_
    filter_upwards with x
    exact h_pt_jensen x
  have h_convergence_eq :
      ∫ x, ((fun y => ‖u y‖ ^ (2 : ℝ))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] η) x
        ∂μ =
      ∫ x, ‖u x‖ ^ (2 : ℝ) ∂μ := by
    have h := MeasureTheory.integral_convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
      (ν := μ) hu_sq_int hη_integrable
    rw [h]
    simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hη_int]
  have hconv_memLp : MemLp (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u : E → ℝ)
      2 μ := by
    rw [memLp_iff]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ)
      (f := (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u : E → ℝ))
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      hconv_cont.aestronglyMeasurable]
    have h_2_toReal : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rw [h_2_toReal]
    have h_lint_finite : ∫⁻ x, ‖((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)‖ₑ
        ^ (2 : ℝ) ∂μ < ∞ := by
      have h_pt_lint : ∀ x : E,
          ‖((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)‖ₑ
            ^ (2 : ℝ) =
          ENNReal.ofReal (‖((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)‖
            ^ (2 : ℝ)) := by
        intro x
        rw [← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
      have h_lint_pt :
          (fun x => ‖((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)‖ₑ
            ^ (2 : ℝ)) =
          (fun x => ENNReal.ofReal
            (‖((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)‖
            ^ (2 : ℝ))) := by
        funext x
        exact h_pt_lint x
      rw [h_lint_pt]
      rw [← ofReal_integral_eq_lintegral_ofReal hpow_int
        (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (norm_nonneg _) _))]
      exact ENNReal.ofReal_lt_top
    refine ENNReal.rpow_lt_top_of_nonneg ?_ h_lint_finite.ne
    norm_num
  have h_2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h_2_ne_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h_eLp_lhs :
      eLpNorm (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u : E → ℝ)
        2 μ =
      ENNReal.ofReal ((∫ x,
        ‖((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)‖ ^ (2 : ℝ)
          ∂μ) ^ ((2 : ℝ)⁻¹)) := by
    have h := hconv_memLp.eLpNorm_eq_integral_rpow_norm h_2_ne_zero h_2_ne_top
    have h_2_toReal : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rw [h_2_toReal] at h
    exact h
  have h_eLp_rhs :
      eLpNorm u 2 μ =
      ENNReal.ofReal ((∫ x, ‖u x‖ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ)⁻¹)) := by
    have h := hu.eLpNorm_eq_integral_rpow_norm h_2_ne_zero h_2_ne_top
    have h_2_toReal : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rw [h_2_toReal] at h
    exact h
  rw [h_eLp_lhs, h_eLp_rhs]
  refine ENNReal.ofReal_le_ofReal ?_
  have h_int_combined :
      ∫ x, ‖((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)‖ ^ (2 : ℝ)
        ∂μ ≤
      ∫ x, ‖u x‖ ^ (2 : ℝ) ∂μ :=
    h_int_le.trans (le_of_eq h_convergence_eq)
  refine Real.rpow_le_rpow ?_ h_int_combined ?_
  · exact integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  · exact inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2)



end DifferentialGeometry.Analysis.Sobolev
