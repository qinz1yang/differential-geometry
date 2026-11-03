module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.MetricSpace.Holder

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Convolution NNReal ENNReal

namespace DifferentialGeometry.Analysis.Sobolev

theorem holderWith_convolution_le_of_integral_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {η : E → ℝ} (hη_cont : Continuous η) (hη_cs : HasCompactSupport η)
    (hη_nonneg : ∀ x, 0 ≤ η x) (hη_int : ∫ x, η x ∂μ = 1)
    {K : ℝ≥0} {α : ℝ≥0} (hα : 0 < α) {u : E → ℝ} (hu : HolderWith K α u) :
    HolderWith K α (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) := by
  intro x y
  have hInt (z : E) : Integrable (fun t => η t * u (z - t)) μ :=
    ((hη_cont.mul ((hu.continuous hα).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hη_cs.mul_right))
  have hInt' : Integrable (fun t => ‖η t * (u (x - t) - u (y - t))‖) μ := by
    simpa only [Pi.sub_apply, mul_sub] using ((hInt x).sub (hInt y)).norm
  have hdiff :
      (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x -
          (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) y =
        ∫ t, η t * (u (x - t) - u (y - t)) ∂μ := by
    rw [convolution_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub (hInt x) (hInt y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    ring
  have hbound : dist ((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)
      ((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) y) ≤
      (K : ℝ) * dist x y ^ (α : ℝ) := by
    rw [dist_eq_norm, hdiff]
    calc
      ‖∫ t, η t * (u (x - t) - u (y - t)) ∂μ‖
          ≤ ∫ t, ‖η t * (u (x - t) - u (y - t))‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ t, η t * ((K : ℝ) * dist x y ^ (α : ℝ)) ∂μ := by
        refine integral_mono hInt'
          ((hη_cont.integrable_of_hasCompactSupport hη_cs).mul_const _) ?_
        intro t
        dsimp only
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hη_nonneg t), ← dist_eq_norm]
        have hdist : dist (u (x - t)) (u (y - t)) ≤
            (K : ℝ) * dist x y ^ (α : ℝ) := by
          simpa only [dist_sub_right] using hu.dist_le (x - t) (y - t)
        exact mul_le_mul_of_nonneg_left hdist (hη_nonneg t)
      _ = (K : ℝ) * dist x y ^ (α : ℝ) := by
        rw [integral_mul_const, hη_int, one_mul]
  rw [edist_dist, edist_dist]
  calc
    ENNReal.ofReal (dist ((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)
        ((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) y)) ≤
        ENNReal.ofReal ((K : ℝ) * dist x y ^ (α : ℝ)) :=
      ENNReal.ofReal_le_ofReal hbound
    _ = _ := by
      rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]

theorem norm_convolution_sub_le_of_holderWith
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {η : E → ℝ} (hη_cont : Continuous η) (hη_cs : HasCompactSupport η)
    (hη_nonneg : ∀ x, 0 ≤ η x) (hη_int : ∫ x, η x ∂μ = 1)
    {K : ℝ≥0} {α : ℝ≥0} (hα : 0 < α) {u : E → ℝ} (hu : HolderWith K α u)
    {ε : ℝ} (_hε : 0 < ε) (hη_support : tsupport η ⊆ Metric.closedBall 0 ε) :
    ∀ x, ‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x - u x‖ ≤
      (K : ℝ) * ε ^ (α : ℝ) := by
  intro x
  have hInt (z : E) : Integrable (fun t => η t * u (z - t)) μ :=
    ((hη_cont.mul ((hu.continuous hα).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hη_cs.mul_right))
  have hIntc : Integrable (fun t => η t * u x) μ :=
    (hη_cont.integrable_of_hasCompactSupport hη_cs).mul_const (u x)
  have hInt' : Integrable (fun t => ‖η t * (u (x - t) - u x)‖) μ := by
    simpa only [Pi.sub_apply, mul_sub] using ((hInt x).sub hIntc).norm
  have hdiff :
      (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x - u x =
        ∫ t, η t * (u (x - t) - u x) ∂μ := by
    have hc : ∫ t, η t * u x ∂μ = u x := by
      rw [integral_mul_const, hη_int, one_mul]
    calc
      (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x - u x =
          ∫ t, η t * u (x - t) ∂μ - ∫ t, η t * u x ∂μ := by
        rw [convolution_def, hc]
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      _ = ∫ t, (η t * u (x - t) - η t * u x) ∂μ :=
        (integral_sub (hInt x) hIntc).symm
      _ = ∫ t, η t * (u (x - t) - u x) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        ring
  rw [hdiff]
  calc
    ‖∫ t, η t * (u (x - t) - u x) ∂μ‖
        ≤ ∫ t, ‖η t * (u (x - t) - u x)‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t, η t * ((K : ℝ) * ε ^ (α : ℝ)) ∂μ := by
      refine integral_mono hInt'
        ((hη_cont.integrable_of_hasCompactSupport hη_cs).mul_const _) ?_
      intro t
      dsimp only
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hη_nonneg t), ← dist_eq_norm]
      by_cases ht : η t = 0
      · simp only [ht, zero_mul, le_refl]
      · have htmem : t ∈ tsupport η := subset_tsupport η ht
        have htnorm : ‖t‖ ≤ ε := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hη_support htmem
        have hdist : dist (x - t) x ≤ ε := by
          simpa [dist_eq_norm] using htnorm
        exact mul_le_mul_of_nonneg_left (hu.dist_le_of_le hdist) (hη_nonneg t)
    _ = (K : ℝ) * ε ^ (α : ℝ) := by
      rw [integral_mul_const, hη_int, one_mul]

end DifferentialGeometry.Analysis.Sobolev
