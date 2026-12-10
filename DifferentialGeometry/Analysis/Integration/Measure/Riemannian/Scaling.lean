module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Analysis.Real.SqrtPow
public import DifferentialGeometry.Geometry.Metric.Scaling

@[expose] public section

open DifferentialGeometry.Analysis.Real

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Integration.Measure.Riemannian

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem chartGram_scale (c : Real) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (x₀ x : M) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (scaleMetric (I := I) c hc g) x₀ x =
      c • DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g x₀ x := by
  ext i j
  simp [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, scaleMetric_inner]

theorem chartDensity_scale (c : Real) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (x₀ x : M) :
    Chart.chartDensity (scaleMetric (I := I) c hc g) x₀ x =
      Real.sqrt (c ^ Module.finrank Real E) * Chart.chartDensity g x₀ x := by
  unfold Chart.chartDensity
  rw [chartGram_scale (I := I) c hc g x₀ x, Matrix.det_smul]
  simp only [Fintype.card_fin]
  rw [Real.sqrt_mul (pow_nonneg hc.le _)]

theorem chartLocal_scale (c : Real) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    Chart.chartLocalMeasure (I := I) (scaleMetric (I := I) c hc g) x₀ =
      ENNReal.ofReal (Real.sqrt (c ^ Module.finrank Real E)) •
        Chart.chartLocalMeasure (I := I) g x₀ := by
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (c ^ Module.finrank Real E))
  have hdensity :
      (fun y : E =>
        ENNReal.ofReal
          (Chart.chartDensity (scaleMetric (I := I) c hc g) x₀
            ((extChartAt I x₀).symm y))) =
        a • fun y : E =>
          ENNReal.ofReal (Chart.chartDensity g x₀ ((extChartAt I x₀).symm y)) := by
    funext y
    rw [chartDensity_scale (I := I) c hc]
    simp only [a, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)
  have ha : a ≠ (∞ : ℝ≥0∞) := by simp [a]
  unfold Chart.chartLocalMeasure
  rw [hdensity, withDensity_smul' a _ ha, Measure.map_smul]
  exact (aemeasurable_extChartAt_symm_restrict_target (I := I) x₀).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem riemMeasure_scale
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (rho : SmoothPartitionOfUnity M I M Set.univ) :
    riemannianMeasure (I := I) (scaleMetric (I := I) c hc g) rho =
      ENNReal.ofReal (Real.sqrt (c ^ Module.finrank Real E)) •
        riemannianMeasure (I := I) g rho := by
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (c ^ Module.finrank Real E))
  unfold riemannianMeasure
  have hterm :
      (fun alpha : M =>
        (Chart.chartLocalMeasure (I := I) (scaleMetric (I := I) c hc g) alpha).withDensity
          (fun x : M => ENNReal.ofReal (rho alpha x))) =
        fun alpha : M => a •
          (Chart.chartLocalMeasure (I := I) g alpha).withDensity
            (fun x : M => ENNReal.ofReal (rho alpha x)) := by
    funext alpha
    rw [chartLocal_scale (I := I) c hc]
    exact withDensity_smul_measure _ _
  rw [hterm]
  refine Measure.ext fun s hs => ?_
  rw [Measure.sum_apply _ hs, smul_apply, Measure.sum_apply _ hs]
  exact ENNReal.tsum_const_smul a

theorem volume_scaleMetric [T2Space M] [SigmaCompactSpace M]
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure (I := I) (M := M)
        (scaleMetric (I := I) c hc g) =
      ENNReal.ofReal (Real.sqrt c) ^ Module.finrank Real E •
        riemannianVolumeMeasure (I := I) (M := M) g := by
  rw [riemannianVolumeMeasure_def, riemannianVolumeMeasure_def]
  simpa only [sqrt_pow_eq_pow_sqrt c hc.le,
    ENNReal.ofReal_pow (Real.sqrt_nonneg c)] using
    riemMeasure_scale (I := I) (M := M) c hc g (chartAtlasPOU I M)

theorem volume_scale_apply [T2Space M] [SigmaCompactSpace M]
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (s : Set M) :
    riemannianVolumeMeasure (I := I) (M := M)
        (scaleMetric (I := I) c hc g) s =
      ENNReal.ofReal (Real.sqrt c) ^ Module.finrank Real E *
        riemannianVolumeMeasure (I := I) (M := M) g s := by
  have h := congrArg (fun mu : Measure M => mu s)
    (volume_scaleMetric (I := I) (M := M) c hc g)
  simpa only [smul_apply, smul_eq_mul] using h

end

end DifferentialGeometry.Analysis.Integration.Measure.Riemannian
