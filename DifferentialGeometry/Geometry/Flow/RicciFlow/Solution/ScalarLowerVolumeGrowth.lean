module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeGrowth

public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow

theorem volume_le_exp_mul_volume_of_scalar_lower_bound
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M) {a t K : ℝ} (ha : a ≤ t)
    (hscalar : ∀ s ∈ Icc a t, ∀ x, -K ≤ metricScalarAt (g s) x)
    (hflow : IsSolutionOn ({ metric := g } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (Analysis.TimeInterval.RealTimeInterval.closed a t ha)) :
    riemannianVolumeMeasure I M (g t) univ ≤
      ENNReal.ofReal (Real.exp (K * (t - a))) *
        riemannianVolumeMeasure I M (g a) univ := by
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) :=
    { metric := g }
  have hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed a t ha) := hflow
  let F : ℝ → ℝ := fun s => Real.exp (-K * s) *
    (riemannianVolumeMeasure I M (g s) univ).toReal
  have hcontV : ContinuousOn
      (fun s => (riemannianVolumeMeasure I M (g s) univ).toReal) (Icc a t) := by
    have h := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.continuousOn_volume S hS
    change ContinuousOn
      (fun s => (riemannianVolumeMeasure I M (g s) univ).toReal) (Icc a t) at h
    exact h
  have hcont : ContinuousOn F (Icc a t) := by
    exact ContinuousOn.mul (Real.continuous_exp.comp_continuousOn
      ((continuous_const.mul continuous_id).continuousOn)) hcontV
  have hanti : AntitoneOn F (Icc a t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a t) hcont
    · intro s hs
      have hsi : s ∈ Ioo a t := by simpa only [interior_Icc] using hs
      have hreg : s ∈ (Analysis.TimeInterval.RealTimeInterval.closed a t ha).regular := ⟨hsi.1, hsi.2⟩
      exact (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.hasDerivAt_exp_mul_volume S hS K hreg).hasDerivWithinAt
    · intro s hs
      have hsi : s ∈ Ioo a t := by simpa only [interior_Icc] using hs
      apply integral_nonpos
      intro x
      have hbound := hscalar s ⟨hsi.1.le, hsi.2.le⟩ x
      have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-K * s)).le
      change Real.exp (-K * s) * (-K) -
        metricScalarAt (g s) x * Real.exp (-K * s) ≤ 0
      nlinarith
  have hreal := hanti ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha
  have hmul := mul_le_mul_of_nonneg_left hreal (Real.exp_pos (K * t)).le
  have hcancel : Real.exp (K * t) * Real.exp (-K * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hweight : Real.exp (K * t) * Real.exp (-K * a) = Real.exp (K * (t - a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, hcancel, one_mul, ← mul_assoc, hweight] at hmul
  let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g a)
  let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ?_).mp
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using hmul
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

end DifferentialGeometry.RicciFlow
