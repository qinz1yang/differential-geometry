module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Metric.ModelChange
public import DifferentialGeometry.Topology.Manifold.ModelWithCorners

@[expose] public section

namespace DifferentialGeometry.Analysis.Integration.Measure

open scoped _root_.Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem riemannianVolumeMeasure_transContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) :
    Riemannian.riemannianVolumeMeasure
        (I := I.transContinuousLinearEquiv e) (M := M) (g.transContinuousLinearEquiv e) =
      Riemannian.riemannianVolumeMeasure (I := I) (M := M) g := by
  rw [SmoothRiemannianMetric.transContinuousLinearEquiv, riemannianVolumeMeasure_pullback_cross]
  exact MeasureTheory.Measure.map_id

end

end DifferentialGeometry.Analysis.Integration.Measure
