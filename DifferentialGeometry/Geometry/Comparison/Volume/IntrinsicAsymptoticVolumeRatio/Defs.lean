module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Geometry.Metric.Distance.Defs

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Volume

open _root_.Bundle _root_.Manifold Filter Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology


protected def euclideanUnitBallVolume (n : ℕ) : ℝ≥0∞ :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.ball 0 1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance avrMeasurable : MeasurableSpace M := borel M
private local instance avrBorel : BorelSpace M := ⟨rfl⟩

protected def normalizedBallVolumeRatio (g : SmoothRiemannianMetric I M) (p : M)
    (r : ℝ) : ℝ≥0∞ :=
  riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) /
    (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) *
      ENNReal.ofReal (r ^ Module.finrank ℝ E))

protected def asymptoticVolumeRatio (g : SmoothRiemannianMetric I M) (p : M) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : 0 < r), DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio g p r

end DifferentialGeometry.Geometry.Comparison.Volume

end
