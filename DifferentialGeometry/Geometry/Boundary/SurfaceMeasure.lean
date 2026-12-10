module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Geometry.Boundary.Metric.Induced

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Boundary




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local instance instMeasurableSpaceBoundaryManifold : MeasurableSpace (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :=
  borel (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
private local instance : BorelSpace (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) := ⟨rfl⟩

noncomputable def surfaceMeasure
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    MeasureTheory.Measure (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :=
  DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
    (I := hI.boundaryI) (M := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g)

omit [FiniteDimensional ℝ E] in
lemma surfaceMeasure_def
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    surfaceMeasure (I := I) (M := M) g =
      DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
        (I := hI.boundaryI) (M := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) := rfl

omit [FiniteDimensional ℝ E] in
theorem surfaceMeasure_isOpenPosMeasure
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    (surfaceMeasure (I := I) (M := M) g).IsOpenPosMeasure := by
  rw [surfaceMeasure_def]
  exact DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isOpenPosMeasure
    (I := hI.boundaryI) (M := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g)

omit [FiniteDimensional ℝ E] in
theorem surfaceMeasure_sigmaFinite
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    SigmaFinite (surfaceMeasure (I := I) (M := M) g) := by
  rw [surfaceMeasure_def]
  exact DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_sigmaFinite
    (I := hI.boundaryI) (M := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g)

omit [FiniteDimensional ℝ E] in
theorem surfaceMeasure_isLocallyFiniteMeasure
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    IsLocallyFiniteMeasure (surfaceMeasure (I := I) (M := M) g) := by
  rw [surfaceMeasure_def]
  exact DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isLocallyFiniteMeasure
    (I := hI.boundaryI) (M := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g)

omit [FiniteDimensional ℝ E] in
theorem surfaceMeasure_isFiniteMeasureOnCompacts
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasureOnCompacts (surfaceMeasure (I := I) (M := M) g) := by
  rw [surfaceMeasure_def]
  exact DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasureOnCompacts
    (I := hI.boundaryI) (M := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g)

omit [FiniteDimensional ℝ E] in
theorem surfaceMeasure_eq_zero_of_boundaryless
    [I.Boundaryless] [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    surfaceMeasure (I := I) (M := M) g = 0 := by
  have : IsEmpty hI.boundaryH :=
    DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryH_isEmpty_of_boundaryless I
  have : IsEmpty (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :=
    DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.isEmpty_of_isEmpty_boundaryH (I := I)
  exact MeasureTheory.Measure.eq_zero_of_isEmpty _




end DifferentialGeometry.Geometry.Boundary
