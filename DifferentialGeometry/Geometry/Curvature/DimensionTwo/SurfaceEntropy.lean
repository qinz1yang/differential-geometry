module

public import DifferentialGeometry.Analysis.Integration.MulLogMinimum
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def totalScalarCurvature (g : SmoothRiemannianMetric I M) : ℝ :=
  ∫ x, metricScalarAt (I := I) g x ∂(riemannianVolumeMeasure (I := I) (M := M) g)

def meanScalarCurvature (g : SmoothRiemannianMetric I M) : ℝ :=
  totalScalarCurvature g / surfaceArea g

def surfaceEntropy (g : SmoothRiemannianMetric I M) : ℝ :=
  ∫ x, metricScalarAt (I := I) g x *
    Real.log (metricScalarAt (I := I) g x * surfaceArea g)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
