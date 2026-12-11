module

public import DifferentialGeometry.Geometry.Coordinates.Frame.Chart
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Metric.Family.Defs
public import DifferentialGeometry.Geometry.Curvature.Sections.Trace

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev volumeTraceFrame :
    Fin (Module.finrank Real E) → (x : M) → TangentSpace I x :=
  fun i x => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x

abbrev volumeTraceInvMetricComponents
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    M → Fin (Module.finrank Real E) → Fin (Module.finrank Real E) → Real :=
  fun x i j => ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x)⁻¹) i j

abbrev scalarCurvatureFromRicciInVolumeFrame
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (Ric : DifferentialGeometry.Geometry.Metric.Family.RicciTensorField (I := I) (M := M) Real) :
    Real → M → Real :=
  fun t =>
    DifferentialGeometry.Geometry.Curvature.scalarCurvatureFromRicciTraceInFrame (I := I) (Ric t)
      (volumeTraceInvMetricComponents (I := I) (M := M) (G.metric t))
      (volumeTraceFrame (I := I) (M := M))

end DifferentialGeometry.Geometry.Metric.Volume
