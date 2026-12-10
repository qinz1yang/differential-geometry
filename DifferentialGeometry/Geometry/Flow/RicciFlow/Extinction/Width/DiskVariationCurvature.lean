module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Curvature.Riemann.DiskVariationCurvature
public import DifferentialGeometry.Geometry.Curvature.NegTraceRicci

public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M]

variable {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {t : ℝ} {U : ℂ → M} {z : ℂ}

open DifferentialGeometry.Geometry.Metric.SolutionBasic (SolutionFamily) in
open DifferentialGeometry.RicciFlow (IsSolutionOn metricDerivAt) in
theorem diskMapMetricVariationDensity_eq_neg_ricciTrace_of_isSolutionOn
    {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionFamily (I := 𝓘(ℝ, E)) (M := M))
    (hS : IsSolutionOn (I := 𝓘(ℝ, E)) S D)
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (U : ℂ → M) (z : ℂ) :
    diskMapMetricVariationDensity S.metric (t : ℝ) U z =
      -((S.ricciAt (t : ℝ) (U z)) (vec2 (diskMapPartial U z 1) (diskMapPartial U z 1)) +
        (S.ricciAt (t : ℝ) (U z))
          (vec2 (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I))) :=
  diskMapMetricVariationDensity_eq_neg_ricciTrace_of_hasDerivAt
    (Ric := fun y X Y => (S.ricciAt (t : ℝ) y) (vec2 X Y))
    (fun X Y => metricDerivAt (I := 𝓘(ℝ, E)) S hS t (U z) X Y)

end DifferentialGeometry.Geometry
