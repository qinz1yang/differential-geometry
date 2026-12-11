module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Product
public import DifferentialGeometry.Geometry.Metric.Family.Descent
public import DifferentialGeometry.Geometry.Metric.Family.DescentTensor
public import DifferentialGeometry.Geometry.Metric.Family.Product
public import DifferentialGeometry.Geometry.Metric.Family.Stationary

public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]


end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
theorem metricFamilySmoothOn_quotientProductMetric (A : QuotientProductAtlas I M) [I.Boundaryless]
    [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : SmoothMetricWindow (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I.prod 𝓘(ℝ, ℝ)) (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) D
      (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) := by
  let := A.charts
  let := A.smoothManifold
  have hcover : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) D
      (fun t => coverProductMetric (B.family.metric t) lambda hlambda) :=
    DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.prod (g := B.family.metric)
      (h := fun _ : ℝ => DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) (lambda ^ 2)
        (pow_pos hlambda 2) (DifferentialGeometry.euclideanMetric (E := ℝ)))
      B.smooth (DifferentialGeometry.Geometry.Metric.Family.metricFamilySmoothOn_stationary _ D)
  exact DifferentialGeometry.Geometry.Metric.Family.metricFamilySmoothOn_of_surjective_localPullMetric (productCoverProjection (M := M))
    (isLocalDiffeomorph_productCoverProjection A) (surjective_productCoverProjection (M := M))
    hcover (fun t => quotientProductMetric_localPull A (B.family.metric t) lambda hlambda)

omit [CompleteSpace E] in
theorem exists_smoothMetricWindow_quotientProduct (A : QuotientProductAtlas I M) [I.Boundaryless]
    [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : SmoothMetricWindow (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∃ Bhat : SmoothMetricWindow (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) D a b,
      Bhat.family = quotientProductFamily A B.family lambda hlambda ∧
      Bhat.family.metric =
        (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) ∧
      Bhat.lt = B.lt := by
  let := A.charts
  let := A.smoothManifold
  refine ⟨{ family := quotientProductFamily A B.family lambda hlambda
            smooth := ?_
            lt := B.lt
            regular := B.regular }, rfl, ?_, rfl⟩
  · exact metricFamilySmoothOn_quotientProductMetric A B lambda hlambda
  · rfl

end DifferentialGeometry.Geometry.Flow.CurveShortening
