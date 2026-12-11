module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.SliceRegularityImmersed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.RampAngleWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SliceRegularityFrontier

public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ProductCurve

variable (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ)

end ProductCurve

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

namespace DifferentialGeometry.RicciFlow.Extinction.Families

open CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q] [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [CompactSpace Q] [ConnectedSpace Q] in
theorem CurveShorteningSliceRegularity.of_projectionImmersedOn
    (B : RicciBackground (I := I) (M := Q) D a b) {L₀ : ℝ}
    (hdepth : ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 → ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      c.length B.family.metric lambda a ≤ L₀ →
      c.projection.ImmersedOn (I := I) (Icc a b)) :
    CurveShorteningSliceRegularity (I := I) (Q := Q) (D := D) (a := a) (b := b) B L₀ :=
  fun lambda hlambda hlambda_one c hsol hlen t ht =>
    DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.sliceRegularity c B.family.metric lambda hlambda hsol
      (hdepth lambda hlambda hlambda_one c hsol hlen) t ht

end DifferentialGeometry.RicciFlow.Extinction.Families
