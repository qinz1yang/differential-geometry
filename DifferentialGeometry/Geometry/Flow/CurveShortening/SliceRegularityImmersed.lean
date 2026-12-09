module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.RampAngleWindow
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LocalRegularity.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import DifferentialGeometry.Analysis.Calculus.DyadicVelocity
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Composition
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Seam
public import DifferentialGeometry.Geometry.Comparison.Distance.DistanceSpeed
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Product
public import DifferentialGeometry.Geometry.Metric.Comparison.CurveLength
public import DifferentialGeometry.Geometry.Metric.ShortGeodesic
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional
public import DifferentialGeometry.Analysis.Calculus.SmoothTransition.FlatteningProfile
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Separation.CompletelyRegular
public import DifferentialGeometry.Geometry.Metric.LoopLengthBounds

public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ProductCurve

variable (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem speed_continuous_of_immersedOn {J : Set ℝ} (hlambda : 0 < lambda)
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    Continuous (fun x => c.speed g lambda x t) :=
  (speed_contDiff_of_immersedOn c g lambda hlambda hc hi t ht).continuous

omit [CompleteSpace E] in
theorem sliceRegularity_of_projectionImmersedOn [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless] (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J) (hi : c.projection.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    c.SliceRegularity g lambda t :=
  ProductCurve.sliceRegularity c g lambda hlambda hc hi t ht

end ProductCurve

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

namespace DifferentialGeometry.RicciFlow.Extinction.Families

open CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q] [I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.Families
