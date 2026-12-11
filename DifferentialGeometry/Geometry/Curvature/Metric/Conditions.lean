module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

def positiveRicciMetric (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ x : M, ∀ v : TangentSpace I x, v ≠ 0 →
    0 < metricRicciAt (I := I) (M := M) g x (vec2 (I := I) v v)

def admitsPositiveRicci : Prop :=
  ∃ g : SmoothRiemannianMetric I M, positiveRicciMetric (I := I) (M := M) g

def constantPositiveSectionalCurvatureMetric
    (g : SmoothRiemannianMetric I M) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ x : M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y)

def admitsConstantPositiveSectionalCurvature : Prop :=
  ∃ g : SmoothRiemannianMetric I M,
    constantPositiveSectionalCurvatureMetric (I := I) (M := M) g

end DifferentialGeometry.Geometry.Curvature
