module

public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.BusemannBasic
public import DifferentialGeometry.Geometry.Geodesic.Equation.Defs
public import DifferentialGeometry.Geometry.Metric.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Topology

section Metric

variable {X : Type*} [MetricSpace X]

def rayBusemannSublevel (p : X) (a : ℝ) : Set X :=
  {x | ∀ c : ℝ≥0 → X, Isometry c → c 0 = p → busemann c x ≤ a}

end Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def IsTotallyConvex (g : SmoothRiemannianMetric I M) (S : Set M) : Prop :=
  ∀ {gamma : ℝ → M} {a b : ℝ}, a ≤ b →
    Geodesic.IsGeodesicOn (I := I) g gamma (Icc a b) → ContinuousOn gamma (Icc a b) →
    gamma a ∈ S → gamma b ∈ S → MapsTo gamma (Icc a b) S

end DifferentialGeometry.Geometry.Topology
