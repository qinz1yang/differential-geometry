module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNorm
public import DifferentialGeometry.Geometry.Measure.RiemannianBallVolume

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorLieDeriv Bundle
open Filter Set
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Geometry.Riemannian
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

@[expose] def euclideanThreeUnitBallVolume : ℝ := 4 * Real.pi / 3

@[expose] def volumeCollapsedAtCurvatureScale (g : SmoothRiemannianMetric I M)
    (w : ℝ) (p : M) : Prop :=
  ∀ r : ℝ, 0 < r → curvatureRadius g p = ENNReal.ofReal r →
    ballVolume g p r ≤ ENNReal.ofReal (w * r ^ 3)

@[expose] def curvatureDerivativesControlled (g : SmoothRiemannianMetric I M)
    (K : ℕ) (A : ℝ → ℝ) (w₀ : ℝ) : Prop :=
  ∀ (p : M) (w r : ℝ), w₀ ≤ w → w < euclideanThreeUnitBallVolume →
    0 < r → ENNReal.ofReal r < curvatureRadius g p →
    ENNReal.ofReal (w * r ^ 3) ≤ ballVolume g p r →
    ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf g p r,
      curvatureDerivativeNorm g k q ≤ A w * (r ^ (k + 2))⁻¹

end DifferentialGeometry.Geometry.Riemannian
