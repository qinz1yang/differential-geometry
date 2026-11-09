module

public import DifferentialGeometry.Geometry.Metric.TensorInner.ClosedBallTensorNorm
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Metric.TensorInner.MetricDifference
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis.Laplacian

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section LocalComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N M : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]

theorem MetricComparisonOn.metricDerivNorm_of_local_metric
    {h : ℝ → SmoothRiemannianMetric J N} {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M}
    {F : N → M} {K : Set N} {times : Set ℝ}
    {order : ℕ} {eps : ℝ} (P : MetricComparisonOn h g F K times order eps)
    (U : TopologicalSpace.Opens N) (hUK : (U : Set N) ⊆ K) (s : ℝ)
    (G : SmoothRiemannianMetric J U)
    (hG : ∀ z : U, ∀ v w : TangentSpace J z,
      G.inner z v w = (g s).inner (F z) (mfderiv J ThreeSpaceModel F (z : N) v)
        (mfderiv J ThreeSpaceModel F (z : N) w)) (a : ℕ) (y : U) :
    metricDerivNorm a G ((h s).restrictOpen U) ((h s).restrictOpen U) y =
      tensor02CovDerivNormWith a (P.jet 0 s) (h s) (h s) (y : N) := by
  apply DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm_eq_tensor02CovDerivNormWith_of_eqOn
    U G (h s) (P.jet 0 s)
  intro z slots
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
    metricTensorField_apply]
  erw [P.jet_zero, P.pullback_eq s (z : N) (hUK z.2)]
  rw [hG, SmoothRiemannianMetric.restrictOpen_inner]

end LocalComparison

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
