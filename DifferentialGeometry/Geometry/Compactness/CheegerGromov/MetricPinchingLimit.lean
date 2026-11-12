module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CurvatureOperatorStability
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem curvatureOperator_nonnegative_of_metricCInf_admissible_pinching
    (G : ℕ → SmoothRiemannianMetric I M) (g r : SmoothRiemannianMetric I M)
    (hconv : MetricCInfConvergenceOnCompacts G g r)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ᶠ i in atTop, ∀ x : M, curvatureOperatorLowerBoundAt (G i) x
      (metricAlgebraicCurvatureTensorAt (G i) x)
      (DifferentialGeometry.Analysis.rescalePinchingFunction (Q i) Phi (metricScalarAt (G i) x))) :
    ∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) := by
  have _ : ∀ i, 0 < Q i := hQpos
  exact DifferentialGeometry.CheegerGromovCompactness.curvatureOperator_nonnegative_of_metricCInf_admissible_pinching
    G g (hconv.change_reference g) hPhi hQ hpinching

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
