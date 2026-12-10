module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra

public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metricCovDeriv_succ_apply [IsManifold I 2 M]
    (g h : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    metricCovDeriv (I := I) g h (j + 1) x =
      totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (j + 2)
        (leviCivitaConnection (I := I) h) (metricCovDeriv (I := I) g h j) x := by
  have : metricCovDeriv (I := I) g h (j + 1) x =
      metricCovDerivStep (I := I) h j (metricCovDeriv (I := I) g h j) x := rfl
  rw [this, metricCovDerivStep_apply]


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
