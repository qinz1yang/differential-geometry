module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Length
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Defs

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lCost_eq_lRegularizedCostC1
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (x y : M)
    (tau : ℝ) (htau : 0 ≤ tau) :
    lCost S T x y tau = lRegularizedCostC1 S T 0 (Real.sqrt tau) x y := by
  unfold lCost lRegularizedCostC1
  simp_rw [lLength_squareRootReparametrization_eq_lRegularizedAction S T _ tau htau]

end DifferentialGeometry.RicciFlow.Perelman
