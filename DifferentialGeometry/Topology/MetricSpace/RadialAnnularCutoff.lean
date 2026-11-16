module

public import DifferentialGeometry.Analysis.Calculus.AnnularCutoff
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Topology.MetricSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hasCompactSupport_annularCutoff_comp_radial [ProperSpace M] {φ : ℝ → ℝ}
    (hzero : ∀ t, 1 ≤ t → φ t = 0) (p : M) {η : M → ℝ} {e : ℝ}
    (hclose : ∀ x, |η x - dist x p| < e) :
    HasCompactSupport (fun x => annularCutoff φ (η x)) := by
  refine HasCompactSupport.intro (isCompact_closedBall p (9 / 10 + e)) fun x hx => ?_
  apply annularCutoff_eq_zero_of_not_mem hzero
  intro h
  apply hx
  have h' := abs_lt.mp (hclose x)
  rw [Metric.mem_closedBall]
  linarith [h.2]

end DifferentialGeometry.Topology.MetricSpace
