module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Metric

variable {G X : Type*} [Group G]
  [MetricSpace X] [ProperSpace X] [MulAction G X]

theorem finite_setOf_dist_smul_le [ProperlyDiscontinuousSMul G X] (x : X) (R : ℝ) :
    {g : G | dist (g • x) x ≤ R}.Finite := by
  by_cases hR : 0 ≤ R
  · have h := (inferInstance : ProperlyDiscontinuousSMul G X).finite_disjoint_inter_image
      (K := Metric.closedBall x R) (L := Metric.closedBall x R)
      (isCompact_closedBall x R) (isCompact_closedBall x R)
    refine h.subset ?_
    intro g hg
    exact ⟨g • x, ⟨x, Metric.mem_closedBall_self hR, rfl⟩, Metric.mem_closedBall.mpr hg⟩
  · rw [show {g : G | dist (g • x) x ≤ R} = ∅ by
      ext g
      exact iff_false_intro fun hg => (not_le_of_gt (lt_of_not_ge hR)) (dist_nonneg.trans hg)]
    exact Set.finite_empty

variable [TopologicalSpace G]

theorem isCompact_setOf_dist_smul_le_of_properlyDiscontinuous
    [ProperlyDiscontinuousSMul G X] (x : X) (R : ℝ) :
    IsCompact {g : G | dist (g • x) x ≤ R} :=
  (finite_setOf_dist_smul_le x R).isCompact

theorem isCompact_setOf_dist_smul_le [ProperSMul G X] (x : X) (R : ℝ) :
    IsCompact {g : G | dist (g • x) x ≤ R} := by
  have h := ProperSMul.isCompact_setOfPred_inter_nonempty
    (G := G) (U := ({x} : Set X)) (V := Metric.closedBall x R)
    isCompact_singleton (isCompact_closedBall x R)
  convert h using 1
  ext g
  simp [Metric.mem_closedBall]

end DifferentialGeometry.Geometry.Metric
