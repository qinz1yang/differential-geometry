module

public import DifferentialGeometry.Geometry.Metric.StageStepBall
public import DifferentialGeometry.Analysis.Calculus.AdjustmentFactorization
public import DifferentialGeometry.Analysis.Calculus.AdjustmentStepPointwise
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageStepPoint

public section

set_option autoImplicit false

open Filter Set Metric
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {X : Type*}

theorem stage_step_contDiffAt_point (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (S : Set H) (sel : H → X) (ρ : X → ℝ) (Pst : H → H) (ψ : H → ℝ) {sg E : ℝ} (hsg : 0 < sg)
    (hE : E ≤ 3 * sg / 10)
    (hPsm : ∀ x ∈ S, ∀ z ∈ ball x (sg * ρ (sel x)), ContDiffAt ℝ ∞ Pst z)
    (F f : X → H) {p : X} (hρp : 0 < ρ p)
    (hloc : f p ∈ tsupport ψ → Q.starProjection (F p) ∈ S)
    (hratio : ∀ x ∈ S, ∀ q, Q.starProjection (F q) = x →
      3 / 5 * ρ q ≤ ρ (sel x) ∧ ρ (sel x) ≤ 5 / 3 * ρ q)
    (hprior : ‖f p - F p‖ ≤ E * ρ p) (hψsm : f p ∈ tsupport ψ → ContDiffAt ℝ ∞ ψ (f p)) :
    ContDiffAt ℝ ∞ (adjustmentMap Q Pst ψ) (f p) := by
  by_cases hp : f p ∈ tsupport ψ
  · have hxS := hloc hp
    exact adjustmentMap_contDiffAt_of_contDiffAt_projection Q
      (hPsm _ hxS _ (DifferentialGeometry.Geometry.Metric.stage_step_mem_ball Q S sel ρ hsg hE F f hρp hxS hratio hprior))
      (hψsm hp)
  · exact adjustmentMap_contDiffAt_of_notMem Q Pst hp

end DifferentialGeometry.Geometry.Collapse
