module

public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SphericalTransitionBridge

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.Surgery

attribute [local instance] threeBallChartedSpace threeBall_isManifold

theorem threeBall_isInteriorPoint_zero : (𝓡∂ 3).IsInteriorPoint (0 : ThreeBall) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  have hb : (0 : ThreeBall) ∈ (𝓡∂ 3).boundary ThreeBall := h
  rw [threeBall_boundary_eq_sphere] at hb
  obtain ⟨y, hy⟩ := hb
  have hy1 : (y : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have h2 := congrArg (fun z : ThreeBall => (z : EuclideanSpace ℝ (Fin 3))) hy
    simp only [sphereToThreeBall, ContinuousMap.coe_mk] at h2
    simpa using h2
  have hy2 : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using y.2
  rw [hy1, norm_zero] at hy2
  exact absurd hy2.symm (by norm_num)

end DifferentialGeometry.Topology.Manifold
