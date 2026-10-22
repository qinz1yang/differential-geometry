import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainTransport74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39CarrierTransportEmpty74

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem ClosedModel.boundary_empty_R74 {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : ClosedModel W g) :
    W.model.boundary W.Carrier = ∅ := by
  rw [← M.ψ.image_boundary (by simp), ModelWithCorners.Boundaryless.boundary_eq_empty,
    image_empty]

def ClosedModel.cusp_R74 {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    (M : ClosedModel W g) : CuspCores W (BoundaryTori.empty W) :=
  CuspCores.ofBoundaryEmpty74 M.boundary_empty_R74

theorem closedMember_cusp_R74 {W : CompactCarrier.{u}}
    (g : SmoothRiemannianMetric W.model W.Carrier) (h : ClosedMemberFacts W) :
    Nonempty (CuspCores W (BoundaryTori.empty W)) ∧
      ∀ M : ClosedModel W g,
        M.cusp_R74.ports = (CuspCores.ofBoundaryEmpty74 h.boundary_empty).ports :=
  ⟨⟨CuspCores.ofBoundaryEmpty74 h.boundary_empty⟩, fun _ => rfl⟩

end DifferentialGeometry.Geometry.Collapse
