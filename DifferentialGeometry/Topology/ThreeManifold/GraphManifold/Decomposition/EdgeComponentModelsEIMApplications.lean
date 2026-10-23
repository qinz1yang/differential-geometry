import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeComponentModelsEIM
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereEdge
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeBundle

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem sphereEdge_interval_product_EIM (i : Fin sphereEdgeModels.intervalCount) :
    ∃ H : EdgeHandle sphereW, range H.map =
        sphereEdgeBundle.wholeComponent (sphereEdgeModels.componentEquiv (.inl i)) ∧
      (∀ w t, ∃ hx : H.map (w, t) ∈ sphereEdgeBundle.source,
        sphereEdgeBundle.proj ⟨H.map (w, t), hx⟩ = sphereEdgeModels.intervalBase i t) ∧
      (∀ t, range (fun w => H.map (w, t)) =
        sphereEdgeBundle.disk (sphereEdgeModels.intervalBase i t)) ∧
      (∀ t, (fun w => H.map (w, t)) '' diskRim =
        sphereEdgeBundle.rim (sphereEdgeModels.intervalBase i t)) :=
  sphereEdgeBundle.edge_interval_product_EIM (sphereEdgeModels.intervalBase i)
    (sphereEdgeModels.intervalBase_embedding i) (sphereEdgeModels.componentEquiv (.inl i))
    (sphereEdgeModels.intervalBase_range i)

theorem sphereEdgeBundle_models_EIM : Nonempty (EdgeComponentModels sphereEdgeBundle) :=
  sphereEdgeBundle.exists_edgeComponentModels_EIM

theorem radialEdgeBundle_models_EIM :
    Nonempty (EdgeComponentModels X135Radial.radialEdgeBundle) :=
  X135Radial.radialEdgeBundle.exists_edgeComponentModels_EIM

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
