module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeComponentModelExistence
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereEdge
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeBundle

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem sphereEdge_interval_product (i : Fin sphereEdgeModels.intervalCount) :
    ∃ H : EdgeHandle sphereW, range H.map =
        sphereEdgeBundle.wholeComponent (sphereEdgeModels.componentEquiv (.inl i)) ∧
      (∀ w t, ∃ hx : H.map (w, t) ∈ sphereEdgeBundle.source,
        sphereEdgeBundle.proj ⟨H.map (w, t), hx⟩ = sphereEdgeModels.intervalBase i t) ∧
      (∀ t, range (fun w => H.map (w, t)) =
        sphereEdgeBundle.disk (sphereEdgeModels.intervalBase i t)) ∧
      (∀ t, (fun w => H.map (w, t)) '' diskRim =
        sphereEdgeBundle.rim (sphereEdgeModels.intervalBase i t)) :=
  sphereEdgeBundle.edge_interval_product (sphereEdgeModels.intervalBase i)
    (sphereEdgeModels.intervalBase_embedding i) (sphereEdgeModels.componentEquiv (.inl i))
    (sphereEdgeModels.intervalBase_range i)

theorem sphereEdgeBundle_models : Nonempty (EdgeComponentModels sphereEdgeBundle) :=
  sphereEdgeBundle.exists_edgeComponentModels

theorem radialEdgeBundle_models :
    Nonempty (EdgeComponentModels Models.RadialEdgeBundle.radialEdgeBundle) :=
  Models.RadialEdgeBundle.radialEdgeBundle.exists_edgeComponentModels

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
