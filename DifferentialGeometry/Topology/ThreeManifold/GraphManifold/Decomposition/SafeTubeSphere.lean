import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeCircleTube
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersAdapted

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem CircleBundle.isCompact_region_GSAFE {W : CompactCarrier.{u}} (R : CircleBundle W) :
    IsCompact R.region :=
  R.isCompact_tube_GSAFE R.cbase_compact

theorem sphere_isCompact_region_GSAFE :
    IsCompact (spherePreparedW sphereJunctions).rows.circle.region :=
  CircleBundle.isCompact_region_GSAFE _

theorem sphere_cornerTube_closure_subset_GSAFE
    (e : (spherePreparedW sphereJunctions).rows.edge.EdgeEnd) :
    ∃ V : Set (spherePreparedW sphereJunctions).rows.circle.Base, IsOpen V ∧
      (spherePreparedW sphereJunctions).rows.junctions.rimBase e.1 ∈ V ∧
      V ⊆ (spherePreparedW sphereJunctions).rows.labelledTubes.base e ∧
      closure ((spherePreparedW sphereJunctions).rows.circle.tube V) ⊆
        (spherePreparedW sphereJunctions).rows.circle.tube
          ((spherePreparedW sphereJunctions).rows.labelledTubes.base e) := by
  obtain ⟨V, hV, hc, hsub, hcl⟩ :=
    (spherePreparedW sphereJunctions).rows.circle.exists_tube_closure_subset_GSAFE
      ((spherePreparedW sphereJunctions).rows.junctions.rimBase e.1) isOpen_univ
      (subset_univ _) ((spherePreparedW sphereJunctions).rows.labelledTubes.base e).isOpen
      ((spherePreparedW sphereJunctions).rows.labelledTubes.rimBase_mem e)
  exact ⟨V, hV, hc, hsub, hcl.trans inter_subset_right⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
