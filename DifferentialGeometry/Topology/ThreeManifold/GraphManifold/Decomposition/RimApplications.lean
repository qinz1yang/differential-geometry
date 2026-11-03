module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Rim

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem exists_adaptedEdgeRimData_of_prepared (Pr : Prepared W E)
    (safe : SafeNeighbourhoods Pr.rows) : Nonempty (AdaptedEdgeRimWithLocalCorners Pr.toGraphManifoldRows safe) :=
  exists_adaptedEdgeRimData Pr.toGraphManifoldRows safe

theorem exists_adaptedEdgeRimData_rim_in_safe (Pr : PreparedGraphManifoldRows W E)
    (safe : SafeNeighbourhoods Pr.rows) :
    ∃ A : AdaptedEdgeRimWithLocalCorners Pr safe,
      (∀ h b, (A.rims.rimChart h b).target ⊆ safe.corner (A.labelled.edgeLink.endOfHandle h b)) ∧
      Subtype.val '' (A.circ.proj ⁻¹' symmDiff {c | A.circ.rounding c ≤ 0} A.circ.cornerBase) ⊆
        ⋃ e, safe.corner e := by
  obtain ⟨A⟩ := exists_adaptedEdgeRimData Pr safe
  exact ⟨A, A.rim_in_safe, A.rounding_in_safe⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
