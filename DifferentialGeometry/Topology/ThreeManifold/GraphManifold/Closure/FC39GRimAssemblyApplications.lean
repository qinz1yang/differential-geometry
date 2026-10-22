import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GRimAssembly

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem exists_adaptedEdgeRimDataV2_of_prepared_GRIM (Pr : FC39Prepared W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) : Nonempty (AdaptedEdgeRimDataV2 Pr.toV2 safe) :=
  exists_adaptedEdgeRimDataV2_GRIM Pr.toV2 safe

theorem exists_adaptedEdgeRimDataV2_rim_in_safe_GRIM (Pr : FC39PreparedV2 W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) :
    ∃ A : AdaptedEdgeRimDataV2 Pr safe,
      (∀ h b, (A.rims.rimChart h b).target ⊆ safe.corner (A.labelled.edgeLink.endOfHandle h b)) ∧
      Subtype.val '' (A.circ.proj ⁻¹' symmDiff {c | A.circ.rounding c ≤ 0} A.circ.cornerBase) ⊆
        ⋃ e, safe.corner e := by
  obtain ⟨A⟩ := exists_adaptedEdgeRimDataV2_GRIM Pr safe
  exact ⟨A, A.rim_in_safe, A.rounding_in_safe⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
