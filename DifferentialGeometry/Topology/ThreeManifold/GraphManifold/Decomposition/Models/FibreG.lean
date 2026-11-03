module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Landing

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def DecompositionCertificate.EdgeCircleFibreCompatible
    {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}
    (D : DecompositionCertificate W E) : Prop :=
  ∀ e (z : Circle), ∃ b : D.circ.Base,
    (D.edgeCircle e).piece.map ''
        {q | (𝓡∂ 3).IsBoundaryPoint q ∧ (D.edgeCircle e).proj q = z} =
      Subtype.val '' (D.circ.proj ⁻¹' {b})

namespace Decomposition

theorem strongCertificateOfAdapted_edgeCircleFibreCompatible
    {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}
    (Pr : PreparedGraphManifoldRows W E) (safe : SafeNeighbourhoods Pr.rows)
    (A : AdaptedEdgeRimWithLocalCorners Pr safe) :
    (strongCertificateOfAdapted Pr safe A).1.EdgeCircleFibreCompatible := by
  change ∀ e : Fin A.edges.edgeCircleCount, ∀ z : Circle,
    ∃ b : A.circ.Base, (A.edges.edgeCircle e).piece.map ''
    {q | (𝓡∂ 3).IsBoundaryPoint q ∧ (A.edges.edgeCircle e).proj q = z} =
      Subtype.val '' (A.circ.proj ⁻¹' {b})
  intro e z
  let c := Pr.rows.edgeModels.circleBase (A.components.circleEquiv e) z
  have hc : c ∈ Pr.rows.edge.cbase := by
    apply Component.subset
    rw [← Pr.rows.edgeModels.circleBase_range]
    exact mem_range_self z
  obtain ⟨x, hx⟩ := Pr.rows.circle.fibre_nonempty (Pr.rows.junctions.rimBase c)
  have hxr : x ∈ Pr.rows.edge.rim c := by
    rw [Pr.rows.junctions.rim_fibre c hc]
    exact hx
  have hxd : x ∈ (A.circ.domain : Set W.Carrier) := by
    apply A.circ.region_subset_domain
    rw [A.circle.region_eq]
    exact Pr.rows.vertical_subset_region
      (Pr.rows.edge.rim_subset_vertical hc hxr)
  obtain ⟨b, hb⟩ := A.circle.exists_fibre_eq hx hxd
  refine ⟨b, ?_⟩
  have hr : (A.edges.edgeCircle e).piece.map ''
      {q | (𝓡∂ 3).IsBoundaryPoint q ∧ (A.edges.edgeCircle e).proj q = z} =
        Pr.rows.edge.rim c := by
    simpa only [and_comm] using A.components.circle_rim e z
  rw [hr, Pr.rows.junctions.rim_fibre c hc]
  exact hb.symm

end Decomposition
end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
