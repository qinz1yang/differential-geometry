module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Closed
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersAdapted
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Landing
public import DifferentialGeometry.Geometry.Collapse.Fibration.BaseImages
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainWitness

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology
universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def DecompositionCertificate.EdgeCircleFibreCompatible
    {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    (D : DecompositionCertificate W E) : Prop :=
  ∀ e (z : Circle), ∃ b : D.circ.Base,
    (D.edgeCircle e).piece.map ''
        {q | (𝓡∂ 3).IsBoundaryPoint q ∧ (D.edgeCircle e).proj q = z} =
      Subtype.val '' (D.circ.proj ⁻¹' {b})

namespace Decomposition

theorem strongCertificateOfAdapted_edgeCircleFibreCompatible
    {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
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

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

def spherePrepared : PreparedGraphManifoldRows sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) :=
  (exists_prepared (sphereRowsW sphereJunctions)).choose

theorem spherePrepared_rows : spherePrepared.rows = sphereRowsW sphereJunctions :=
  (exists_prepared (sphereRowsW sphereJunctions)).choose_spec

def sphereSafe : SafeNeighbourhoods spherePrepared.rows :=
  (exists_safeNeighbourhoods spherePrepared.rows).some

def sphereAdapted : AdaptedEdgeRimWithLocalCorners spherePrepared sphereSafe :=
  (exists_adaptedEdgeRimData spherePrepared sphereSafe).some

def sphereVertices : VertexLayer sphereW :=
  (exists_vertexLayer_portLayer spherePrepared.rows).choose

def sphereVertexLink : VertexModelLink spherePrepared.rows sphereVertices :=
  (exists_vertexLayer_portLayer spherePrepared.rows).choose_spec.choose

def spherePorts : PortLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) sphereVertices :=
  (exists_vertexLayer_portLayer spherePrepared.rows).choose_spec.choose_spec.choose

theorem spherePortLink : PortModelLink spherePrepared.rows sphereVertexLink
  spherePorts :=
  (exists_vertexLayer_portLayer spherePrepared.rows).choose_spec.choose_spec.choose_spec

def sphereSeams : SeamLayer sphereW sphereVertices sphereAdapted.circ :=
  (exists_seams_faces spherePrepared.rows sphereVertices sphereVertexLink
    sphereAdapted.circ spherePorts spherePortLink
    sphereSafe.shared sphereSafe.shared_safe).choose

def sphereFaces : FaceLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) sphereVertices
  sphereSeams spherePorts :=
  (exists_seams_faces spherePrepared.rows sphereVertices sphereVertexLink
    sphereAdapted.circ spherePorts spherePortLink
    sphereSafe.shared sphereSafe.shared_safe).choose_spec.choose

def sphereSeamFacesLink : SeamFacesLink spherePrepared.rows sphereVertices
  sphereVertexLink spherePorts sphereSeams sphereFaces sphereSafe.shared :=
  (exists_seams_faces spherePrepared.rows sphereVertices sphereVertexLink
    sphereAdapted.circ spherePorts spherePortLink
    sphereSafe.shared sphereSafe.shared_safe).choose_spec.choose_spec.some

def sphereArcs : ArcLayer sphereW sphereAdapted.edges sphereAdapted.circ
  sphereFaces
    (sphereAdapted.handleEndLayer sphereVertexLink sphereSeamFacesLink)
      sphereAdapted.rims :=
  (exists_arcLayer spherePrepared sphereSafe sphereAdapted
    sphereVertices sphereVertexLink spherePorts sphereSeams sphereFaces
    sphereSeamFacesLink (sphereAdapted.handleEndLayer sphereVertexLink
    sphereSeamFacesLink)).some

def sphereCertificate : StrongCertificate sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) :=
  strongCertificateOfAdapted spherePrepared sphereSafe sphereAdapted

theorem sphereCertificate_eq_strongCertificateOfRemainingLabelled : sphereCertificate =
    strongCertificateOfRemainingLabelled spherePrepared.rows
      spherePrepared.globalFaces sphereSafe sphereVertices sphereVertexLink
      spherePorts sphereAdapted sphereSeams sphereFaces sphereSeamFacesLink
      sphereArcs := rfl

theorem sphereRows : Nonempty (StrongCertificate sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW)) :=
  exists_strongCertificate_of_rows (sphereRowsW sphereJunctions)

theorem sphereCertificate_circ : sphereCertificate.1.circ = sphereAdapted.circ := rfl

theorem sphereCertificate_region :
    sphereCertificate.1.circ.region = (sphereRowsW sphereJunctions).circle.region := by
  change sphereAdapted.circ.region = _
  rw [sphereAdapted.circle.region_eq, spherePrepared_rows]

theorem sphereCertificate_handleCount : sphereCertificate.1.handleCount =
  sphereAdapted.edges.handleCount := rfl

theorem sphereCertificate_edgeCircleCount :
    sphereCertificate.1.edgeCircleCount = sphereAdapted.edges.edgeCircleCount := rfl

theorem sphereCertificate_handle (h : Fin sphereAdapted.edges.handleCount) :
    sphereCertificate.1.handle h = sphereAdapted.edges.handle h := rfl

theorem sphereCertificate_edgeCircle (j : Fin sphereAdapted.edges.edgeCircleCount) :
    sphereCertificate.1.edgeCircle j = sphereAdapted.edges.edgeCircle j := rfl

theorem sphereCertificate_rimChart (h : Fin sphereAdapted.edges.handleCount) (b : Bool) :
    sphereCertificate.1.rimChart h b = sphereAdapted.rims.rimChart h b := rfl

theorem sphereCertificate_handleCorner (h : Fin sphereAdapted.edges.handleCount) (b :
  Bool) :
    sphereCertificate.1.handleCorner h b = sphereAdapted.rims.handleCorner h b := rfl

theorem sphereCertificate_handle_whole (h : Fin sphereAdapted.edges.handleCount) :
    range (sphereCertificate.1.handle h).map = spherePrepared.rows.edge.wholeComponent
      (spherePrepared.rows.edgeModels.componentEquiv (.inl
        (sphereAdapted.components.handleEquiv h))) :=
  sphereAdapted.components.handle_whole h

theorem sphereCertificate_circle_whole (j : Fin sphereAdapted.edges.edgeCircleCount) :
    range (sphereCertificate.1.edgeCircle j).piece.map =
      spherePrepared.rows.edge.wholeComponent
      (spherePrepared.rows.edgeModels.componentEquiv (.inr
        (sphereAdapted.components.circleEquiv j))) :=
  sphereAdapted.components.circle_whole j

theorem sphereCertificate_disk (h : Fin sphereAdapted.edges.handleCount) (t : Icc (0 : ℝ)
  1) :
    range (fun w => (sphereCertificate.1.handle h).map (w, t)) =
      spherePrepared.rows.edge.disk (spherePrepared.rows.edgeModels.intervalBase
        (sphereAdapted.components.handleEquiv h) t) :=
  sphereAdapted.components.handle_disk h t

theorem sphereCertificate_rim (h : Fin sphereAdapted.edges.handleCount) (t : Icc (0 : ℝ)
  1) :
    (fun w => (sphereCertificate.1.handle h).map (w, t)) '' diskRim =
      spherePrepared.rows.edge.rim (spherePrepared.rows.edgeModels.intervalBase
        (sphereAdapted.components.handleEquiv h) t) :=
  sphereAdapted.components.handle_rim h t

theorem sphereCertificate_endDisk (h : Fin sphereAdapted.edges.handleCount) (b : Bool) :
    (sphereCertificate.1.handle h).endDisk b = spherePrepared.rows.edge.disk
      (sphereAdapted.components.endOfHandle h b).1 :=
  sphereAdapted.components.endDisk_eq h b

theorem sphereCertificate_endOfHandle_eq_labelled_endOfCorner (h : Fin sphereAdapted.edges.handleCount) (b :
  Bool) :
    sphereAdapted.components.endOfHandle h b = sphereAdapted.labelled.endOfCorner
      (sphereCertificate.1.handleCorner h b) := by
  rw [← sphereAdapted.components_eq]
  exact sphereAdapted.labelled.handleEnd_eq_endOfCorner h b

theorem sphereCertificate_rimProduct : sphereCertificate.1.RimProduct :=
  sphereCertificate.2

theorem sphereCertificate_fibre : sphereCertificate.1.EdgeCircleFibreCompatible :=
  strongCertificateOfAdapted_edgeCircleFibreCompatible _ _ _

theorem sphereCertificate_twoHandles : sphereCertificate.1.handleCount = 2 := by
  have h := Fintype.card_congr sphereAdapted.components.handleEquiv
  simp only [Fintype.card_fin] at h
  change sphereAdapted.edges.handleCount = 2
  rw [h, spherePrepared_rows]
  rfl

theorem sphereCertificate_zeroEdgeCircles : sphereCertificate.1.edgeCircleCount = 0 := by
  have h := Fintype.card_congr sphereAdapted.components.circleEquiv
  simp only [Fintype.card_fin] at h
  change sphereAdapted.edges.edgeCircleCount = 0
  rw [h, spherePrepared_rows]
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
