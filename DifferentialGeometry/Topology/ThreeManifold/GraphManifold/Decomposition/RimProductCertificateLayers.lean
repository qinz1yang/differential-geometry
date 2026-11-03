module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Strong
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HandleEndOwner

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

theorem coverLayer_of_adaptedEdgeRim (Pr : PreparedGraphManifoldRows W E)
    (safe : SafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V) : CoverLayer W V A.edges A.circ :=
  coverLayer_of_links Pr.rows V vlink A.edges A.components A.circ A.circle

theorem verticalLayer_of_adaptedEdgeRim (Pr : PreparedGraphManifoldRows W E)
    (safe : SafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe) :
    VerticalLayer W A.edges A.circ :=
  verticalLayer_of_links Pr.rows A.edges A.components A.circ A.circle

theorem AdaptedEdgeRimWithLocalCorners.rim_target_subset {Pr : PreparedGraphManifoldRows W E}
    {safe : SafeNeighbourhoods Pr.rows} (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) :
    (A.rims.rimChart h b).target ⊆
      closure (safe.corner (A.labelled.edgeLink.endOfHandle h b)) :=
  subset_closure.trans ((A.rim_closure_in_safe h b).trans subset_closure)

theorem protectionLayer_of_adaptedEdgeRim (Pr : PreparedGraphManifoldRows W E)
    (safe : SafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    {V : VertexLayer W} {vlink : VertexModelLink Pr.rows V} {O : PortLayer W E V}
    (S : SeamLayer W V A.circ) {F : FaceLayer W E V S O}
    (sf : SeamFacesLink Pr.rows V vlink O S F safe.shared) :
    ProtectionLayer W E A.edges A.circ S A.rims where
  external_region_disjoint i := by
    rw [A.circle.region_eq]
    exact disjoint_collar_region Pr.rows i
  external_handle_disjoint i h := disjoint_collar_handle Pr.rows A.components i h
  external_edgeCircle_disjoint i e := disjoint_collar_edgeCircle Pr.rows A.components i e
  external_torusSeam_disjoint i c :=
    ((safe.shared_safe.off_external _ i).mono_left (sf.torus_target_subset c)).symm
  external_sphereSeam_disjoint i c :=
    ((safe.shared_safe.off_external _ i).mono_left (sf.sphere_target_subset c)).symm
  rim_external_disjoint h b i :=
    (safe.corner_off_external _ i).mono_left (A.rim_target_subset h b)
  rim_torusSeam_disjoint h b c :=
    (safe.corner_off_shared _ _).mono (A.rim_target_subset h b)
      (sf.torus_target_subset c)
  rim_sphereSeam_disjoint h b c :=
    (safe.corner_off_shared _ _).mono (A.rim_target_subset h b)
      (sf.sphere_target_subset c)
  sphereSeam_region_disjoint c := by
    rw [A.circle.region_eq]
    exact (safe.shared_safe.off_region _).mono_left (sf.sphere_target_subset c)
  sphereSeam_handle_disjoint c h :=
    (safe.shared_safe.off_edge _).mono (sf.sphere_target_subset c)
      (A.components.range_handle_subset_edgePiece h)

theorem cover_vertical_protection_of_adaptedEdgeRim (Pr : PreparedGraphManifoldRows W E)
    (safe : SafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V)
    (O : PortLayer W E V) (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Pr.rows V vlink O S F safe.shared) :
    CoverLayer W V A.edges A.circ ∧ VerticalLayer W A.edges A.circ ∧
      ProtectionLayer W E A.edges A.circ S A.rims :=
  ⟨coverLayer_of_adaptedEdgeRim Pr safe A V vlink, verticalLayer_of_adaptedEdgeRim Pr safe A,
    protectionLayer_of_adaptedEdgeRim Pr safe A S sf⟩

def strongCertificateOfLayersWithCorners (Pr : PreparedGraphManifoldRows W E)
    (safe : SafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V) (O : PortLayer W E V)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Pr.rows V vlink O S F safe.shared)
    (HE : HandleEndLayer W V A.edges F) (RR : RimRegionLayer W V A.edges A.circ HE A.rims)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) : StrongCertificate W E :=
  ⟨ofLayers V A.edges A.circ O S F HE A.rims Arc (coverLayer_of_adaptedEdgeRim Pr safe A V vlink)
      (verticalLayer_of_adaptedEdgeRim Pr safe A) RR (protectionLayer_of_adaptedEdgeRim Pr safe A S sf),
    ofLayers_rimProduct_iff.2 A.product⟩

section Identities

variable (Pr : PreparedGraphManifoldRows W E) (safe : SafeNeighbourhoods Pr.rows)
  (A : AdaptedEdgeRimWithLocalCorners Pr safe) (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V)
  (O : PortLayer W E V) (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
  (sf : SeamFacesLink Pr.rows V vlink O S F safe.shared)
  (HE : HandleEndLayer W V A.edges F) (RR : RimRegionLayer W V A.edges A.circ HE A.rims)
  (Arc : ArcLayer W A.edges A.circ F HE A.rims)

theorem strongCertificateOfLayersWithCorners_certificate_eq (Cv : CoverLayer W V A.edges A.circ)
    (Vt : VerticalLayer W A.edges A.circ) (Pt : ProtectionLayer W E A.edges A.circ S A.rims) :
    (strongCertificateOfLayersWithCorners Pr safe A V vlink O S F sf HE RR Arc).1 =
      ofLayers V A.edges A.circ O S F HE A.rims Arc Cv Vt RR Pt :=
  rfl

theorem strongCertificateOfLayersWithCorners_rimProduct :
    (strongCertificateOfLayersWithCorners Pr safe A V vlink O S F sf HE RR Arc).1.RimProduct :=
  (strongCertificateOfLayersWithCorners Pr safe A V vlink O S F sf HE RR Arc).2

theorem strongCertificateOfLayersWithCorners_circ :
    (strongCertificateOfLayersWithCorners Pr safe A V vlink O S F sf HE RR Arc).1.circ = A.circ :=
  rfl

theorem strongCertificateOfLayersWithCorners_handle (h : Fin A.edges.handleCount) :
    (strongCertificateOfLayersWithCorners Pr safe A V vlink O S F sf HE RR Arc).1.handle h =
      A.edges.handle h :=
  rfl

theorem strongCertificateOfLayersWithCorners_rimChart (h : Fin A.edges.handleCount) (b : Bool) :
    (strongCertificateOfLayersWithCorners Pr safe A V vlink O S F sf HE RR Arc).1.rimChart h b =
      A.rims.rimChart h b :=
  rfl

theorem strongCertificateOfLayersWithCorners_vertex (k : Fin V.vertexCount) :
    (strongCertificateOfLayersWithCorners Pr safe A V vlink O S F sf HE RR Arc).1.vertex k =
      Pr.rows.rowVertex (vlink.index k) :=
  vlink.vertex_eq k

theorem strongCertificateOfLayersWithCorners_handle_range (h : Fin A.edges.handleCount) :
    range ((strongCertificateOfLayersWithCorners Pr safe A V vlink O S F sf HE RR Arc).1.handle h).map =
      Pr.rows.edge.wholeComponent
        (Pr.rows.edgeModels.componentEquiv (.inl (A.labelled.edgeLink.handleEquiv h))) := by
  rw [A.components_eq]
  exact A.components.handle_whole h

theorem strongCertificateOfLayersWithCorners_edgeCircle_range (j : Fin A.edges.edgeCircleCount) :
    range ((strongCertificateOfLayersWithCorners Pr safe A V vlink O S F sf HE RR Arc).1.edgeCircle
        j).piece.map =
      Pr.rows.edge.wholeComponent
        (Pr.rows.edgeModels.componentEquiv (.inr (A.labelled.edgeLink.circleEquiv j))) := by
  rw [A.components_eq]
  exact A.components.circle_whole j

theorem strongCertificateOfLayersWithCorners_region :
    (strongCertificateOfLayersWithCorners Pr safe A V vlink O S F sf HE RR Arc).1.circ.region =
      Pr.rows.circle.region :=
  A.circle.region_eq

theorem strongCertificateOfLayersWithCorners_handleEnd_index (h : Fin A.edges.handleCount) (b : Bool) :
    vlink.index ((strongCertificateOfLayersWithCorners Pr safe A V vlink O S F sf HE RR Arc).1.handleEnd
      h b) = A.labelled.handleEndOwner h b :=
  A.handleEnd_index_eq vlink HE h b

end Identities

theorem exists_strongCertificate_of_layers_with_corners (Pr : PreparedGraphManifoldRows W E)
    (safe : SafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V) (O : PortLayer W E V)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Pr.rows V vlink O S F safe.shared)
    (HE : HandleEndLayer W V A.edges F) (RR : RimRegionLayer W V A.edges A.circ HE A.rims)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) : Nonempty (StrongCertificate W E) :=
  ⟨strongCertificateOfLayersWithCorners Pr safe A V vlink O S F sf HE RR Arc⟩

theorem strongCertificateOfLayersWithCorners_toPrepared (Pr : Prepared W E)
    (safe : SafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimData Pr safe)
    (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V) (O : PortLayer W E V)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Pr.rows V vlink O S F safe.shared)
    (HE : HandleEndLayer W V A.edges F) (RR : RimRegionLayer W V A.edges A.circ HE A.rims)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) :
    strongCertificateOfLayersWithCorners Pr.toGraphManifoldRows safe A.toAdaptedEdgeRim V vlink O S F sf HE RR Arc =
      strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
