import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CoverVerticalProtection
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FixOwner
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProductCertificate

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

def strongCertificateOfLayers (Pr : Prepared W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimData Pr safe)
    (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V) (O : PortLayer W E V)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Pr.rows V vlink O S F safe.shared)
    (HE : HandleEndLayer W V A.edges F) (RR : RimRegionLayer W V A.edges A.circ HE A.rims)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) : StrongCertificate W E :=
  ⟨ofLayers V A.edges A.circ O S F HE A.rims Arc (coverLayer_of_adapted Pr safe A V vlink)
      (verticalLayer_of_adapted Pr safe A) RR (protectionLayer_of_adapted Pr safe A S sf),
    ofLayers_rimProduct_iff.2 A.product⟩

section Identities

variable (Pr : Prepared W E) (safe : ProducerSafeNeighbourhoods Pr.rows)
  (A : AdaptedEdgeRimData Pr safe) (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V)
  (O : PortLayer W E V) (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
  (sf : SeamFacesLink Pr.rows V vlink O S F safe.shared)
  (HE : HandleEndLayer W V A.edges F) (RR : RimRegionLayer W V A.edges A.circ HE A.rims)
  (Arc : ArcLayer W A.edges A.circ F HE A.rims)

theorem strongCertificateOfLayers_GCVP_val (Cv : CoverLayer W V A.edges A.circ)
    (Vt : VerticalLayer W A.edges A.circ) (Pt : ProtectionLayer W E A.edges A.circ S A.rims) :
    (strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc).1 =
      ofLayers V A.edges A.circ O S F HE A.rims Arc Cv Vt RR Pt :=
  rfl

theorem strongCertificateOfLayers_GCVP_rimProduct :
    (strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc).1.RimProduct :=
  (strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc).2

theorem strongCertificateOfLayers_GCVP_circ :
    (strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc).1.circ = A.circ :=
  rfl

theorem strongCertificateOfLayers_GCVP_handle (h : Fin A.edges.handleCount) :
    (strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc).1.handle h =
      A.edges.handle h :=
  rfl

theorem strongCertificateOfLayers_GCVP_rimChart (h : Fin A.edges.handleCount) (b : Bool) :
    (strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc).1.rimChart h b =
      A.rims.rimChart h b :=
  rfl

theorem strongCertificateOfLayers_GCVP_vertex (k : Fin V.vertexCount) :
    (strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc).1.vertex k =
      Pr.rows.rowVertex (vlink.index k) :=
  vlink.vertex_eq k

theorem strongCertificateOfLayers_GCVP_handle_whole (h : Fin A.edges.handleCount) :
    range ((strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc).1.handle h).map =
      Pr.rows.edge.wholeComponent
        (Pr.rows.edgeModels.componentEquiv (.inl (A.labelled.edgeLink.handleEquiv h))) := by
  rw [A.components_eq]
  exact A.components.handle_whole h

theorem strongCertificateOfLayers_GCVP_edgeCircle_whole (j : Fin A.edges.edgeCircleCount) :
    range ((strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc).1.edgeCircle
        j).piece.map =
      Pr.rows.edge.wholeComponent
        (Pr.rows.edgeModels.componentEquiv (.inr (A.labelled.edgeLink.circleEquiv j))) := by
  rw [A.components_eq]
  exact A.components.circle_whole j

theorem strongCertificateOfLayers_GCVP_region :
    (strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc).1.circ.region =
      Pr.rows.circle.region :=
  A.circle.region_eq

theorem strongCertificateOfLayers_GCVP_handleEnd_index (h : Fin A.edges.handleCount) (b : Bool) :
    vlink.index ((strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc).1.handleEnd
      h b) = A.labelled.handleEndOwner h b :=
  A.handleEnd_index_eq vlink HE h b

end Identities

theorem exists_strongCertificate_of_layers (Pr : Prepared W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimData Pr safe)
    (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V) (O : PortLayer W E V)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Pr.rows V vlink O S F safe.shared)
    (HE : HandleEndLayer W V A.edges F) (RR : RimRegionLayer W V A.edges A.circ HE A.rims)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) : Nonempty (StrongCertificate W E) :=
  ⟨strongCertificateOfLayers Pr safe A V vlink O S F sf HE RR Arc⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
