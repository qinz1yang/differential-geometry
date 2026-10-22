import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GStrongAssemblyV2
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GHandleEndRimV2
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GSafeNeighbourhoods
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GVertexPortLayers

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

def strongCertificateOfRemaining_GFIN (Rw : FC39RowsV2 W E) (GF : GlobalFaceFunctionsV2 Rw)
    (safe : ProducerSafeNeighbourhoods Rw) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
    (O : PortLayer W E V) (A : AdaptedEdgeRimDataV2 ⟨Rw, GF⟩ safe)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Rw V vlink O S F safe.shared) (HE : HandleEndLayer W V A.edges F)
    (hHE : ∀ h b, vlink.index (HE.handleEnd h b) = A.labelled.handleEndOwner h b)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) : StrongCertificate W E :=
  strongCertificateOfLayers_GGFF ⟨Rw, GF⟩ safe A V vlink O S F sf HE
    (rimRegionLayer_of_labelled_GGFF ⟨Rw, GF⟩ safe A V vlink HE hHE) Arc

theorem strongCertificateOfRemaining_GFIN_eq (Rw : FC39RowsV2 W E) (GF : GlobalFaceFunctionsV2 Rw)
    (safe : ProducerSafeNeighbourhoods Rw) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
    (O : PortLayer W E V) (A : AdaptedEdgeRimDataV2 ⟨Rw, GF⟩ safe)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Rw V vlink O S F safe.shared) (HE : HandleEndLayer W V A.edges F)
    (hHE : ∀ h b, vlink.index (HE.handleEnd h b) = A.labelled.handleEndOwner h b)
    (RR : RimRegionLayer W V A.edges A.circ HE A.rims)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) :
    strongCertificateOfRemaining_GFIN Rw GF safe V vlink O A S F sf HE hHE Arc =
      strongCertificateOfLayers_GGFF ⟨Rw, GF⟩ safe A V vlink O S F sf HE RR Arc :=
  rfl

theorem strongCertificateOfRemaining_GFIN_handleEnd_index (Rw : FC39RowsV2 W E)
    (GF : GlobalFaceFunctionsV2 Rw) (safe : ProducerSafeNeighbourhoods Rw) (V : VertexLayer W)
    (vlink : VertexModelLink Rw V) (O : PortLayer W E V) (A : AdaptedEdgeRimDataV2 ⟨Rw, GF⟩ safe)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Rw V vlink O S F safe.shared) (HE : HandleEndLayer W V A.edges F)
    (hHE : ∀ h b, vlink.index (HE.handleEnd h b) = A.labelled.handleEndOwner h b)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) (h : Fin A.edges.handleCount) (b : Bool) :
    vlink.index ((strongCertificateOfRemaining_GFIN Rw GF safe V vlink O A S F sf HE hHE
      Arc).1.handleEnd h b) = A.labelled.handleEndOwner h b :=
  hHE h b

def strongCertificateOfRemainingLabelled_GFIN (Rw : FC39RowsV2 W E) (GF : GlobalFaceFunctionsV2 Rw)
    (safe : ProducerSafeNeighbourhoods Rw) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
    (O : PortLayer W E V) (A : AdaptedEdgeRimDataV2 ⟨Rw, GF⟩ safe)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Rw V vlink O S F safe.shared)
    (Arc : ArcLayer W A.edges A.circ F (A.handleEndLayer_GHR vlink sf) A.rims) :
    StrongCertificate W E :=
  strongCertificateOfRemaining_GFIN Rw GF safe V vlink O A S F sf (A.handleEndLayer_GHR vlink sf)
    (A.handleEndLayer_GHR_index vlink sf) Arc

theorem strongCertificateOfRemaining_GFIN_congr (Rw : FC39RowsV2 W E)
    (GF : GlobalFaceFunctionsV2 Rw) (safe : ProducerSafeNeighbourhoods Rw) (V : VertexLayer W)
    (vlink : VertexModelLink Rw V) (O : PortLayer W E V) (A : AdaptedEdgeRimDataV2 ⟨Rw, GF⟩ safe)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Rw V vlink O S F safe.shared) {HE HE' : HandleEndLayer W V A.edges F}
    (hEq : HE = HE')
    (hHE : ∀ h b, vlink.index (HE.handleEnd h b) = A.labelled.handleEndOwner h b)
    (hHE' : ∀ h b, vlink.index (HE'.handleEnd h b) = A.labelled.handleEndOwner h b)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) :
    strongCertificateOfRemaining_GFIN Rw GF safe V vlink O A S F sf HE' hHE' (hEq ▸ Arc) =
      strongCertificateOfRemaining_GFIN Rw GF safe V vlink O A S F sf HE hHE Arc := by
  subst hEq
  rfl

theorem strongCertificate_of_remaining_layers_GFIN (Rw : FC39RowsV2 W E)
    (seamsFaces : ∀ (Rw : FC39RowsV2 W E) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
      (circ : CircleRegion W), CircleRestrictionLink Rw.circle circ →
      ∀ O : PortLayer W E V, PortModelLink Rw vlink O →
      ∀ N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier, SharedSafe Rw N →
      ∃ S : SeamLayer W V circ, ∃ F : FaceLayer W E V S O,
        Nonempty (SeamFacesLink Rw V vlink O S F N))
    (globalFaces : ∀ Rw : FC39RowsV2 W E, Nonempty (GlobalFaceFunctionsV2 Rw))
    (adapted : ∀ (Pr : FC39PreparedV2 W E) (safe : ProducerSafeNeighbourhoods Pr.rows),
      Nonempty (AdaptedEdgeRimDataV2 Pr safe))
    (arc : ∀ (Pr : FC39PreparedV2 W E) (safe : ProducerSafeNeighbourhoods Pr.rows)
      (A : AdaptedEdgeRimDataV2 Pr safe) (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V)
      (O : PortLayer W E V) (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O),
      SeamFacesLink Pr.rows V vlink O S F safe.shared → ∀ HE : HandleEndLayer W V A.edges F,
      Nonempty (ArcLayer W A.edges A.circ F HE A.rims)) :
    Nonempty (StrongCertificate W E) := by
  obtain ⟨V, vlink, O, olink⟩ := exists_vertexLayer_portLayer_G1 Rw
  obtain ⟨GF⟩ := globalFaces Rw
  obtain ⟨safe⟩ := exists_safeNeighbourhoods_GSAFE Rw
  obtain ⟨A⟩ := adapted ⟨Rw, GF⟩ safe
  obtain ⟨S, F, ⟨sf⟩⟩ :=
    seamsFaces Rw V vlink A.circ A.circle O olink safe.shared safe.shared_safe
  obtain ⟨Arc⟩ := arc ⟨Rw, GF⟩ safe A V vlink O S F sf (A.handleEndLayer_GHR vlink sf)
  exact ⟨strongCertificateOfRemainingLabelled_GFIN Rw GF safe V vlink O A S F sf Arc⟩

theorem strongCertificate_of_prepared_remaining_layers_GFIN (Pr : FC39PreparedV2 W E)
    (seamsFaces : ∀ (Rw : FC39RowsV2 W E) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
      (circ : CircleRegion W), CircleRestrictionLink Rw.circle circ →
      ∀ O : PortLayer W E V, PortModelLink Rw vlink O →
      ∀ N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier, SharedSafe Rw N →
      ∃ S : SeamLayer W V circ, ∃ F : FaceLayer W E V S O,
        Nonempty (SeamFacesLink Rw V vlink O S F N))
    (adapted : ∀ (Pr : FC39PreparedV2 W E) (safe : ProducerSafeNeighbourhoods Pr.rows),
      Nonempty (AdaptedEdgeRimDataV2 Pr safe))
    (arc : ∀ (Pr : FC39PreparedV2 W E) (safe : ProducerSafeNeighbourhoods Pr.rows)
      (A : AdaptedEdgeRimDataV2 Pr safe) (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V)
      (O : PortLayer W E V) (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O),
      SeamFacesLink Pr.rows V vlink O S F safe.shared → ∀ HE : HandleEndLayer W V A.edges F,
      Nonempty (ArcLayer W A.edges A.circ F HE A.rims)) :
    Nonempty (StrongCertificate W E) := by
  obtain ⟨V, vlink, O, olink⟩ := exists_vertexLayer_portLayer_G1 Pr.rows
  obtain ⟨safe⟩ := exists_safeNeighbourhoods_GSAFE Pr.rows
  obtain ⟨A⟩ := adapted Pr safe
  obtain ⟨S, F, ⟨sf⟩⟩ :=
    seamsFaces Pr.rows V vlink A.circ A.circle O olink safe.shared safe.shared_safe
  obtain ⟨Arc⟩ := arc Pr safe A V vlink O S F sf (A.handleEndLayer_GHR vlink sf)
  exact ⟨strongCertificateOfRemainingLabelled_GFIN Pr.rows Pr.globalFaces safe V vlink O A S F sf
    Arc⟩

theorem strongCertificate_of_remaining_layers_V1_GFIN (Pr : FC39Prepared W E)
    (seamsFaces : ∀ (Rw : FC39RowsV2 W E) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
      (circ : CircleRegion W), CircleRestrictionLink Rw.circle circ →
      ∀ O : PortLayer W E V, PortModelLink Rw vlink O →
      ∀ N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier, SharedSafe Rw N →
      ∃ S : SeamLayer W V circ, ∃ F : FaceLayer W E V S O,
        Nonempty (SeamFacesLink Rw V vlink O S F N))
    (adapted : ∀ (Pr : FC39PreparedV2 W E) (safe : ProducerSafeNeighbourhoods Pr.rows),
      Nonempty (AdaptedEdgeRimDataV2 Pr safe))
    (arc : ∀ (Pr : FC39PreparedV2 W E) (safe : ProducerSafeNeighbourhoods Pr.rows)
      (A : AdaptedEdgeRimDataV2 Pr safe) (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V)
      (O : PortLayer W E V) (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O),
      SeamFacesLink Pr.rows V vlink O S F safe.shared → ∀ HE : HandleEndLayer W V A.edges F,
      Nonempty (ArcLayer W A.edges A.circ F HE A.rims)) :
    Nonempty (StrongCertificate W E) :=
  strongCertificate_of_prepared_remaining_layers_GFIN Pr.toV2 seamsFaces adapted arc

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
