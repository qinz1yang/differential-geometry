module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HandleEndRimLayers
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeNeighbourhoods
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProductCertificateLayers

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

def strongCertificateOfRemaining (Rw : Rows W E) (GF : GlobalFaceFunctionsWithLocalCorners Rw)
    (safe : SafeNeighbourhoods Rw) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
    (O : PortLayer W E V) (A : AdaptedEdgeRimWithLocalCorners ⟨Rw, GF⟩ safe)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Rw V vlink O S F safe.shared) (HE : HandleEndLayer W V A.edges F)
    (hHE : ∀ h b, vlink.index (HE.handleEnd h b) = A.labelled.handleEndOwner h b)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) : StrongCertificate W E :=
  strongCertificateOfLayersWithCorners ⟨Rw, GF⟩ safe A V vlink O S F sf HE
    (rimRegionLayer_of_adaptedEdgeRim ⟨Rw, GF⟩ safe A V vlink HE hHE) Arc

theorem strongCertificateOfRemaining_eq_strongCertificateOfLayersWithCorners (Rw : Rows W E) (GF : GlobalFaceFunctionsWithLocalCorners Rw)
    (safe : SafeNeighbourhoods Rw) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
    (O : PortLayer W E V) (A : AdaptedEdgeRimWithLocalCorners ⟨Rw, GF⟩ safe)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Rw V vlink O S F safe.shared) (HE : HandleEndLayer W V A.edges F)
    (hHE : ∀ h b, vlink.index (HE.handleEnd h b) = A.labelled.handleEndOwner h b)
    (RR : RimRegionLayer W V A.edges A.circ HE A.rims)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) :
    strongCertificateOfRemaining Rw GF safe V vlink O A S F sf HE hHE Arc =
      strongCertificateOfLayersWithCorners ⟨Rw, GF⟩ safe A V vlink O S F sf HE RR Arc :=
  rfl

theorem strongCertificateOfRemaining_handleEnd_index (Rw : Rows W E)
    (GF : GlobalFaceFunctionsWithLocalCorners Rw) (safe : SafeNeighbourhoods Rw) (V : VertexLayer W)
    (vlink : VertexModelLink Rw V) (O : PortLayer W E V) (A : AdaptedEdgeRimWithLocalCorners ⟨Rw, GF⟩ safe)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Rw V vlink O S F safe.shared) (HE : HandleEndLayer W V A.edges F)
    (hHE : ∀ h b, vlink.index (HE.handleEnd h b) = A.labelled.handleEndOwner h b)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) (h : Fin A.edges.handleCount) (b : Bool) :
    vlink.index ((strongCertificateOfRemaining Rw GF safe V vlink O A S F sf HE hHE
      Arc).1.handleEnd h b) = A.labelled.handleEndOwner h b :=
  hHE h b

def strongCertificateOfRemainingLabelled (Rw : Rows W E) (GF : GlobalFaceFunctionsWithLocalCorners Rw)
    (safe : SafeNeighbourhoods Rw) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
    (O : PortLayer W E V) (A : AdaptedEdgeRimWithLocalCorners ⟨Rw, GF⟩ safe)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Rw V vlink O S F safe.shared)
    (Arc : ArcLayer W A.edges A.circ F (A.handleEndLayer vlink sf) A.rims) :
    StrongCertificate W E :=
  strongCertificateOfRemaining Rw GF safe V vlink O A S F sf (A.handleEndLayer vlink sf)
    (A.handleEndLayer_index_eq_handleEndOwner vlink sf) Arc

theorem strongCertificateOfRemaining_handleEndLayer_congr (Rw : Rows W E)
    (GF : GlobalFaceFunctionsWithLocalCorners Rw) (safe : SafeNeighbourhoods Rw) (V : VertexLayer W)
    (vlink : VertexModelLink Rw V) (O : PortLayer W E V) (A : AdaptedEdgeRimWithLocalCorners ⟨Rw, GF⟩ safe)
    (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Rw V vlink O S F safe.shared) {HE HE' : HandleEndLayer W V A.edges F}
    (hEq : HE = HE')
    (hHE : ∀ h b, vlink.index (HE.handleEnd h b) = A.labelled.handleEndOwner h b)
    (hHE' : ∀ h b, vlink.index (HE'.handleEnd h b) = A.labelled.handleEndOwner h b)
    (Arc : ArcLayer W A.edges A.circ F HE A.rims) :
    strongCertificateOfRemaining Rw GF safe V vlink O A S F sf HE' hHE' (hEq ▸ Arc) =
      strongCertificateOfRemaining Rw GF safe V vlink O A S F sf HE hHE Arc := by
  subst hEq
  rfl

theorem strongCertificate_of_remaining_layers (Rw : Rows W E)
    (seamsFaces : ∀ (Rw : Rows W E) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
      (circ : CircleRegion W), CircleRestrictionLink Rw.circle circ →
      ∀ O : PortLayer W E V, PortModelLink Rw vlink O →
      ∀ N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier, SharedSafe Rw N →
      ∃ S : SeamLayer W V circ, ∃ F : FaceLayer W E V S O,
        Nonempty (SeamFacesLink Rw V vlink O S F N))
    (globalFaces : ∀ Rw : Rows W E, Nonempty (GlobalFaceFunctionsWithLocalCorners Rw))
    (adapted : ∀ (Pr : PreparedGraphManifoldRows W E) (safe : SafeNeighbourhoods Pr.rows),
      Nonempty (AdaptedEdgeRimWithLocalCorners Pr safe))
    (arc : ∀ (Pr : PreparedGraphManifoldRows W E) (safe : SafeNeighbourhoods Pr.rows)
      (A : AdaptedEdgeRimWithLocalCorners Pr safe) (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V)
      (O : PortLayer W E V) (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O),
      SeamFacesLink Pr.rows V vlink O S F safe.shared → ∀ HE : HandleEndLayer W V A.edges F,
      Nonempty (ArcLayer W A.edges A.circ F HE A.rims)) :
    Nonempty (StrongCertificate W E) := by
  obtain ⟨V, vlink, O, olink⟩ := exists_vertexLayer_portLayer Rw
  obtain ⟨GF⟩ := globalFaces Rw
  obtain ⟨safe⟩ := exists_safeNeighbourhoods Rw
  obtain ⟨A⟩ := adapted ⟨Rw, GF⟩ safe
  obtain ⟨S, F, ⟨sf⟩⟩ :=
    seamsFaces Rw V vlink A.circ A.circle O olink safe.shared safe.shared_safe
  obtain ⟨Arc⟩ := arc ⟨Rw, GF⟩ safe A V vlink O S F sf (A.handleEndLayer vlink sf)
  exact ⟨strongCertificateOfRemainingLabelled Rw GF safe V vlink O A S F sf Arc⟩

theorem strongCertificate_of_prepared_remaining_layers (Pr : PreparedGraphManifoldRows W E)
    (seamsFaces : ∀ (Rw : Rows W E) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
      (circ : CircleRegion W), CircleRestrictionLink Rw.circle circ →
      ∀ O : PortLayer W E V, PortModelLink Rw vlink O →
      ∀ N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier, SharedSafe Rw N →
      ∃ S : SeamLayer W V circ, ∃ F : FaceLayer W E V S O,
        Nonempty (SeamFacesLink Rw V vlink O S F N))
    (adapted : ∀ (Pr : PreparedGraphManifoldRows W E) (safe : SafeNeighbourhoods Pr.rows),
      Nonempty (AdaptedEdgeRimWithLocalCorners Pr safe))
    (arc : ∀ (Pr : PreparedGraphManifoldRows W E) (safe : SafeNeighbourhoods Pr.rows)
      (A : AdaptedEdgeRimWithLocalCorners Pr safe) (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V)
      (O : PortLayer W E V) (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O),
      SeamFacesLink Pr.rows V vlink O S F safe.shared → ∀ HE : HandleEndLayer W V A.edges F,
      Nonempty (ArcLayer W A.edges A.circ F HE A.rims)) :
    Nonempty (StrongCertificate W E) := by
  obtain ⟨V, vlink, O, olink⟩ := exists_vertexLayer_portLayer Pr.rows
  obtain ⟨safe⟩ := exists_safeNeighbourhoods Pr.rows
  obtain ⟨A⟩ := adapted Pr safe
  obtain ⟨S, F, ⟨sf⟩⟩ :=
    seamsFaces Pr.rows V vlink A.circ A.circle O olink safe.shared safe.shared_safe
  obtain ⟨Arc⟩ := arc Pr safe A V vlink O S F sf (A.handleEndLayer vlink sf)
  exact ⟨strongCertificateOfRemainingLabelled Pr.rows Pr.globalFaces safe V vlink O A S F sf
    Arc⟩

theorem strongCertificate_of_prepared_with_remaining_layers (Pr : Prepared W E)
    (seamsFaces : ∀ (Rw : Rows W E) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
      (circ : CircleRegion W), CircleRestrictionLink Rw.circle circ →
      ∀ O : PortLayer W E V, PortModelLink Rw vlink O →
      ∀ N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier, SharedSafe Rw N →
      ∃ S : SeamLayer W V circ, ∃ F : FaceLayer W E V S O,
        Nonempty (SeamFacesLink Rw V vlink O S F N))
    (adapted : ∀ (Pr : PreparedGraphManifoldRows W E) (safe : SafeNeighbourhoods Pr.rows),
      Nonempty (AdaptedEdgeRimWithLocalCorners Pr safe))
    (arc : ∀ (Pr : PreparedGraphManifoldRows W E) (safe : SafeNeighbourhoods Pr.rows)
      (A : AdaptedEdgeRimWithLocalCorners Pr safe) (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V)
      (O : PortLayer W E V) (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O),
      SeamFacesLink Pr.rows V vlink O S F safe.shared → ∀ HE : HandleEndLayer W V A.edges F,
      Nonempty (ArcLayer W A.edges A.circ F HE A.rims)) :
    Nonempty (StrongCertificate W E) :=
  strongCertificate_of_prepared_remaining_layers Pr.toGraphManifoldRows seamsFaces adapted arc

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
