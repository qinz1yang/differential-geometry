import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ArcLayer
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProductCertificateConstruction
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFacesExist
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFaces

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem strongCertificate_of_adapted (Rw : Rows W E)
    (hA : ∀ (Pr : PreparedGraphManifoldRows W E) (safe : ProducerSafeNeighbourhoods Pr.rows),
      Nonempty (AdaptedEdgeRimWithLocalCorners Pr safe)) :
    Nonempty (StrongCertificate W E) :=
  strongCertificate_of_remaining_layers Rw
    (fun Rw V vlink circ _ O olink N hN => exists_seams_faces Rw V vlink circ O olink N hN)
    exists_globalFaceFunctions hA exists_arcLayer

theorem strongCertificate_of_prepared_adapted (Pr : PreparedGraphManifoldRows W E)
    (hA : ∀ (Pr : PreparedGraphManifoldRows W E) (safe : ProducerSafeNeighbourhoods Pr.rows),
      Nonempty (AdaptedEdgeRimWithLocalCorners Pr safe)) :
    Nonempty (StrongCertificate W E) :=
  strongCertificate_of_prepared_remaining_layers Pr
    (fun Rw V vlink circ _ O olink N hN => exists_seams_faces Rw V vlink circ O olink N hN)
    hA exists_arcLayer

theorem strongCertificate_of_adapted_prepared (Pr : Prepared W E)
    (hA : ∀ (Pr : PreparedGraphManifoldRows W E) (safe : ProducerSafeNeighbourhoods Pr.rows),
      Nonempty (AdaptedEdgeRimWithLocalCorners Pr safe)) :
    Nonempty (StrongCertificate W E) :=
  strongCertificate_of_prepared_with_remaining_layers Pr
    (fun Rw V vlink circ _ O olink N hN => exists_seams_faces Rw V vlink circ O olink N hN)
    hA exists_arcLayer

def strongCertificateOfAdapted (Pr : PreparedGraphManifoldRows W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe) :
    StrongCertificate W E :=
  let hVO := exists_vertexLayer_portLayer Pr.rows
  let V := hVO.choose
  let vlink := hVO.choose_spec.choose
  let O := hVO.choose_spec.choose_spec.choose
  let hSF := exists_seams_faces Pr.rows V vlink A.circ O
    hVO.choose_spec.choose_spec.choose_spec safe.shared safe.shared_safe
  let S := hSF.choose
  let F := hSF.choose_spec.choose
  let sf := hSF.choose_spec.choose_spec.some
  strongCertificateOfRemainingLabelled Pr.rows Pr.globalFaces safe V vlink O A S F sf
    (exists_arcLayer Pr safe A V vlink O S F sf (A.handleEndLayer vlink sf)).some

theorem strongCertificateOfAdapted_GFIN_circ (Pr : PreparedGraphManifoldRows W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe) :
    (strongCertificateOfAdapted Pr safe A).1.circ = A.circ :=
  rfl

theorem strongCertificateOfAdapted_GFIN_handleCount (Pr : PreparedGraphManifoldRows W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe) :
    (strongCertificateOfAdapted Pr safe A).1.handleCount = A.edges.handleCount :=
  rfl

theorem strongCertificateOfAdapted_GFIN_handle (Pr : PreparedGraphManifoldRows W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) :
    (strongCertificateOfAdapted Pr safe A).1.handle h = A.edges.handle h :=
  rfl

theorem strongCertificateOfAdapted_GFIN_rimChart (Pr : PreparedGraphManifoldRows W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) :
    (strongCertificateOfAdapted Pr safe A).1.rimChart h b = A.rims.rimChart h b :=
  rfl

theorem strongCertificateOfAdapted_GFIN_handle_whole (Pr : PreparedGraphManifoldRows W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) :
    range ((strongCertificateOfAdapted Pr safe A).1.handle h).map =
      Pr.rows.edge.wholeComponent
        (Pr.rows.edgeModels.componentEquiv (.inl (A.labelled.edgeLink.handleEquiv h))) := by
  rw [strongCertificateOfAdapted_GFIN_handle, A.components_eq]
  exact A.components.handle_whole h

theorem exists_rimProductCertificate_of_adapted_at (Pr : PreparedGraphManifoldRows W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe) :
    Nonempty (StrongCertificate W E) :=
  ⟨strongCertificateOfAdapted Pr safe A⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
