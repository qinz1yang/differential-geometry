import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ArcLayer
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FC39GFinalAssembly
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFacesExist
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFaces

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem strongCertificate_of_adapted_GFIN (Rw : FC39RowsV2 W E)
    (hA : ∀ (Pr : FC39PreparedV2 W E) (safe : ProducerSafeNeighbourhoods Pr.rows),
      Nonempty (AdaptedEdgeRimDataV2 Pr safe)) :
    Nonempty (StrongCertificate W E) :=
  strongCertificate_of_remaining_layers_GFIN Rw
    (fun Rw V vlink circ _ O olink N hN => exists_seams_faces_GSF Rw V vlink circ O olink N hN)
    exists_globalFaceFunctions_GGFF hA stub_exists_arcLayer_GARC

theorem strongCertificate_of_prepared_adapted_GFIN (Pr : FC39PreparedV2 W E)
    (hA : ∀ (Pr : FC39PreparedV2 W E) (safe : ProducerSafeNeighbourhoods Pr.rows),
      Nonempty (AdaptedEdgeRimDataV2 Pr safe)) :
    Nonempty (StrongCertificate W E) :=
  strongCertificate_of_prepared_remaining_layers_GFIN Pr
    (fun Rw V vlink circ _ O olink N hN => exists_seams_faces_GSF Rw V vlink circ O olink N hN)
    hA stub_exists_arcLayer_GARC

theorem strongCertificate_of_adapted_V1_GFIN (Pr : FC39Prepared W E)
    (hA : ∀ (Pr : FC39PreparedV2 W E) (safe : ProducerSafeNeighbourhoods Pr.rows),
      Nonempty (AdaptedEdgeRimDataV2 Pr safe)) :
    Nonempty (StrongCertificate W E) :=
  strongCertificate_of_remaining_layers_V1_GFIN Pr
    (fun Rw V vlink circ _ O olink N hN => exists_seams_faces_GSF Rw V vlink circ O olink N hN)
    hA stub_exists_arcLayer_GARC

def strongCertificateOfAdapted_GFIN (Pr : FC39PreparedV2 W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimDataV2 Pr safe) :
    StrongCertificate W E :=
  let hVO := exists_vertexLayer_portLayer_G1 Pr.rows
  let V := hVO.choose
  let vlink := hVO.choose_spec.choose
  let O := hVO.choose_spec.choose_spec.choose
  let hSF := exists_seams_faces_GSF Pr.rows V vlink A.circ O
    hVO.choose_spec.choose_spec.choose_spec safe.shared safe.shared_safe
  let S := hSF.choose
  let F := hSF.choose_spec.choose
  let sf := hSF.choose_spec.choose_spec.some
  strongCertificateOfRemainingLabelled_GFIN Pr.rows Pr.globalFaces safe V vlink O A S F sf
    (stub_exists_arcLayer_GARC Pr safe A V vlink O S F sf (A.handleEndLayer_GHR vlink sf)).some

theorem strongCertificateOfAdapted_GFIN_circ (Pr : FC39PreparedV2 W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimDataV2 Pr safe) :
    (strongCertificateOfAdapted_GFIN Pr safe A).1.circ = A.circ :=
  rfl

theorem strongCertificateOfAdapted_GFIN_handleCount (Pr : FC39PreparedV2 W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimDataV2 Pr safe) :
    (strongCertificateOfAdapted_GFIN Pr safe A).1.handleCount = A.edges.handleCount :=
  rfl

theorem strongCertificateOfAdapted_GFIN_handle (Pr : FC39PreparedV2 W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimDataV2 Pr safe)
    (h : Fin A.edges.handleCount) :
    (strongCertificateOfAdapted_GFIN Pr safe A).1.handle h = A.edges.handle h :=
  rfl

theorem strongCertificateOfAdapted_GFIN_rimChart (Pr : FC39PreparedV2 W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimDataV2 Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) :
    (strongCertificateOfAdapted_GFIN Pr safe A).1.rimChart h b = A.rims.rimChart h b :=
  rfl

theorem strongCertificateOfAdapted_GFIN_handle_whole (Pr : FC39PreparedV2 W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimDataV2 Pr safe)
    (h : Fin A.edges.handleCount) :
    range ((strongCertificateOfAdapted_GFIN Pr safe A).1.handle h).map =
      Pr.rows.edge.wholeComponent
        (Pr.rows.edgeModels.componentEquiv (.inl (A.labelled.edgeLink.handleEquiv h))) := by
  rw [strongCertificateOfAdapted_GFIN_handle, A.components_eq]
  exact A.components.handle_whole h

theorem strongCertificate_of_adapted_at_GFIN (Pr : FC39PreparedV2 W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimDataV2 Pr safe) :
    Nonempty (StrongCertificate W E) :=
  ⟨strongCertificateOfAdapted_GFIN Pr safe A⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
