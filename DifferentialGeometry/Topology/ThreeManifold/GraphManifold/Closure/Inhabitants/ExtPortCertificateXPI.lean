import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GFinalLanding
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.Inhabitants.ExtPortAdaptedXPI

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.ExtPortXPI

def extportGF_XPI : GlobalFaceFunctionsV2 extportRowsW_XPI :=
  exists_globalFaces_XPI.some

def extportPrepared_XPI : FC39PreparedV2 carrierW_XPI portsE_XPI :=
  preparedOf_XPI extportGF_XPI

def extportSafe_XPI : ProducerSafeNeighbourhoods extportRowsW_XPI :=
  exists_safe_XPI.some

def extportAdaptedG_XPI : AdaptedEdgeRimDataV2 extportPrepared_XPI extportSafe_XPI :=
  extportAdapted_XPI extportGF_XPI extportSafe_XPI

def extportCertificate_XPI : StrongCertificate carrierW_XPI portsE_XPI :=
  strongCertificateOfAdapted_GFIN extportPrepared_XPI extportSafe_XPI extportAdaptedG_XPI

theorem extport_exists_strongCertificate_XPI : Nonempty (StrongCertificate carrierW_XPI portsE_XPI) :=
  ⟨extportCertificate_XPI⟩

theorem exists_strongCertificate_of_globalFaces_XPI (GF : GlobalFaceFunctionsV2 extportRowsW_XPI)
    (safe : ProducerSafeNeighbourhoods extportRowsW_XPI) :
    Nonempty (StrongCertificate carrierW_XPI portsE_XPI) :=
  strongCertificate_of_adapted_at_GFIN (preparedOf_XPI GF) safe (extportAdapted_XPI GF safe)

theorem extportCertificate_circ_XPI :
    extportCertificate_XPI.1.circ = extportCirc_XPI extportGF_XPI :=
  strongCertificateOfAdapted_GFIN_circ _ _ _

theorem extportCertificate_base_XPI : extportCertificate_XPI.1.circ.Base = extportGF_XPI.base :=
  rfl

theorem extportCertificate_defining_XPI (l : Fin 2) (c : extportGF_XPI.base) :
    extportCertificate_XPI.1.circ.defining l c = extportGF_XPI.fn (faceIdx_XPI extportGF_XPI l) c.val :=
  rfl

theorem extportCertificate_faceOfDefining_XPI (l : Fin 2) :
    (extportFaceLink_XPI extportGF_XPI).faceOfDefining l = circleFaceEquiv_XPI l :=
  actualFace_faceIdx_XPI extportGF_XPI l

theorem extportCertificate_counts_XPI :
    extportCertificate_XPI.1.circ.definingCount = 2 ∧ extportCertificate_XPI.1.circ.cornerCount = 0 :=
  ⟨rfl, rfl⟩

theorem extportCertificate_region_XPI :
    extportCertificate_XPI.1.circ.region = {x | 3 / 2 ≤ rad_XPI x ∧ rad_XPI x ≤ 2} :=
  (extportCircLink_XPI extportGF_XPI).region_eq.trans extportCircle_region_XPI

theorem extportCertificate_handles_XPI :
    extportCertificate_XPI.1.handleCount = 0 ∧ extportCertificate_XPI.1.edgeCircleCount = 0 :=
  ⟨rfl, rfl⟩

theorem extportCertificate_vertexCount_XPI : extportCertificate_XPI.1.vertexCount = 3 :=
  vertexCount_XPI (exists_vertexLayer_portLayer_G1 extportRowsW_XPI).choose_spec.choose

theorem extportCertificate_seams_faces_XPI :
    extportCertificate_XPI.1.torusSeamCount = 1 ∧ extportCertificate_XPI.1.sphereSeamCount = 0 ∧
      extportCertificate_XPI.1.faceCount = 6 := by
  let hVO := exists_vertexLayer_portLayer_G1 extportRowsW_XPI
  let hSF := exists_seams_faces_GSF extportRowsW_XPI hVO.choose hVO.choose_spec.choose
    extportAdaptedG_XPI.circ hVO.choose_spec.choose_spec.choose
    hVO.choose_spec.choose_spec.choose_spec extportSafe_XPI.shared extportSafe_XPI.shared_safe
  exact ⟨torusSeamCount_XPI hSF.choose_spec.choose_spec.some,
    sphereSeamCount_XPI hSF.choose_spec.choose_spec.some,
    faceCount_XPI hSF.choose_spec.choose_spec.some⟩

theorem extportCertificate_ports_XPI :
    extportCertificate_XPI.1.externalOwner 0 ≠ extportCertificate_XPI.1.externalOwner 1 := by
  let hVO := exists_vertexLayer_portLayer_G1 extportRowsW_XPI
  intro h
  have h2 := congrArg hVO.choose_spec.choose.index h
  change hVO.choose_spec.choose.index (hVO.choose_spec.choose_spec.choose.externalOwner 0) =
    hVO.choose_spec.choose.index (hVO.choose_spec.choose_spec.choose.externalOwner 1) at h2
  rw [hVO.choose_spec.choose_spec.choose_spec.owner_index,
    hVO.choose_spec.choose_spec.choose_spec.owner_index] at h2
  simp at h2

theorem arcFaceCount_eq_zero_of_handleCount_XPI {W : CompactCarrier} {n : ℕ} {E : BoundaryTori W n}
    (D : DecompositionCertificate W E) (hH : D.handleCount = 0) : D.arcFaceCount = 0 := by
  by_contra hne
  exact (Fin.cast hH (D.arcEnd ⟨0, Nat.pos_of_ne_zero hne⟩ false).1).elim0

theorem extportCertificate_arcFaceCount_XPI : extportCertificate_XPI.1.arcFaceCount = 0 :=
  arcFaceCount_eq_zero_of_handleCount_XPI _ extportCertificate_handles_XPI.1

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.ExtPortXPI
