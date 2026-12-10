module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Landing
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortAdaptedRim

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

def globalFaces : GlobalFaceFunctionsWithLocalCorners ExternalPortIncidence.extportRowsW :=
  ExternalPortIncidence.exists_globalFaces.some

def extportPrepared : PreparedGraphManifoldRows ExternalPortCusps.carrierW ExternalPortCusps.portsE :=
  preparedOf globalFaces

def extportSafe : SafeNeighbourhoods ExternalPortIncidence.extportRowsW :=
  ExternalPortIncidence.exists_safe.some

def extportAdaptedG : AdaptedEdgeRimWithLocalCorners extportPrepared extportSafe :=
  extportAdapted globalFaces extportSafe

def extportCertificate : StrongCertificate ExternalPortCusps.carrierW ExternalPortCusps.portsE :=
  strongCertificateOfAdapted extportPrepared extportSafe extportAdaptedG

theorem extport_exists_strongCertificate : Nonempty (StrongCertificate ExternalPortCusps.carrierW ExternalPortCusps.portsE) :=
  ⟨extportCertificate⟩

theorem exists_strongCertificate_of_globalFaces (GF : GlobalFaceFunctionsWithLocalCorners ExternalPortIncidence.extportRowsW)
    (safe : SafeNeighbourhoods ExternalPortIncidence.extportRowsW) :
    Nonempty (StrongCertificate ExternalPortCusps.carrierW ExternalPortCusps.portsE) :=
  exists_rimProductCertificate_of_adapted_at (preparedOf GF) safe (extportAdapted GF safe)

theorem extportCertificate_circ :
    extportCertificate.1.circ = extportCirc globalFaces :=
  strongCertificateOfAdapted_circleRegion _ _ _



theorem extportCertificate_faceOfDefining (l : Fin 2) :
    (extportFaceLink globalFaces).faceOfDefining l = ExternalPortIncidence.circleFaceEquiv l :=
  Equiv.apply_symm_apply globalFaces.actualFace (ExternalPortIncidence.circleFaceEquiv l)


theorem extportCertificate_region :
    extportCertificate.1.circ.region = {x | 3 / 2 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 2} :=
  (extportCircLink globalFaces).region_eq.trans extportCircle_region

theorem extportCertificate_handles :
    extportCertificate.1.handleCount = 0 ∧ extportCertificate.1.edgeCircleCount = 0 :=
  ⟨rfl, rfl⟩

theorem extportCertificate_vertexCount : extportCertificate.1.vertexCount = 3 :=
  ExternalPortIncidence.vertexCount (exists_vertexLayer_portLayer ExternalPortIncidence.extportRowsW).choose_spec.choose

theorem extportCertificate_seams_faces :
    extportCertificate.1.torusSeamCount = 1 ∧ extportCertificate.1.sphereSeamCount = 0 ∧
      extportCertificate.1.faceCount = 6 := by
  let hVO := exists_vertexLayer_portLayer ExternalPortIncidence.extportRowsW
  let hSF := exists_seams_faces ExternalPortIncidence.extportRowsW hVO.choose hVO.choose_spec.choose
    extportAdaptedG.circ hVO.choose_spec.choose_spec.choose
    hVO.choose_spec.choose_spec.choose_spec extportSafe.shared extportSafe.shared_safe
  exact ⟨ExternalPortIncidence.torusSeamCount hSF.choose_spec.choose_spec.some,
    ExternalPortIncidence.sphereSeamCount hSF.choose_spec.choose_spec.some,
    ExternalPortIncidence.faceCount hSF.choose_spec.choose_spec.some⟩

theorem extportCertificate_ports :
    extportCertificate.1.externalOwner 0 ≠ extportCertificate.1.externalOwner 1 := by
  let hVO := exists_vertexLayer_portLayer ExternalPortIncidence.extportRowsW
  intro h
  have h2 := congrArg hVO.choose_spec.choose.index h
  change hVO.choose_spec.choose.index (hVO.choose_spec.choose_spec.choose.externalOwner 0) =
    hVO.choose_spec.choose.index (hVO.choose_spec.choose_spec.choose.externalOwner 1) at h2
  rw [hVO.choose_spec.choose_spec.choose_spec.owner_index,
    hVO.choose_spec.choose_spec.choose_spec.owner_index] at h2
  simp at h2

theorem arcFaceCount_eq_zero_of_handleCount {W : CompactCarrier} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    (D : DecompositionCertificate W E) (hH : D.handleCount = 0) : D.arcFaceCount = 0 := by
  by_contra hne
  exact (Fin.cast hH (D.arcEnd ⟨0, Nat.pos_of_ne_zero hne⟩ false).1).elim0

theorem extportCertificate_arcFaceCount : extportCertificate.1.arcFaceCount = 0 :=
  arcFaceCount_eq_zero_of_handleCount _ extportCertificate_handles.1

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
