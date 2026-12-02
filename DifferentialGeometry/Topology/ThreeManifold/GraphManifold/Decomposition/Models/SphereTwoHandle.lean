module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SphereG
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormSplitDecomposition

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Sphere.TwoHandle

def firstHandle : Fin sphereAdapted.edges.handleCount :=
  ⟨0, by rw [← sphereCertificate_handleCount, sphereCertificate_twoHandles]; decide⟩

def secondHandle : Fin sphereAdapted.edges.handleCount :=
  ⟨1, by rw [← sphereCertificate_handleCount, sphereCertificate_twoHandles]; decide⟩

theorem distinctHandles : firstHandle ≠ secondHandle := by
  intro h
  have hv := congrArg Fin.val h
  change (0 : ℕ) = 1 at hv
  exact Nat.zero_ne_one hv

theorem centre_mem_registeredDisk :
    (sphereCertificate.1.handle firstHandle).map (closedCellCenter 2, iccMid) ∈
      spherePrepared.rows.edge.disk (spherePrepared.rows.edgeModels.intervalBase
        (sphereAdapted.components.handleEquiv firstHandle) iccMid) := by
  rw [← sphereCertificate_disk firstHandle iccMid]
  exact mem_range_self (closedCellCenter 2)

theorem distinctComponents :
    spherePrepared.rows.edgeModels.componentEquiv (.inl
      (sphereAdapted.components.handleEquiv firstHandle)) ≠
      spherePrepared.rows.edgeModels.componentEquiv (.inl
        (sphereAdapted.components.handleEquiv secondHandle)) := by
  intro h
  apply distinctHandles
  exact sphereAdapted.components.handleEquiv.injective
    (Sum.inl_injective (spherePrepared.rows.edgeModels.componentEquiv.injective h))

theorem distinctEnds :
    sphereAdapted.components.endOfHandle firstHandle false ≠
      sphereAdapted.components.endOfHandle firstHandle true := by
  intro h
  have hp : (firstHandle, false) = (firstHandle, true) :=
    sphereAdapted.components.endOfHandle_injective h
  have hb := congrArg Prod.snd hp
  exact Bool.false_ne_true hb

theorem product_and_fibre : sphereCertificate.1.RimProduct ∧
  sphereCertificate.1.EdgeCircleFibreCompatible :=
  ⟨sphereCertificate_rimProduct, sphereCertificate_fibre⟩

theorem firstMiddleRim : ∃ b : sphereCertificate.1.circ.Base,
    (fun w => (sphereCertificate.1.handle firstHandle).map (w, iccMid)) ''
      diskRim =
      Subtype.val '' (sphereCertificate.1.circ.proj ⁻¹' {b}) :=
  sphereCertificate.1.vertical_fibre firstHandle iccMid

theorem firstVerticalRegistration :
    sphereAdapted.labelled.globalFaces.faceOfDefining
      (sphereCertificate.1.circ.cornerFirst
        (sphereCertificate.1.handleCorner firstHandle false)) =
      .vertical (sphereAdapted.labelled.edgeLink.componentOfHandle firstHandle) :=
  sphereAdapted.labelled.first_label firstHandle false

theorem firstHorizontalRegistration :
    sphereAdapted.labelled.globalFaces.faceOfDefining
      (sphereCertificate.1.circ.cornerSecond
        (sphereCertificate.1.handleCorner firstHandle false)) =
      .horizontal (spherePrepared.rows.junctions.horizontal
        (sphereAdapted.labelled.edgeLink.endOfHandle firstHandle false)) :=
  sphereAdapted.labelled.second_label firstHandle false

theorem firstRimFullTarget :
    (sphereCertificate.1.rimChart firstHandle false).target =
      Subtype.val '' (sphereCertificate.1.circ.proj ⁻¹'
        (sphereCertificate.1.circ.cornerChart
          (sphereCertificate.1.handleCorner firstHandle false)).target) :=
  sphereAdapted.labelled.target_full firstHandle false

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Sphere.TwoHandle
