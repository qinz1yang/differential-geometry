module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortCertificate
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainWitness
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSlimRatioSets

public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

section Layers

variable {V : VertexLayer ExternalPortCusps.carrierW} {vlink : VertexModelLink ExternalPortIncidence.extportRowsW V}
  {O : PortLayer ExternalPortCusps.carrierW ExternalPortCusps.portsE V} {circ : CircleRegion ExternalPortCusps.carrierW}
  {S : SeamLayer ExternalPortCusps.carrierW V circ} {F : FaceLayer ExternalPortCusps.carrierW ExternalPortCusps.portsE V S O}
  {N : ExternalPortIncidence.extportRowsW.SharedFace → TopologicalSpace.Opens ExternalPortCusps.carrierW.Carrier}

theorem faceKind_partitioned (sf : SeamFacesLink ExternalPortIncidence.extportRowsW V vlink O S F N)
    {f : Fin F.faceCount} {x : ExternalPortCusps.carrierW.Carrier} (hx : x ∈ F.face f)
    (hhalf : ExternalPortCusps.rad x ≠ 1 / 2) (hthree : ExternalPortCusps.rad x ≠ 3) (hone : ExternalPortCusps.rad x ≠ 1) :
    F.faceKind f = .partitioned := by
  rcases hk : F.faceKind f with i | ⟨c, b⟩ | ⟨c, b⟩ | -
  · exfalso
    rw [(F.face_external f i hk).1] at hx
    obtain ⟨t, rfl⟩ := hx
    rcases ExternalPortCusps.carrier_isBoundaryPoint_iff.mp (ExternalPortCusps.portsE.boundary_zero i t) with h | h
    · exact hhalf h
    · exact hthree h
  · exfalso
    rw [(F.face_torusSeam f c b hk).1, sf.torus_slim c, ExternalPortIncidence.sharedFace_eq (sf.torusEquiv c).1,
      ExternalPortIncidence.sharedSet] at hx
    exact hone hx
  · exact (Fin.cast (ExternalPortIncidence.sphereSeamCount sf) c).elim0
  · rfl

theorem exists_boundaryPreimage (B : ExternalPortBand.BandRadii) (b : Bool) (t : Torus) :
    ∀ P : PieceEmbedding ExternalPortCusps.carrierW, P = ExternalPortBand.bandPiece B →
      ∃ q : P.Piece, q ∈ (𝓡∂ 3).boundary P.Piece ∧
        P.map q = (ExternalPortBand.bandPiece B).map (ExternalPortBand.bandEnd B b t) := by
  rintro P rfl
  exact ⟨ExternalPortBand.bandEnd B b t, ExternalPortBand.bandEnd_in_boundary B b (mem_range_self t), rfl⟩

theorem exists_face_of_vertex (sf : SeamFacesLink ExternalPortIncidence.extportRowsW V vlink O S F N)
    (k : Fin V.vertexCount) (B : ExternalPortBand.BandRadii) (hk : (V.vertex k).piece = ExternalPortBand.bandPiece B)
    (b : Bool) (t : Torus) : ∃ f, (ExternalPortBand.bandPiece B).map (ExternalPortBand.bandEnd B b t) ∈ F.face f := by
  obtain ⟨q, hq, hqx⟩ := exists_boundaryPreimage B b t _ hk
  refine ⟨sf.faceEquiv.symm ⟨k, Component.of hq⟩, ?_⟩
  rw [sf.face_image, Equiv.apply_symm_apply]
  exact ⟨q, mem_connectedComponentIn hq, hqx⟩

theorem vertex_cusp0_piece (vlink : VertexModelLink ExternalPortIncidence.extportRowsW V) :
    (V.vertex (vlink.index.symm (.inr (.inl 0)))).piece = ExternalPortBand.bandPiece (ExternalPortCusps.cuspRadii 0) := by
  rw [vlink.vertex_piece, Equiv.apply_symm_apply]
  rfl

theorem vertex_slim_piece (vlink : VertexModelLink ExternalPortIncidence.extportRowsW V) :
    (V.vertex (vlink.index.symm (.inr (.inr (0 : Fin 1))))).piece = ExternalPortBand.bandPiece ExternalPortRegions.slimRadii := by
  rw [vlink.vertex_piece, Equiv.apply_symm_apply]
  rfl

end Layers

theorem rad_bandEnd (B : ExternalPortBand.BandRadii) (b : Bool) (t : Torus) :
    ExternalPortCusps.rad ((ExternalPortBand.bandPiece B).map (ExternalPortBand.bandEnd B b t)) = ExternalPortBand.bandEndRadius B b :=
  ExternalPortBand.norm_bandEnd B b t

theorem exists_loop_of_mem {W : CompactCarrier} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    (D : DecompositionCertificate W E) (hA : D.arcFaceCount = 0) {f : Fin D.faceCount}
    (hf : D.faceKind f = .partitioned) {x : W.Carrier} (hx : x ∈ D.face f) (hR : x ∈ D.circ.region) :
    ∃ j, D.loopOwner j = f ∧ x ∈ D.loopFace j := by
  have h := D.face_region_inter f hf
  have hxx : x ∈ D.face f ∩ D.circ.region := ⟨hx, hR⟩
  rw [h] at hxx
  rcases hxx with hxa | hxl
  · obtain ⟨j, -⟩ := mem_iUnion.1 hxa
    exact (Fin.cast hA j).elim0
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hxl
    obtain ⟨hjf, hxj⟩ := mem_iUnion.1 hj
    exact ⟨j, hjf, hxj⟩

theorem extportCertificate_loop_region (j : Fin extportCertificate.1.loopFaceCount) :
    extportCertificate.1.loopFace j ⊆ extportCertificate.1.circ.region := by
  intro x hx
  have h := extportCertificate.1.face_region_inter _
    (extportCertificate.1.loopOwner_kind j)
  have hx' : x ∈ (⋃ (j' : Fin extportCertificate.1.arcFaceCount)
      (_ : extportCertificate.1.arcOwner j' = extportCertificate.1.loopOwner j),
        extportCertificate.1.arcFace j') ∪
      (⋃ (j' : Fin extportCertificate.1.loopFaceCount)
        (_ : extportCertificate.1.loopOwner j' = extportCertificate.1.loopOwner j),
          extportCertificate.1.loopFace j') :=
    Or.inr (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨rfl, hx⟩⟩)
  rw [← h] at hx'
  exact hx'.2

theorem loopFace_rad_eq {j : Fin extportCertificate.1.loopFaceCount}
    {x : ExternalPortCusps.carrierW.Carrier} (hx : x ∈ extportCertificate.1.loopFace j) :
    ExternalPortCusps.rad x = ![3 / 2, 2] (extportCertificate.1.loopDefining j) := by
  have hR := extportCertificate_loop_region j hx
  rw [extportCertificate.1.loopFace_eq j] at hx
  obtain ⟨u, ⟨z, hz⟩, rfl⟩ := hx
  have hd := extportCertificate.1.loopBase_defining j z
  rw [hz] at hd
  obtain ⟨u', hu', hu'x⟩ := hR
  have huu : u' = u := Subtype.ext hu'x
  subst huu
  let p : globalFaces.base := extportCertificate.1.circ.proj u'
  have hcb : p.val ∈ ExternalPortIncidence.extportRowsW.circle.cbase := by
    have h2 : p ∈ cornerSet globalFaces := hu'
    rw [cornerSet_eq] at h2
    exact h2
  let l : Fin 2 := extportCertificate.1.loopDefining j
  have hd' : globalFaces.fn (globalFaces.actualFace.symm (ExternalPortIncidence.circleFaceEquiv l)) p.val = 0 :=
    hd
  have hz0 : p.val ∈ {c : ExternalPortIncidence.extportRowsW.circle.Base | ‖c.val‖ = ![3 / 2, 2] l} := by
    rw [← ExternalPortIncidence.globalFaces_zero globalFaces l]
    exact ⟨hcb, hd'⟩
  have hn : ‖(show circleBaseOpens from p.val).val‖ = ExternalPortCusps.rad u'.val :=
    DifferentialGeometry.Analysis.Elliptic.Euclidean.cplxEquiv.norm_map _
  rw [← hn]
  exact hz0

theorem extportCertificate_loops :
    ∃ j₀ j₁ : Fin extportCertificate.1.loopFaceCount, j₀ ≠ j₁ ∧
      (∃ x ∈ extportCertificate.1.loopFace j₀, ExternalPortCusps.rad x = 2) ∧
      (∃ x ∈ extportCertificate.1.loopFace j₁, ExternalPortCusps.rad x = 3 / 2) := by
  let hVO := exists_vertexLayer_portLayer ExternalPortIncidence.extportRowsW
  let hSF := exists_seams_faces ExternalPortIncidence.extportRowsW hVO.choose hVO.choose_spec.choose
    extportAdaptedG.circ hVO.choose_spec.choose_spec.choose
    hVO.choose_spec.choose_spec.choose_spec extportSafe.shared extportSafe.shared_safe
  let sf := hSF.choose_spec.choose_spec.some
  have hA := extportCertificate_arcFaceCount
  obtain ⟨f₀, hf₀⟩ := exists_face_of_vertex sf _ (ExternalPortCusps.cuspRadii 0)
    (vertex_cusp0_piece hVO.choose_spec.choose) true (1, 1)
  have hr₀ := rad_bandEnd (ExternalPortCusps.cuspRadii 0) true (1, 1)
  change _ = 2 at hr₀
  have hk₀ := faceKind_partitioned sf hf₀ (by rw [hr₀]; norm_num) (by rw [hr₀]; norm_num)
    (by rw [hr₀]; norm_num)
  have hR₀ : (ExternalPortBand.bandPiece (ExternalPortCusps.cuspRadii 0)).map (ExternalPortBand.bandEnd (ExternalPortCusps.cuspRadii 0) true (1, 1)) ∈
      extportCertificate.1.circ.region := by
    rw [extportCertificate_region]
    change 3 / 2 ≤ ExternalPortCusps.rad _ ∧ ExternalPortCusps.rad _ ≤ 2
    rw [hr₀]
    norm_num
  obtain ⟨j₀, -, hj₀⟩ := exists_loop_of_mem extportCertificate.1 hA hk₀ hf₀ hR₀
  obtain ⟨f₁, hf₁⟩ := exists_face_of_vertex sf _ ExternalPortRegions.slimRadii
    (vertex_slim_piece hVO.choose_spec.choose) true (1, 1)
  have hr₁ := rad_bandEnd ExternalPortRegions.slimRadii true (1, 1)
  change _ = 3 / 2 at hr₁
  have hk₁ := faceKind_partitioned sf hf₁ (by rw [hr₁]; norm_num) (by rw [hr₁]; norm_num)
    (by rw [hr₁]; norm_num)
  have hR₁ : (ExternalPortBand.bandPiece ExternalPortRegions.slimRadii).map (ExternalPortBand.bandEnd ExternalPortRegions.slimRadii true (1, 1)) ∈
      extportCertificate.1.circ.region := by
    rw [extportCertificate_region]
    change 3 / 2 ≤ ExternalPortCusps.rad _ ∧ ExternalPortCusps.rad _ ≤ 2
    rw [hr₁]
    norm_num
  obtain ⟨j₁, -, hj₁⟩ := exists_loop_of_mem extportCertificate.1 hA hk₁ hf₁ hR₁
  refine ⟨j₀, j₁, fun h => ?_, ⟨_, hj₀, hr₀⟩, ⟨_, hj₁, hr₁⟩⟩
  subst h
  have e₀ := loopFace_rad_eq hj₀
  have e₁ := loopFace_rad_eq hj₁
  rw [hr₀] at e₀
  rw [hr₁, ← e₀] at e₁
  norm_num at e₁

theorem two_le_extportCertificate_loopFaceCount :
    2 ≤ extportCertificate.1.loopFaceCount := by
  obtain ⟨j₀, j₁, hne, -⟩ := extportCertificate_loops
  by_contra h
  rw [not_le] at h
  have h1 : extportCertificate.1.loopFaceCount ≤ 1 := Nat.lt_succ_iff.mp h
  exact hne (Fin.ext (by omega))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
