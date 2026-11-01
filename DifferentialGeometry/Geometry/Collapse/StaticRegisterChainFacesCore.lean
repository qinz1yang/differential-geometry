import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFacesZero
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimEndOfArcOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimKey
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainSlimEndFreeOCL
import DifferentialGeometry.Geometry.Collapse.LocalExport.ClosedMemberModel
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCoverAtOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCusp74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGate4OCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCutOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsEZ
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimExitAt3OCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSmoothBases
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainZeroExit74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus
import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy
import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
import DifferentialGeometry.Geometry.Fibration.StageChainGoodCutOCL
import DifferentialGeometry.Geometry.Fibration.StageChainSlimPiece
import DifferentialGeometry.Geometry.Fibration.StageChainSlimZeroFaces
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeRows
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageJunctions74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (hK : 5 ≤ K)

abbrev slimPieces3 : SlimPieces W (S.zsp02SmoothExit74 hεr).rows M.cusp :=
  slimPiecesOfExits74 (S.slimExitAt3 B hT hεr A hK).exit
    (S.slimExitAt3 B hT hεr A hK).disjoint

theorem endSet_mem_slimPiece (e : (S.slimPieces3 B hT hεr A hK).End) {z : W.Carrier}
    (hz : z ∈ (S.slimPieces3 B hT hεr A hK).endSet e) :
    ∃ y : M.X, M.ψ y = z ∧
      y ∈ S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier := by
  have hU : z ∈ (S.slimPieces3 B hT hεr A hK).union :=
    mem_iUnion.2 ⟨e.1.1, (S.slimPieces3 B hT hεr A hK).endSet_subset e hz⟩
  have hU' : z ∈ (S.stagesAtZ B hT hεr A).cut.slimSet := by
    have h := (slimCutPieces_of_exit74 (S.slimExitAt3 B hT hεr A hK)).union_eq
    exact h ▸ hU
  rw [S.cut_slimSet_eq_image B hT hεr A (S.zsp02SmoothExit74 hεr)] at hU'
  obtain ⟨y, hy, rfl⟩ := hU'
  exact ⟨y, rfl, (S.goodCut B hT hεr).slimSet_eq ▸ hy⟩

theorem zeroPart_fwd {x : M.X}
    (hxM : x ∈ frontier (interior S.chain.zeroUnion)ᶜ)
    (hxS : x ∉ S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) :
    ∃ F : (S.slimPieces3 B hT hεr A hK).ResidualFace, Sum.isLeft F = true ∧
      M.ψ x ∈ (S.slimPieces3 B hT hεr A hK).residualSet F := by
  obtain ⟨i, Fm, hxF⟩ := S.exists_zeroFace_of_frontier hεr (S.zsp02SmoothExit74 hεr)
    ((S.frontier_M₁_eq_zero hεr) ▸ hxM)
  refine ⟨Sum.inl ⟨Sum.inl ⟨i, Fm⟩, ?_⟩, rfl, hxF⟩
  intro e' hk
  have hsh := slimPiecesOfExits74_shared_eq (S.slimExitAt3 B hT hεr A hK).exit
    (S.slimExitAt3 B hT hεr A hK).disjoint e' _ hk
  have hxe : M.ψ x ∈ (S.slimPieces3 B hT hεr A hK).endSet e' := hsh ▸ hxF
  obtain ⟨y, hy, hyS⟩ := S.endSet_mem_slimPiece B hT hεr A hK e' hxe
  rw [M.ψ.injective hy] at hyS
  exact hxS hyS

theorem zeroPart_bwd {x : M.X}
    (F : {F : NeighbourFace (S.zsp02SmoothExit74 hεr).rows M.cusp //
      ∀ e, (S.slimPieces3 B hT hεr A hK).endKind e ≠ some F})
    (hxF : M.ψ x ∈ neighbourSet F.1) :
    x ∈ frontier (interior S.chain.zeroUnion)ᶜ ∧
      x ∉ S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier := by
  obtain ⟨F', hF'⟩ := F
  rcases F' with ⟨i, Fm⟩ | ⟨b, -⟩
  swap
  · exact (IsEmpty.false b).elim
  have hxZ := S.frontier_of_zeroFace hεr (S.zsp02SmoothExit74 hεr) i Fm hxF
  refine ⟨(S.frontier_M₁_eq_zero hεr).symm ▸ hxZ, fun hxS => ?_⟩
  obtain ⟨k, b, hkb, hfp⟩ := S.facePoint_arcEnd B hT hεr hxS hxZ
  obtain ⟨e, -, -, hset, hiff⟩ := S.exists_slimEnd_of_arcEnd B hT hεr A hK k b
  have hkind : (S.slimPieces3 B hT hεr A hK).endKind e ≠ none := fun h =>
    (hiff.1 h) (hkb ▸ hfp)
  obtain ⟨F'', hF''⟩ := Option.ne_none_iff_exists'.1 hkind
  have hsh := slimPiecesOfExits74_shared_eq (S.slimExitAt3 B hT hεr A hK).exit
    (S.slimExitAt3 B hT hεr A hK).disjoint e F'' hF''
  have hxe : M.ψ x ∈ neighbourSet F'' := by
    rw [← hsh, hset]
    exact ⟨x, hkb, rfl⟩
  rcases F'' with ⟨i', Fm'⟩ | ⟨b', -⟩
  swap
  · exact (IsEmpty.false b').elim
  obtain ⟨p, hp, hpx⟩ := hxF
  obtain ⟨p', hp', hpx'⟩ := hxe
  by_cases hii : i' = i
  · subst hii
    have hpp : p' = p := ((S.zsp02SmoothExit74 hεr).rows.piece i').injective (hpx'.trans hpx.symm)
    subst hpp
    have hFm : Fm' = Fm := Component.eq_of_mem hp' hp
    subst hFm
    exact hF' e hF''
  · exact disjoint_left.1 ((S.zsp02SmoothExit74 hεr).rows.disjoint hii) ⟨p', hpx'⟩ ⟨p, hpx⟩

theorem newPart_fwd {x : M.X}
    (hxS : x ∈ frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier))
    (hxM : x ∉ frontier (interior S.chain.zeroUnion)ᶜ) :
    ∃ en : (S.slimPieces3 B hT hεr A hK).NewEnd,
      M.ψ x ∈ (S.slimPieces3 B hT hεr A hK).endSet en.1 := by
  obtain ⟨k, b, hkb⟩ := S.frontier_slim_arcEnd B hT hεr hxS
  obtain ⟨e, -, -, hset, -⟩ := S.exists_slimEnd_of_arcEnd B hT hεr A hK k b
  have hxe : M.ψ x ∈ (S.slimPieces3 B hT hεr A hK).endSet e := by
    rw [hset]
    exact ⟨x, hkb, rfl⟩
  by_cases hnone : (S.slimPieces3 B hT hεr A hK).endKind e = none
  · exact ⟨⟨e, hnone⟩, hxe⟩
  · exfalso
    obtain ⟨F'', hF''⟩ := Option.ne_none_iff_exists'.1 hnone
    have hsh := slimPiecesOfExits74_shared_eq (S.slimExitAt3 B hT hεr A hK).exit
      (S.slimExitAt3 B hT hεr A hK).disjoint e F'' hF''
    have hxn : M.ψ x ∈ neighbourSet F'' := hsh ▸ hxe
    rcases F'' with ⟨i', Fm'⟩ | ⟨b', -⟩
    · exact hxM ((S.frontier_M₁_eq_zero hεr).symm ▸
        S.frontier_of_zeroFace hεr (S.zsp02SmoothExit74 hεr) i' Fm' hxn)
    · exact (IsEmpty.false b').elim

theorem newPart_bwd {x : M.X}
    (en : (S.slimPieces3 B hT hεr A hK).NewEnd)
    (hxe : M.ψ x ∈ (S.slimPieces3 B hT hεr A hK).endSet en.1) :
    x ∈ frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) ∧
      x ∉ frontier (interior S.chain.zeroUnion)ᶜ := by
  obtain ⟨k, -, hset, hiff⟩ := S.slim_end_free_iff_not_mem_face_points B hT hεr A hK en.1
  have hxe' : M.ψ x ∈ M.ψ '' (S.chain.slimMap ⁻¹'
      {(S.chain.slimD₃ hεr).arc k (iccEnd en.1.1.2)}) := hset ▸ hxe
  obtain ⟨y, hy, hyx⟩ := hxe'
  have hyx' : y = x := M.ψ.injective hyx
  subst hyx'
  have hfree : (S.chain.slimD₃ hεr).arc k (iccEnd en.1.1.2) ∉ S.chain.slimFacePoints :=
    hiff.1 en.2
  obtain ⟨hfr, hxS⟩ := S.mem_frontier_slim_of_arcEnd B hT hεr k en.1.1.2 hy
  refine ⟨hfr, fun hxM => ?_⟩
  have hfp := S.facePoint_of_frontier_slim B hT hεr hxS hxM
  rw [hy] at hfp
  exact hfree hfp

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
