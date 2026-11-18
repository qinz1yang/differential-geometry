module

public import DifferentialGeometry.Geometry.Collapse.ClosedStageCut
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

theorem zero_ranges_eq_image (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (zero : ZeroDomainExit S) :
    ⋃ i, range (zero.rows.piece i).map = M.ψ '' S.chain.zeroUnion := by
  obtain ⟨σ, hσ⟩ := zero.link
  have h : ∀ i, range (zero.rows.piece i).map = M.ψ '' S.zeroDomain (σ i) := fun i => (hσ i).1
  simp only [h]
  rw [σ.surjective.iUnion_comp (fun k => M.ψ '' S.zeroDomain k), ← image_iUnion]
  rfl

theorem zero_cusp_interior_complement_eq_image (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (zero : ZeroDomainExit S) :
    zeroCuspComplement zero.rows M.cusp = M.ψ '' S.chain.toStageChainWithPlanes.outsideZeroUnionInterior := by
  unfold zeroCuspComplement
  simp only [iUnion_of_empty, union_empty]
  have hHomeo : IsHomeomorph (M.ψ : M.X → W.Carrier) :=
    ⟨M.ψ.continuous, M.ψ.toHomeomorph.isOpenMap, EquivLike.bijective M.ψ⟩
  rw [S.zero_ranges_eq_image zero,
    ← IsHomeomorph.image_interior (f := (M.ψ : M.X → W.Carrier)) hHomeo _,
    StageChainWithPlanes.outsideZeroUnionInterior]
  exact (image_compl_eq M.ψ.toEquiv.bijective).symm

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem cut_slimSet_eq_image :
    (S.closedStagesAt B hT hεr A zero).cut.slimSet =
      M.ψ '' (S.goodCut B hT hεr).slimSet :=
  slimSetW_of_stage (S.closedStagesAt B hT hεr A zero).slim_ident
    (S.closedStagesAt B hT hεr A zero).cut_D₃

theorem cut_M₂_eq_image :
    (S.closedStagesAt B hT hεr A zero).cut.M₂ = M.ψ '' (S.goodCut B hT hεr).M₂ := by
  change zeroCuspComplement zero.rows M.cusp \ Topology.relInterior (zeroCuspComplement zero.rows M.cusp)
    (S.closedStagesAt B hT hεr A zero).cut.slimSet = _
  rw [S.zero_cusp_interior_complement_eq_image zero, S.cut_slimSet_eq_image B hT hεr A zero, DifferentialGeometry.Topology.relInterior_image_diffeomorph M.ψ,
    ← image_sdiff (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective, (S.goodCut B hT hεr).M₂_eq]
  rfl

theorem cut_edgeSet_eq_image
    (hE : (S.goodCut B hT hεr).edgeSet =
      gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1 ∩
        (S.chain.toStageChainWithPlanes.cutQ 1 ⁻¹' (S.goodCut B hT hεr).C₂ ∩
          {p | S.toE.toRowsSource.height p ≤ R.edgeLevel})) :
    (S.closedStagesAt B hT hεr A zero).cut.edgeSet =
      M.ψ '' (S.goodCut B hT hεr).edgeSet := by
  rw [hE]
  exact edgeSetU_of_stage (S.closedStagesAt B hT hεr A zero).edge_ident
    (S.closedStagesAt B hT hεr A zero).edge_height
    (S.closedStagesAt B hT hεr A zero).edge_level
    (S.closedStagesAt B hT hεr A zero).cut_C₂

theorem cut_cover_facts
    (hE : (S.goodCut B hT hεr).edgeSet =
      gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1 ∩
        (S.chain.toStageChainWithPlanes.cutQ 1 ⁻¹' (S.goodCut B hT hεr).C₂ ∩
          {p | S.toE.toRowsSource.height p ≤ R.edgeLevel})) :
    CutCoverFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut := by
  have hF := S.goodCut_facts B hT hεr
  refine ⟨?_, ?_, ?_, fun _ b => b.elim0⟩
  · change ((⋃ i, range (zero.rows.piece i).map) ∪ ⋃ b, range (M.cusp.piece b).map) ∪
      (S.closedStagesAt B hT hεr A zero).cut.slimSet ∪
        (S.closedStagesAt B hT hεr A zero).cut.M₂ = univ
    simp only [iUnion_of_empty, union_empty]
    rw [S.zero_ranges_eq_image zero, S.cut_slimSet_eq_image B hT hεr A zero, S.cut_M₂_eq_image B hT hεr A zero,
      ← image_union, ← image_union, hF.2.2.1]
    exact image_univ_of_surjective M.ψ.toEquiv.surjective
  · change (S.closedStagesAt B hT hεr A zero).cut.slimSet ⊆ zeroCuspComplement zero.rows M.cusp
    rw [S.cut_slimSet_eq_image B hT hεr A zero, S.zero_cusp_interior_complement_eq_image zero, hF.1]
    exact image_mono inter_subset_left
  · rw [S.cut_edgeSet_eq_image B hT hεr A zero hE, S.cut_M₂_eq_image B hT hεr A zero]
    exact image_mono inter_subset_left

def circleCutExitOfFacts
    (edge : EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (facts : CircleCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut) :
    CircleCutExitWithCharts (S.closedStagesAt B hT hεr A zero) :=
  ⟨facts, S.cut_cover_facts B hT hεr A zero edge.edgeSet_eq⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
