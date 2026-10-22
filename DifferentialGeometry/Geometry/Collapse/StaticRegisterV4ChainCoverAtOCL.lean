import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainStagesCutOCL

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

theorem zeroRanges_at_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (zero : ZSP02SmoothExit74 S) :
    ⋃ i, range (zero.rows.piece i).map = M.ψ '' S.chain.zeroUnion_ZSP35 := by
  obtain ⟨σ, hσ⟩ := zero.link
  have h : ∀ i, range (zero.rows.piece i).map = M.ψ '' S.zeroDom74 (σ i) := fun i => (hσ i).1
  simp only [h]
  rw [σ.surjective.iUnion_comp (fun k => M.ψ '' S.zeroDom74 k), ← image_iUnion]
  rfl

theorem regionM1_at_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (zero : ZSP02SmoothExit74 S) :
    regionM1 zero.rows M.cusp_R74 = M.ψ '' S.chain.toGaf02ChainE.cutM1_R74 := by
  unfold regionM1
  simp only [iUnion_of_empty, union_empty]
  rw [S.zeroRanges_at_OCL zero, ← image_interior_R74 M.ψ, Gaf02ChainE.cutM1_R74]
  exact (image_compl_eq M.ψ.toEquiv.bijective).symm

section At

variable (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (zero : ZSP02SmoothExit74 S)

theorem slimSet_at_OCL :
    (S.closedStagesAt_OCL B hT hεr A zero).cut.slimSet =
      M.ψ '' (S.goodCut_OCL B hT hεr).slimSet :=
  slimSetW_of_stage_LND74 (S.closedStagesAt_OCL B hT hεr A zero).slim_ident
    (S.closedStagesAt_OCL B hT hεr A zero).cut_D₃

theorem M₂_at_OCL :
    (S.closedStagesAt_OCL B hT hεr A zero).cut.M₂ = M.ψ '' (S.goodCut_OCL B hT hεr).M₂ := by
  change regionM1 zero.rows M.cusp_R74 \ relInt (regionM1 zero.rows M.cusp_R74)
    (S.closedStagesAt_OCL B hT hεr A zero).cut.slimSet = _
  rw [S.regionM1_at_OCL zero, S.slimSet_at_OCL B hT hεr A zero, relInt_image_R74 M.ψ,
    ← image_sdiff (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective, (S.goodCut_OCL B hT hεr).M₂_eq]
  rfl

theorem edgeSet_at_OCL
    (hE : (S.goodCut_OCL B hT hεr).edgeSet =
      gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets 1 ∩
        (S.chain.toGaf02ChainE.cutQ_R74 1 ⁻¹' (S.goodCut_OCL B hT hεr).C₂ ∩
          {p | S.toE_RGC.toRowsSource_RGC.height p ≤ R.edgeLevel_R74})) :
    (S.closedStagesAt_OCL B hT hεr A zero).cut.edgeSet =
      M.ψ '' (S.goodCut_OCL B hT hεr).edgeSet := by
  rw [hE]
  exact edgeSetWU_of_stage_LND74 (S.closedStagesAt_OCL B hT hεr A zero).edge_ident
    (S.closedStagesAt_OCL B hT hεr A zero).edge_height
    (S.closedStagesAt_OCL B hT hεr A zero).edge_level
    (S.closedStagesAt_OCL B hT hεr A zero).cut_C₂

theorem cover_at_OCL
    (hE : (S.goodCut_OCL B hT hεr).edgeSet =
      gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets 1 ∩
        (S.chain.toGaf02ChainE.cutQ_R74 1 ⁻¹' (S.goodCut_OCL B hT hεr).C₂ ∩
          {p | S.toE_RGC.toRowsSource_RGC.height p ≤ R.edgeLevel_R74})) :
    CutCoverFacts74 (S.closedStagesAt_OCL B hT hεr A zero).A
      (S.closedStagesAt_OCL B hT hεr A zero).cut := by
  have hF := S.goodCut_facts_OCL B hT hεr
  refine ⟨?_, ?_, ?_, fun _ b => b.elim0⟩
  · change ((⋃ i, range (zero.rows.piece i).map) ∪ ⋃ b, range (M.cusp_R74.piece b).map) ∪
      (S.closedStagesAt_OCL B hT hεr A zero).cut.slimSet ∪
        (S.closedStagesAt_OCL B hT hεr A zero).cut.M₂ = univ
    simp only [iUnion_of_empty, union_empty]
    rw [S.zeroRanges_at_OCL zero, S.slimSet_at_OCL B hT hεr A zero, S.M₂_at_OCL B hT hεr A zero,
      ← image_union, ← image_union, hF.2.2.1]
    exact image_univ_of_surjective M.ψ.toEquiv.surjective
  · change (S.closedStagesAt_OCL B hT hεr A zero).cut.slimSet ⊆ regionM1 zero.rows M.cusp_R74
    rw [S.slimSet_at_OCL B hT hεr A zero, S.regionM1_at_OCL zero, hF.1]
    exact image_mono inter_subset_left
  · rw [S.edgeSet_at_OCL B hT hεr A zero hE, S.M₂_at_OCL B hT hεr A zero]
    exact image_mono inter_subset_left

def fdc03RemainderAt_OCL
    (edge : EDP04WholeDiskExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (facts : CircleCutFacts74 (S.closedStagesAt_OCL B hT hεr A zero).A
      (S.closedStagesAt_OCL B hT hεr A zero).cut) :
    FDC03ActualRemainderU74 (S.closedStagesAt_OCL B hT hεr A zero) :=
  ⟨facts, S.cover_at_OCL B hT hεr A zero edge.edgeSet_eq⟩

end At

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
