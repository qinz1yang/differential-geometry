import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainStagesCutOCL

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

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

theorem zeroRanges_at_OCL (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (zero : ZSP02SmoothExit74 S) :
    ⋃ i, range (zero.rows.piece i).map = M.ψ '' S.chain.zeroUnion := by
  obtain ⟨σ, hσ⟩ := zero.link
  have h : ∀ i, range (zero.rows.piece i).map = M.ψ '' S.zeroDom74 (σ i) := fun i => (hσ i).1
  simp only [h]
  rw [σ.surjective.iUnion_comp (fun k => M.ψ '' S.zeroDom74 k), ← image_iUnion]
  rfl

theorem regionM1_at_OCL (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (zero : ZSP02SmoothExit74 S) :
    regionM1 zero.rows M.cusp = M.ψ '' S.chain.toGaf02ChainE.cutM1 := by
  unfold regionM1
  simp only [iUnion_of_empty, union_empty]
  rw [S.zeroRanges_at_OCL zero, ← image_interior M.ψ, Gaf02ChainE.cutM1]
  exact (image_compl_eq M.ψ.toEquiv.bijective).symm

section At

variable (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (zero : ZSP02SmoothExit74 S)

theorem slimSet_at_OCL :
    (S.closedStagesAt B hT hεr A zero).cut.slimSet =
      M.ψ '' (S.goodCut B hT hεr).slimSet :=
  slimSetW_of_stage (S.closedStagesAt B hT hεr A zero).slim_ident
    (S.closedStagesAt B hT hεr A zero).cut_D₃

theorem M₂_at_OCL :
    (S.closedStagesAt B hT hεr A zero).cut.M₂ = M.ψ '' (S.goodCut B hT hεr).M₂ := by
  change regionM1 zero.rows M.cusp \ relInt (regionM1 zero.rows M.cusp)
    (S.closedStagesAt B hT hεr A zero).cut.slimSet = _
  rw [S.regionM1_at_OCL zero, S.slimSet_at_OCL B hT hεr A zero, relInt_image M.ψ,
    ← image_sdiff (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective, (S.goodCut B hT hεr).M₂_eq]
  rfl

theorem edgeSet_at_OCL
    (hE : (S.goodCut B hT hεr).edgeSet =
      gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets 1 ∩
        (S.chain.toGaf02ChainE.cutQ 1 ⁻¹' (S.goodCut B hT hεr).C₂ ∩
          {p | S.toE.toRowsSource.height p ≤ R.edgeLevel})) :
    (S.closedStagesAt B hT hεr A zero).cut.edgeSet =
      M.ψ '' (S.goodCut B hT hεr).edgeSet := by
  rw [hE]
  exact edgeSetWU_of_stage (S.closedStagesAt B hT hεr A zero).edge_ident
    (S.closedStagesAt B hT hεr A zero).edge_height
    (S.closedStagesAt B hT hεr A zero).edge_level
    (S.closedStagesAt B hT hεr A zero).cut_C₂

theorem cover_at_OCL
    (hE : (S.goodCut B hT hεr).edgeSet =
      gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets 1 ∩
        (S.chain.toGaf02ChainE.cutQ 1 ⁻¹' (S.goodCut B hT hεr).C₂ ∩
          {p | S.toE.toRowsSource.height p ≤ R.edgeLevel})) :
    CutCoverFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut := by
  have hF := S.goodCut_facts B hT hεr
  refine ⟨?_, ?_, ?_, fun _ b => b.elim0⟩
  · change ((⋃ i, range (zero.rows.piece i).map) ∪ ⋃ b, range (M.cusp.piece b).map) ∪
      (S.closedStagesAt B hT hεr A zero).cut.slimSet ∪
        (S.closedStagesAt B hT hεr A zero).cut.M₂ = univ
    simp only [iUnion_of_empty, union_empty]
    rw [S.zeroRanges_at_OCL zero, S.slimSet_at_OCL B hT hεr A zero, S.M₂_at_OCL B hT hεr A zero,
      ← image_union, ← image_union, hF.2.2.1]
    exact image_univ_of_surjective M.ψ.toEquiv.surjective
  · change (S.closedStagesAt B hT hεr A zero).cut.slimSet ⊆ regionM1 zero.rows M.cusp
    rw [S.slimSet_at_OCL B hT hεr A zero, S.regionM1_at_OCL zero, hF.1]
    exact image_mono inter_subset_left
  · rw [S.edgeSet_at_OCL B hT hεr A zero hE, S.M₂_at_OCL B hT hεr A zero]
    exact image_mono inter_subset_left

def fdc03RemainderAt
    (edge : EDP04WholeDiskExitU74 (S.closedStagesAt B hT hεr A zero))
    (facts : CircleCutFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut) :
    FDC03ActualRemainderU74 (S.closedStagesAt B hT hεr A zero) :=
  ⟨facts, S.cover_at_OCL B hT hεr A zero edge.edgeSet_eq⟩

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
