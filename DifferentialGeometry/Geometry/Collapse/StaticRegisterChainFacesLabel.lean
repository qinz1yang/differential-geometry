import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFacesCore
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFacesEnd
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainZeroLabel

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

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (hK : 5 ≤ K)
  (edge : EdgeCutExitWithCharts (S.stagesAtZ B hT hεr A))
  (final : CircleCutExitWithCharts (S.stagesAtZ B hT hεr A))

abbrev rows3 :
    StageCutRows74 (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut :=
  (S.stagesAtZ B hT hεr A).rows
    (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr) (S.slimExitAt3 B hT hεr A hK))
    edge final

theorem edge_disk_subset_residual_face (Htail : ClosedFdcFacts74 (S.goodCut B hT hεr))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (e : (S.rows3 B hT hεr A hK edge final).edge.EdgeEnd) :
    ∃ Fl : (S.rows3 B hT hεr A hK edge final).slimPieces.ResidualFace,
      (S.rows3 B hT hεr A hK edge final).edge.disk e.1 ⊆
        (S.rows3 B hT hεr A hK edge final).slimPieces.residualSet Fl := by
  have hcases := S.edgeEnd_cases B hT hεr A (S.zsp02SmoothExit74 hεr) Htail hNb hcw
    (S.rows3 B hT hεr A hK edge final).edgeFacts e.1 e.2
  have hdisk : ∀ z, z ∈ (S.rows3 B hT hεr A hK edge final).edge.disk e.1 → ∃ y : M.X,
      S.chain.toGaf02ChainE.cutQ 1 y =
        (S.closedStagesAt B hT hεr A (S.zsp02SmoothExit74 hεr)).ιedge e.1.1 ∧
        S.toE.toRowsSource.height y ≤
          (S.closedStagesAt B hT hεr A (S.zsp02SmoothExit74 hεr)).A.edge.level ∧
        M.ψ.toEquiv y = z := by
    intro z hz
    have hz' := (Set.ext_iff.1 (edgeBundle74_disk_eq
      (S.closedStagesAt B hT hεr A (S.zsp02SmoothExit74 hεr)).cut M.ψ.toEquiv
      (S.chain.toGaf02ChainE.cutQ 1)
      (S.closedStagesAt B hT hεr A (S.zsp02SmoothExit74 hεr)).ιedge
      S.toE.toRowsSource.height
      (S.rows3 B hT hεr A hK edge final).edgeFacts
      (S.closedStagesAt B hT hεr A (S.zsp02SmoothExit74 hεr)).edge_ident.proj_eq
      (S.closedStagesAt B hT hεr A (S.zsp02SmoothExit74 hεr)).edge_ident.emb.injective
      (S.edge_parent_of_below B hT hεr A (S.zsp02SmoothExit74 hεr))
      (S.closedStagesAt B hT hεr A (S.zsp02SmoothExit74 hεr)).edge_height e.1) z).1 hz
    obtain ⟨y, ⟨h1, h2⟩, hy⟩ := hz'
    exact ⟨y, h1, h2, hy⟩
  rcases hcases with ⟨k, hk⟩ | ⟨k, b, hyC, hfree⟩
  · obtain ⟨i, Fm, hdiskF, hunsh⟩ := S.exists_unmatched_zero_boundary_face_of_edge_disk B hT hεr A (S.zsp02SmoothExit74 hεr)
      (S.rows3 B hT hεr A hK edge final) e k hk
    exact ⟨Sum.inl ⟨Sum.inl ⟨i, Fm⟩, hunsh⟩, hdiskF⟩
  · have hF3 : (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints := by
      intro hF
      rw [← (S.chain.slim_boundary_eq hεr).2] at hF
      exact hF.2 hyC
    obtain ⟨en, -, -, hset⟩ := S.exists_newEnd_of_arcEnd B hT hεr A hK k b hF3
    refine ⟨Sum.inr en, fun z hz => ?_⟩
    obtain ⟨y, hq, hH, rfl⟩ := hdisk z hz
    have hmem : y ∈ S.chain.slimMap ⁻¹' {(S.chain.slimD₃ hεr).arc k (iccEnd b)} :=
      hfree y hq hH
    have hz2 : M.ψ y ∈ M.ψ '' (S.chain.slimMap ⁻¹'
        {(S.chain.slimD₃ hεr).arc k (iccEnd b)}) := ⟨y, hmem, rfl⟩
    change M.ψ.toEquiv y ∈ (S.slimPieces3 B hT hεr A hK).endSet en.1
    rw [hset]
    exact hz2

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
