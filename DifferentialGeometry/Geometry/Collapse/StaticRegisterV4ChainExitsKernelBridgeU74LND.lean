import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainRowsOfExportsU74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.ExitsKernelU74LND

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Bridge

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}

def ClosedCutChoice74.stageIdentData_LND (D : ClosedCutChoice74 S B) :
    StageIdentData_LND M.X (ClosedBlock74 S) where
  qs := S.chain.slimMap_ZSP35
  q1 := S.chain.toGaf02ChainE.cutQ_R74 1
  q0 := S.chain.toGaf02ChainE.cutQ_R74 0
  U₂ := gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets 1
  hS := S.toE_RGC.toRowsSource_RGC.height
  lvl := R.edgeLevel_R74
  slimC3 := S.chain.slimC3_ZSP35
  slab := S.chain.toChain.slimSlabImage_ZSP35
  faces := S.chain.slimFacePoints_ZSP35
  K₃ := D.K₃.carrier
  D₃ := D.D₃.carrier
  C₂ := D.C₂
  C₁ := D.C₁
  eO := D.edgeBaseOpen
  cO := D.circleBaseOpen

def ClosedStageGeometryU74.toKernel_LND {D : ClosedCutChoice74 S B} {zero : ZSP02SmoothExit74 S}
    (P : ClosedStageGeometryU74 D zero) :
    StageGeometryKernelU_LND M.ψ.toEquiv zero.rows M.cusp_R74 D.stageIdentData_LND where
  slim := P.slim
  edge := P.edge
  circle := P.circle
  ιslim := P.ιslim
  ιedge := P.ιedge
  ιcircle := P.ιcircle
  slim_ident := P.slim_ident
  edge_ident := P.edge_ident
  circle_ident := P.circle_ident
  slim_C₃ := P.slim_C₃
  slim_slab := P.slim_slab
  slim_faces := P.slim_faces
  edge_height := P.edge_height
  edge_level := P.edge_level
  cut := P.cut
  cut_K₃ := P.cut_K₃
  cut_D₃ := P.cut_D₃
  cut_C₂ := P.cut_C₂
  cut_C₁ := P.cut_C₁
  cut_edgeOpen := P.cut_edgeOpen
  cut_circleOpen := P.cut_circleOpen
  comp := P.comp
  comp_eq := P.comp_eq

def ClosedExitsOverU74.toKernel_LND {D : ClosedCutChoice74 S B} (O : ClosedExitsOverU74 D) :
    ExitsKernelU_LND M.ψ.toEquiv O.zero.rows M.cusp_R74 D.stageIdentData_LND S.zeroDom74
      S.zeroInner74 S.zeroOuter74 S.zeroUV74 D.edgeSet where
  zero := O.zero.link
  stages := O.stages.toKernel_LND
  geometry := O.stages.geometry O.slim O.edge O.final O.faces O.rims
  edgeSet_eq := O.edge.edgeSet_eq

theorem ClosedExitsOverU74.rows_tables_LND {D : ClosedCutChoice74 S B}
    (O : ClosedExitsOverU74 D) (hCV : D.C₂ ⊆ D.edgeBaseOpen)
    (hM3 : D.M₃ = S.chain.toGaf02ChainE.cutQ_R74 0 ⁻¹' D.C₁) :
    ∃ Rw : FC39RowsV2 W (BoundaryTori.empty W),
      ZeroLink_LND74 M.ψ.toEquiv Rw.zero S.zeroDom74 S.zeroInner74 S.zeroOuter74 S.zeroUV74 ∧
      SlimLink_LND74 M.ψ.toEquiv Rw.slim
        (fun c : ActualComponent D.D₃.carrier => S.chain.slimMap_ZSP35 ⁻¹' c.1)
        (S.chain.slimMap_ZSP35 ⁻¹' D.D₃.carrier) ∧
      EdgeLinkU_LND74 M.ψ.toEquiv Rw.edge (S.chain.toGaf02ChainE.cutQ_R74 1)
        S.toE_RGC.toRowsSource_RGC.height R.edgeLevel_R74 D.edgeBaseOpen D.C₂
        (gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets 1)
        D.edgeSet ∧
      CircleLink_LND74 M.ψ.toEquiv Rw.circle (S.chain.toGaf02ChainE.cutQ_R74 0)
        D.circleBaseOpen D.C₁ (S.chain.toGaf02ChainE.cutQ_R74 0 ⁻¹' D.circleBaseOpen) D.M₃ :=
  by
    obtain ⟨Rw, L⟩ :=
      rows_of_smooth_stage_geometry74 O.stages.A O.stages.cut
        (O.stages.geometry O.slim O.edge O.final O.faces O.rims)
    refine ⟨Rw, ?_, ?_, ?_, ?_⟩
    · rw [L.zeroSlim.zero_eq]
      exact O.zero.link
    · exact slimLink_of_stage_LND74 L.zeroSlim O.stages.slim_ident O.stages.cut_D₃
        O.stages.comp O.stages.comp_eq
    · exact edgeLinkU_of_stage_LND74 L.edge O.stages.edge_ident O.stages.edge_height
        O.stages.cut_edgeOpen O.stages.edge_level O.stages.cut_C₂ hCV O.edge.edgeSet_eq
    · exact circleLink_of_stage_LND74 L.circle O.stages.circle_ident O.stages.cut_circleOpen
        O.stages.cut_C₁ hM3

end Bridge

end DifferentialGeometry.Geometry.Collapse
