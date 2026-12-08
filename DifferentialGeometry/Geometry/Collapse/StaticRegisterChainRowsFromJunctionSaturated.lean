module

public import DifferentialGeometry.Geometry.Collapse.CircleCutTrivialization
public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunction
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.RowFaceGeometry
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeRankTwo
public import DifferentialGeometry.Geometry.Collapse.ClosedZeroDomainExit
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainHprimCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (hεr : εr < 1 / 2)
  (A : SmoothStageBases S) (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))

abbrev stagesAtZ : ClosedStageGeometry (S.goodCut B hT hεr) (S.zeroDomainExit hεr) :=
  S.closedStagesAt B hT hεr A (S.zeroDomainExit hεr)

def edgeExitAtZ : EdgeCutExitWithCharts (S.stagesAtZ B hT hεr A) :=
  S.edgeExitAt2 B hT hNb hcw hεr A (S.zeroDomainExit hεr)
    (S.edgeCutFactsAt3 B hT hεr A (S.zeroDomainExit hεr) hNb hcw Htail)

def finalExitAtZ
    (hsat : (S.stagesAtZ B hT hεr A).cut.M₃ = (S.stagesAtZ B hT hεr A).cut.circleRegion) :
    CircleCutExitWithCharts (S.stagesAtZ B hT hεr A) :=
  S.circleCutExitOfFacts B hT hεr A (S.zeroDomainExit hεr)
    (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
    (S.circleCutFactsOfSaturation B hT hεr A (S.zeroDomainExit hεr) Htail hsat)

theorem closed_rows_of_face_descent_and_junction_rims
    (X : SlimExit (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut)
    (hsat : (S.stagesAtZ B hT hεr A).cut.M₃ = (S.stagesAtZ B hT hεr A).cut.circleRegion)
    (faces : JunctionFaceExitWithCharts (S.stagesAtZ B hT hεr A)
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr) X)
      (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
      (S.finalExitAtZ B hT hNb hcw hεr A Htail hsat))
    (rims : JunctionRimFacts (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut
      ((S.stagesAtZ B hT hεr A).rows
        (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr) X)
        (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
        (S.finalExitAtZ B hT hNb hcw hεr A Htail hsat)))
    (hdesc : ∀ e, CornerDescent faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) := by
  obtain ⟨Rw, L⟩ := S.closed_rows_of_stage_exits B hT hεr A (S.zeroDomainExit hεr) _ _ _ faces
    (JunctionRimExitWithCharts.ofCornerData faces rims hdesc hrank)
  exact ⟨Rw, L, exists_strongCertificate_of_rows Rw⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

section move_StaticRegisterChainHprimSlim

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

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz)

abbrev stageTwoStarProjection : S.blockSpace →L[ℝ] S.blockSpace :=
  (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 2).starProjection

theorem slimMap_eq (z : M.X) :
    S.chain.slimMap z = S.stageTwoStarProjection (S.chain.toStageChainWithPlanes.edgeBlockProj z) :=
  (gafStageQ_two_starProjection_one S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero _).symm

variable (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (hK : 5 ≤ K)
  (edge : EdgeCutExitWithCharts (S.stagesAtZ B hT hεr A))
  (final : CircleCutExitWithCharts (S.stagesAtZ B hT hεr A))

variable (zero : ZeroDomainExit S)

theorem slim_smooth
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    {Ne : Set S.blockSpace} {ee : S.blockSpace → ℝ} (hNo : IsOpen Ne)
    (hee : ContDiffOn ℝ ∞ ee Ne)
    (c₀ : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base)
    (z : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).source)
    (hzc : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).proj z = c₀)
    (hz : S.chain.slimMap (M.ψ.symm z.1) ∈ Ne) :
    let _ := A.edgeChartedSpace1
    ∃ U₀ : TopologicalSpace.Opens (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).Base, c₀ ∈ U₀ ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞
        (fun c => ee (S.stageTwoStarProjection (S.edgeVal B hT hεr A zero F c))) U₀ := by
  intro _
  have hev := S.contMDiff_edgeVal B hT hεr A zero F
  have hq : ContMDiff (𝓡 1) 𝓘(ℝ, S.blockSpace) ∞
      fun c => S.stageTwoStarProjection (S.edgeVal B hT hεr A zero F c) :=
    (S.stageTwoStarProjection.contDiff.contMDiff).comp hev
  refine ⟨⟨{c | S.stageTwoStarProjection (S.edgeVal B hT hεr A zero F c) ∈ Ne},
    hNo.preimage hq.continuous⟩, ?_, ?_⟩
  · change S.stageTwoStarProjection (S.edgeVal B hT hεr A zero F c₀) ∈ Ne
    rw [← hzc, S.edgeVal_proj B hT hεr A zero F z, ← S.slimMap_eq]
    exact hz
  · exact hee.contMDiffOn.comp hq.contMDiffOn (fun c hc => hc)

theorem slim_eq
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (ee : S.blockSpace → ℝ) (x : W.Carrier) (hx : x ∈ (edgeBundleOfCut
      (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).source) :
    ee (S.chain.slimMap (M.ψ.symm x)) =
      ee (S.stageTwoStarProjection (S.edgeVal B hT hεr A zero F
        ((edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
          (S.closedStagesAt B hT hεr A zero).cut F).proj ⟨x, hx⟩))) := by
  rw [S.edgeVal_proj B hT hεr A zero F ⟨x, hx⟩, S.slimMap_eq]

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

end move_StaticRegisterChainHprimSlim

section move_StaticRegisterChainLocalFacesHoriz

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

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (hK : 5 ≤ K)
  (edge : EdgeCutExitWithCharts (S.stagesAtZ B hT hεr A))
  (final : CircleCutExitWithCharts (S.stagesAtZ B hT hεr A))

theorem circle_fibre_E_eq (zero : ZeroDomainExit S)
    (Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (x y : Rw.circle.domain) (hxy : Rw.circle.proj y = Rw.circle.proj x) :
    S.chain.toChain.E (M.ψ.symm x) = S.chain.toChain.E (M.ψ.symm y) := by
  have hπ0 := gafStageQ_zero_starProjection
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas
  have hxp : (x : W.Carrier) ∈ (S.closedStagesAt B hT hεr A zero).A.circle.parent :=
    (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent_le _ x.2
  have hyp : (y : W.Carrier) ∈ (S.closedStagesAt B hT hεr A zero).A.circle.parent :=
    (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent_le _ y.2
  have hqx := (S.closedStagesAt B hT hεr A zero).circle_ident.proj_eq ⟨x, hxp⟩
  have hqy := (S.closedStagesAt B hT hεr A zero).circle_ident.proj_eq ⟨y, hyp⟩
  have hq : S.chain.toStageChainWithPlanes.cutQ 0 (M.ψ.symm y) =
      S.chain.toStageChainWithPlanes.cutQ 0 (M.ψ.symm x) :=
    hqy.symm.trans ((congrArg (fun v : (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen =>
      (S.closedStagesAt B hT hεr A zero).ιcircle v.1) hxy).trans hqx)
  have h : (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 0).starProjection
        (S.chain.toChain.E (M.ψ.symm y)) =
    (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 0).starProjection
        (S.chain.toChain.E (M.ψ.symm x)) := hq
  rw [hπ0, hπ0] at h
  exact h.symm

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

end move_StaticRegisterChainLocalFacesHoriz

section move_StaticRegisterChainRowsFromJunctionResiduals

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem closed_rowsAt_of_residuals {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (N : ClosedRowsNumerics R εr)
    (B : ClosedStageBases S)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt))
    (hres : ∃ (Ab : SmoothStageBases S)
      (X : SlimExit (S.stagesAtZ B N.strategy_below N.eps_lt Ab).A
        (S.stagesAtZ B N.strategy_below N.eps_lt Ab).cut)
      (hsat : (S.stagesAtZ B N.strategy_below N.eps_lt Ab).cut.M₃ =
        (S.stagesAtZ B N.strategy_below N.eps_lt Ab).cut.circleRegion)
      (faces : JunctionFaceExitWithCharts (S.stagesAtZ B N.strategy_below N.eps_lt Ab)
        (S.slimCutExit B N.strategy_below N.eps_lt Ab (S.zeroDomainExit N.eps_lt) X)
        (S.edgeExitAtZ B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail)
        (S.finalExitAtZ B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail hsat))
      (rims : JunctionRimFacts (S.stagesAtZ B N.strategy_below N.eps_lt Ab).A
        (S.stagesAtZ B N.strategy_below N.eps_lt Ab).cut
        ((S.stagesAtZ B N.strategy_below N.eps_lt Ab).rows
          (S.slimCutExit B N.strategy_below N.eps_lt Ab (S.zeroDomainExit N.eps_lt) X)
          (S.edgeExitAtZ B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail)
          (S.finalExitAtZ B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail hsat))),
      Nonempty (∀ e, CornerDescent faces.facts rims e) ∧
        ∀ e, ∃ Kr : CornerRank faces.facts rims e, Nonempty (CornerDescended Kr)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw := by
  obtain ⟨Ab, X, hsat, faces, rims, ⟨hdesc⟩, hrank⟩ := hres
  obtain ⟨Rw, L, -⟩ := S.closed_rows_of_face_descent_and_junction_rims B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab
    Htail X hsat faces rims hdesc hrank
  exact ⟨Rw, L⟩

end DifferentialGeometry.Geometry.Collapse

end move_StaticRegisterChainRowsFromJunctionResiduals
