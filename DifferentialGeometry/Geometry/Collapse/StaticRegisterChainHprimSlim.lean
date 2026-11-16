module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainHprimCore
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionSaturated

@[expose] public section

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
