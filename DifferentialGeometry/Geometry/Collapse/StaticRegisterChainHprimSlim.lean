import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFacesLabel
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainHprimCore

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

variable (S : ClosedChainEZRowsSource K R M δ εr Λz)

abbrev stageQ2 : S.blockSpace →L[ℝ] S.blockSpace :=
  (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 2).starProjection

theorem slimMap_eq (z : M.X) :
    S.chain.slimMap z = S.stageQ2 (S.chain.toGaf02ChainE.edgeBlockProj z) :=
  (gafStageQ_two_starProjection_one S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero _).symm

variable (B : ClosedBases74 S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (hK : 5 ≤ K)
  (edge : EDP04WholeDiskExitU74 (S.stagesAtZ B hT hεr A))
  (final : FDC03ActualRemainderU74 (S.stagesAtZ B hT hεr A))

variable (zero : ZSP02SmoothExit74 S)

theorem slim_smooth
    (F : EdgeCutFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    {Ne : Set S.blockSpace} {ee : S.blockSpace → ℝ} (hNo : IsOpen Ne)
    (hee : ContDiffOn ℝ ∞ ee Ne)
    (c₀ : (edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base)
    (z : (edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).source)
    (hzc : (edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).proj z = c₀)
    (hz : S.chain.slimMap (M.ψ.symm z.1) ∈ Ne) :
    let _ := A.edgeChartedSpace1
    ∃ U₀ : TopologicalSpace.Opens (edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).Base, c₀ ∈ U₀ ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞
        (fun c => ee (S.stageQ2 (S.edgeVal B hT hεr A zero F c))) U₀ := by
  intro _
  have hev := S.contMDiff_edgeVal B hT hεr A zero F
  have hq : ContMDiff (𝓡 1) 𝓘(ℝ, S.blockSpace) ∞
      fun c => S.stageQ2 (S.edgeVal B hT hεr A zero F c) :=
    (S.stageQ2.contDiff.contMDiff).comp hev
  refine ⟨⟨{c | S.stageQ2 (S.edgeVal B hT hεr A zero F c) ∈ Ne},
    hNo.preimage hq.continuous⟩, ?_, ?_⟩
  · change S.stageQ2 (S.edgeVal B hT hεr A zero F c₀) ∈ Ne
    rw [← hzc, S.edgeVal_proj B hT hεr A zero F z, ← S.slimMap_eq]
    exact hz
  · exact hee.contMDiffOn.comp hq.contMDiffOn (fun c hc => hc)

theorem slim_eq
    (F : EdgeCutFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (ee : S.blockSpace → ℝ) (x : W.Carrier) (hx : x ∈ (edgeBundle74
      (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).source) :
    ee (S.chain.slimMap (M.ψ.symm x)) =
      ee (S.stageQ2 (S.edgeVal B hT hεr A zero F
        ((edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
          (S.closedStagesAt B hT hεr A zero).cut F).proj ⟨x, hx⟩))) := by
  rw [S.edgeVal_proj B hT hεr A zero F ⟨x, hx⟩, S.slimMap_eq]

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
