import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
import DifferentialGeometry.Geometry.Fibration.StageChainSmoothBases
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSmoothBases
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainRowsEZ

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

end ClosedChainEZRowsSource

namespace SmoothStageBasesOn74

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainEZRowsSource K R M δ εr Λz}

end SmoothStageBasesOn74

theorem register_yields_smoothBases (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : ClosedChainEZRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ Ab : SmoothStageBases74 S, Ab = S.smoothBases74 ∧
              (∀ j, IsOpen (gafStageDomain5
                S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets j)) ∧
              (∀ j p, S.toE.toRowsSource.stageMap j p =
                S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j p)) ∧
              (let _ := Ab.circleChartedSpace
               IsManifold 𝓘(ℝ, ℝ²) ∞ (S.chain.toChain.finalBase 0)) := by
  obtain ⟨T, hTU, hv, hNb, hcw, hR⟩ := exists_closedChainEZRowsSource K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hv, hNb, hcw, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, hne, hS⟩ := ht m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hS0⟩ := hS x₀
  exact ⟨S, hS0, S.smoothBases74, rfl, S.smoothBases74.proj.domain_open,
    S.smoothBases74.stageMap_ident, S.smoothBases74.circle_isManifold.1⟩

end DifferentialGeometry.Geometry.Collapse
