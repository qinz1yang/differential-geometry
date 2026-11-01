import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeStage74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeStageRecord74
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainRowsEZ

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

end ClosedChainEZRowsSource

theorem register_yields_edgeStage (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : ClosedChainEZRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ E : EdgeStage74 (Wseq m), E.parent = S.edgeParent ∧
              E.level = 4 * R.later.excl.Δ := by
  obtain ⟨T, hTU, -, hNb, hcw, hR⟩ := exists_closedChainEZRowsSource K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hNb, hcw, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, hne, hS⟩ := ht m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hS0⟩ := hS x₀
  exact ⟨S, hS0, S.edgeStage74 S.smoothBases74,
    S.edgeStage74_parent S.smoothBases74, S.edgeStage74_level S.smoothBases74⟩

end DifferentialGeometry.Geometry.Collapse
