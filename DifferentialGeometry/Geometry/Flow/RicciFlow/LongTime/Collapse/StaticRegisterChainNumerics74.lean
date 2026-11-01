import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCutChoiceRegister74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExitsOfRows74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainNumerics74
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainCutChoiceRegister74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem register_yields_numerics (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∀ m, R.later.tail ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainEZRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            Nonempty (ClosedRowsNumericsAt74 S) := by
  obtain ⟨T, hTU, hNb, hcw, h⟩ := register_yields_cutChoice K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hNb, hcw, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, hεr0, hεr14, hm⟩ := h R
  refine ⟨εr, δ, Λz, hεr0, hεr14, fun m hmt => ?_⟩
  obtain ⟨M, hne, hx⟩ := hm m hmt
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hS, -⟩ := hx x₀
  exact ⟨S, hS, ⟨closedRowsNumerics_of_register hTU.below hNb hcw
    (hεr14.trans (by norm_num : (1 : ℝ) / 4 < 1 / 2)) S⟩⟩

end DifferentialGeometry.Geometry.Collapse
