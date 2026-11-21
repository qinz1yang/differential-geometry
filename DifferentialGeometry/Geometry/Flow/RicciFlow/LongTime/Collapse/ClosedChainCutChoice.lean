module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainCutDecomposition
public import DifferentialGeometry.Geometry.Collapse.ClosedGeometricExportsOfRows
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsNumericsOfRegister

@[expose] public section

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

theorem exists_closed_chain_with_cut_choice_facts (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∃ n : ℕ, ∀ m, n ≤ m →
        ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ D : ClosedCutChoice S S.bases74, ClosedCutDecompositionFacts D := by
  obtain ⟨T, hTU, -, -, h⟩ := register_yields_fdcFacts K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, -, -, n, hn⟩ := h R
  refine ⟨εr, δ, Λz, n, fun m hm => ?_⟩
  obtain ⟨M, hne, hx⟩ := hn m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hS, ⟨N⟩, hH⟩ := hx x₀
  obtain ⟨D, -, -, -, hD⟩ := exists_closedCutChoice_with_fdcFacts S.bases74 N (hH S.bases74)
  exact ⟨S, hS, D, hD⟩

end DifferentialGeometry.Geometry.Collapse
