import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCutDecomposition
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCut
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsOfExports
import DifferentialGeometry.Geometry.Collapse.ClosedCutTransport
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsAtGoodCut

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_closed_rows_and_rimProduct_certificate_of_remainingRowExits (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, ∀ m, n ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : ClosedRowsNumerics S, ∀ B : ClosedStageBases S,
              RemainingRowExits S B (S.goodCut B N.strategy_below N.eps_lt) →
                ∃ Rw : Rows (Wseq m) (BoundaryTori.empty (Wseq m)),
                  ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw ∧
                  Nonempty (StrongCertificate (Wseq m) (BoundaryTori.empty (Wseq m))) := by
  refine (register_yields_fdcFacts K hK A hA Wseq gseq hf hg).elim fun T hT => ?_
  refine ⟨T, fun R => ?_⟩
  refine (hT.2.2.2 R).elim fun εr hεr => ?_
  refine hεr.elim fun δ hδ => ?_
  refine hδ.elim fun Λz hΛz => ?_
  refine ⟨εr, δ, Λz, hΛz.1, hΛz.2.1, ?_⟩
  refine hΛz.2.2.elim fun n hn => ?_
  refine ⟨n, fun m hm => ?_⟩
  refine (hn m hm).elim fun M hM => ?_
  refine ⟨M, hM.1, fun x₀ => ?_⟩
  refine (hM.2 x₀).elim fun S hS => ?_
  refine hS.2.1.elim fun N => ?_
  exact ⟨S, hS.1, N, fun B Hrows =>
    exists_rows_link_of_numerics S B N (hS.2.2 B) Hrows⟩

end DifferentialGeometry.Geometry.Collapse
