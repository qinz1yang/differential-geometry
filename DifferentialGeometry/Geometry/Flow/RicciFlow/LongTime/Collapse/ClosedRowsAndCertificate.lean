module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StageRowAndCutCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.StaticRegisterChainGate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainCutDecomposition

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

theorem stage_row_closed_rows_and_certificate (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (B : ClosedStageBases S) (N : ClosedRowsNumerics S) (hK : 5 ≤ K) (A : SmoothStageBases S)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt)) :
    type_of% (S.stage_row_and_cut_cover B N hK A Htail) ∧
      ∃ Rw : Rows W (BoundaryTori.empty W),
        ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw ∧
        Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  ⟨S.stage_row_and_cut_cover B N hK A Htail,
    S.closed_rows_and_certificate B N.strategy_below N.eps_lt A hK N.nb_eq N.cw_eq Htail⟩

end ClosedChainOrientedRowsSource

theorem exists_register_with_closed_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : ClosedRowsNumerics S, ∃ Hm : ∀ B : ClosedStageBases S,
              ClosedCutDecompositionFactsForAllChoices S B, ∀ (B : ClosedStageBases S) (Ab : SmoothStageBases S),
              type_of% (S.stage_row_and_cut_cover B N (le_trans (by norm_num) hK) Ab
                ((Hm B).facts _)) ∧
              ∃ Rw : Rows (Wseq m) (BoundaryTori.empty (Wseq m)),
                ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw ∧
                Nonempty (StrongCertificate (Wseq m) (BoundaryTori.empty (Wseq m))) :=
  (register_yields_fdcFacts K hK A hA Wseq gseq hf hg).imp fun T hT R =>
    (hT.2.2.2 R).imp fun εr h1 => h1.imp fun δ h2 => h2.imp fun Λz h3 =>
      ⟨h3.1, h3.2.1, h3.2.2.imp fun n hn m hm => (hn m hm).imp fun M h4 =>
        ⟨h4.1, fun x₀ => (h4.2 x₀).imp fun S h5 =>
          ⟨h5.1, h5.2.1.elim fun N => ⟨N, h5.2.2, fun B Ab =>
            S.stage_row_closed_rows_and_certificate B N (le_trans (by norm_num) hK) Ab
              ((h5.2.2 B).facts _)⟩⟩⟩⟩

end DifferentialGeometry.Geometry.Collapse
