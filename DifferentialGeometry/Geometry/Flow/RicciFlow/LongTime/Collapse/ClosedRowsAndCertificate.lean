module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StageRowAndCutCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.StaticRegisterChainGate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainCutDecomposition

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K)}
  {R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

theorem _root_.DifferentialGeometry.Geometry.Collapse.ClosedChainOrientedRowsSource.stage_row_closed_rows_and_certificate (S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz)
    (N : Collapse.ClosedRowsNumerics R εr) (hK : 5 ≤ K) (A : Collapse.SmoothStageBases S)
    (Htail : Collapse.ClosedCutDecompositionFacts (S.goodCut N.strategy_below N.eps_lt)) :
    type_of% (S.stage_row_and_cut_cover N hK A Htail) ∧
      ∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W),
        Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw ∧
        Nonempty (StrongCertificate W (Geometrization.GraphPresentation.BoundaryTori.empty W)) :=
  ⟨S.stage_row_and_cut_cover N hK A Htail,
    S.closed_rows_and_certificate N.strategy_below N.eps_lt A hK N.nb_eq N.cw_eq Htail⟩

end ClosedChainOrientedRowsSource

theorem exists_register_with_closed_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : Collapse.ClosedRowsNumerics R εr, ∃ Hm :
              Collapse.ClosedCutDecompositionFactsForAllChoices S, ∀ (Ab : Collapse.SmoothStageBases S),
              type_of% (S.stage_row_and_cut_cover N (le_trans (by norm_num) hK) Ab
                (Hm.facts _)) ∧
              ∃ Rw : Rows (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m)),
                Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw ∧
                Nonempty (StrongCertificate (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m))) :=
  (register_yields_fdcFacts K hK A hA Wseq gseq hf hg).imp fun T hT R =>
    (hT.2.2.2 R).imp fun εr h1 => h1.imp fun δ h2 => h2.imp fun Λz h3 =>
      ⟨h3.1, h3.2.1, h3.2.2.imp fun n hn m hm => (hn m hm).imp fun M h4 =>
        ⟨h4.1, fun x₀ => (h4.2 x₀).imp fun S h5 =>
          ⟨h5.1, h5.2.1.elim fun N => ⟨N, h5.2.2, fun Ab =>
            S.stage_row_closed_rows_and_certificate N (le_trans (by norm_num) hK) Ab
              (h5.2.2.facts _)⟩⟩⟩⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
