module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.StaticRegisterChainHprim

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K)}
  {R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz)
  (hT : Collapse.ClosedStrategyBelow T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)))
  (hεr : εr < 1 / 2)

theorem _root_.DifferentialGeometry.Geometry.Collapse.ClosedChainOrientedRowsSource.closed_rows_and_certificate (A : Collapse.SmoothStageBases S) (hK : 5 ≤ K)
    (hNb : T.Nb = Collapse.maxNb) (hcw : T.cw = Collapse.maxCw)
    (Htail : Collapse.ClosedCutDecompositionFacts (S.goodCut hT hεr)) :
    ∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W),
      Collapse.ClosedRowsLinkAt S (S.goodCut hT hεr) Rw ∧
      Nonempty (StrongCertificate W (Geometrization.GraphPresentation.BoundaryTori.empty W)) :=
  S.closed_rows_of_rows_certificate hT hεr A hK hNb hcw Htail (S.edge_end_has_local_model hT hεr A hK hNb hcw Htail)

end At

end ClosedChainOrientedRowsSource

theorem closed_rowsAt_all (K : ℕ) (hK : 5 ≤ K) :
    ∀ (T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K))
      (R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) (W : CompactCarrier.{0})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ)
      (S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz) (N : Collapse.ClosedRowsNumerics R εr),
      Collapse.ClosedCutDecompositionFacts (S.goodCut N.strategy_below N.eps_lt) →
      ∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W),
        Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw := by
  intro T R W g M δ εr Λz S N Htail
  obtain ⟨Rw, L, -⟩ := S.closed_rows_and_certificate N.strategy_below N.eps_lt S.smoothBases hK
    N.nb_eq N.cw_eq Htail
  exact ⟨Rw, L⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse
