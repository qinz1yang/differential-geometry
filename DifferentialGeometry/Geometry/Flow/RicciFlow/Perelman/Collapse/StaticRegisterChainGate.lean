module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.StaticRegisterChainHprim

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2)

theorem closed_rows_and_certificate (A : SmoothStageBases S) (hK : 5 ≤ K)
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  S.closed_rows_of_rows_certificate B hT hεr A hK hNb hcw Htail (S.edge_end_has_local_model B hT hεr A hK hNb hcw Htail)

end At

end ClosedChainOrientedRowsSource

theorem closed_rowsAt_all (K : ℕ) (hK : 5 ≤ K) :
    ∀ (T : ClosedStaticThresholds (earlyDataShared K))
      (R : ClosedStaticRegister (earlyDataShared K) T) (W : CompactCarrier.{0})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ)
      (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (N : ClosedRowsNumerics S)
      (B : ClosedStageBases S),
      ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt) →
      ∃ Rw : Rows W (BoundaryTori.empty W),
        ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw := by
  intro T R W g M δ εr Λz S N B Htail
  obtain ⟨Rw, L, -⟩ := S.closed_rows_and_certificate B N.strategy_below N.eps_lt S.smoothBases hK
    N.nb_eq N.cw_eq Htail
  exact ⟨Rw, L⟩

end DifferentialGeometry.Geometry.Collapse
