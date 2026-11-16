module

public import DifferentialGeometry.Geometry.Collapse.CutChoiceErrorBound
public import DifferentialGeometry.Geometry.Collapse.ClosedGeometricExportsOfRows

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

theorem closedRowsNumerics_of_register {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (hεr : εr < 1 / 2)
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) : ClosedRowsNumerics S := by
  obtain ⟨-, -, hgram, -⟩ := hT.complete_caps
  obtain ⟨hγ0, hγ1, -⟩ := R.gram_request_of_below hgram
  exact ⟨hεr, R.later.qe_le_half, hγ0.le,
    hγ1.le.trans (by norm_num : (1 : ℝ) / 100 ≤ 3 / 4),
    (R.later.e₀_lt.trans_le (min_le_left _ _)).le, hT, hNb, hcw⟩

end DifferentialGeometry.Geometry.Collapse
