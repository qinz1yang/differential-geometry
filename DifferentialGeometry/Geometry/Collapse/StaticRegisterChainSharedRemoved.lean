module

public import DifferentialGeometry.Geometry.Collapse.ClosedCutCover
public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageSharedRemoved
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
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

theorem sharedFace_endSet_subset_relInt (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut) :
    ∀ σ : SharedFace Rw.slimPieces, Rw.slimPieces.endSet σ.1 ⊆
      Topology.relInterior (zeroCuspComplement (S.closedStagesAt B hT hεr A zero).A.zero
        (S.closedStagesAt B hT hεr A zero).A.cusp)
        (S.closedStagesAt B hT hεr A zero).cut.slimSet :=
  shared_removed Rw (S.zero_piece_boundary_slim_relInt B hT hεr A zero)

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
