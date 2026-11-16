module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeRegion
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageLocalFacesClass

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

theorem frontier_classification (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (F : JunctionFaceFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut Rw)
    (rimBase : Rw.edge.Base → Rw.circle.Base)
    (hrim : ∀ c ∈ Rw.edge.cbase, Rw.edge.rim c = Rw.circle.fibre (rimBase c))
    {c : Rw.circle.Base} (hc : c ∈ frontier Rw.circle.cbase) :
    (∃ c' ∈ Rw.edge.cbase, c' ∉ frontier Rw.edge.cbase ∧ c = rimBase c') ∨
      (∃ e : Rw.edge.EdgeEnd, c = rimBase e.1) ∨
      ∃ (x₀ : W.Carrier) (Fl : Rw.slimPieces.ResidualFace), x₀ ∈ Rw.circle.fibre c ∧
        x₀ ∈ Rw.slimPieces.residualSet Fl ∧
        ∀ x ∈ Rw.circle.fibre c, x ∉ (S.closedStagesAt B hT hεr A zero).cut.edgeSet :=
  Rw.frontier_classification F rimBase hrim
    (S.cut_edgeSet_inter_M₃_eq_vertical B hT hεr A zero hNb hcw Rw.edgeFacts)
    (S.cut_cover_facts B hT hεr A zero (S.goodCut_edgeSet_eq B hT hεr hNb hcw)).edgeSet_subset_M₂
    hc

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
