module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.StaticRegisterChainFacesLabel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.StaticRegisterChainFaceBoundary
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSharedRemoved
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageFaceDisjoint
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFaces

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

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

variable (hK : 5 ≤ K) (edge : EdgeCutExitWithCharts (S.stagesAtZ B hT hεr A))
  (final : CircleCutExitWithCharts (S.stagesAtZ B hT hεr A))

def faces3 (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) :
    JunctionFaceExitWithCharts (S.stagesAtZ B hT hεr A)
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr) (S.slimExitAt3 B hT hεr A hK))
      edge final :=
  ⟨S.junctionFaceFacts_ofPrimitives B hT hεr A (S.zeroDomainExit hεr) Htail hNb hcw
    (S.rows3 B hT hεr A hK edge final)
    (fun e => Classical.choose (S.edge_disk_subset_residual_face B hT hεr A hK edge final Htail hNb hcw e))
    (fun e => Classical.choose_spec (S.edge_disk_subset_residual_face B hT hεr A hK edge final Htail hNb hcw e))
    (fun Fl => CutRows.edge_inter_residualSet (S.rows3 B hT hεr A hK edge final) _
      (fun e => Classical.choose_spec (S.edge_disk_subset_residual_face B hT hεr A hK edge final Htail hNb hcw e))
      (S.frontier_M₂ B hT hεr A hK)
      (fun x hx => by
        obtain ⟨e, he⟩ := mem_iUnion.1 (S.edgeSet_frontier_subset_disks B hT hεr A
          (S.zeroDomainExit hεr) Htail (S.rows3 B hT hεr A hK edge final).edgeFacts hNb
          hcw hx)
        exact ⟨e, he⟩)
      (fun hne => residualSet_disjoint (S.rows3 B hT hεr A hK edge final)
        (S.zero_piece_boundary_slim_relInt B hT hεr A (S.zeroDomainExit hεr))
        (S.slimEnd_subset_M₂ B hT hεr A hK) hne) Fl)
    (S.frontier_M₂ B hT hεr A hK) (S.slim_M₂ B hT hεr A hK)
    (S.sharedFace_endSet_subset_relInt B hT hεr A (S.zeroDomainExit hεr)
      (S.rows3 B hT hεr A hK edge final))⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
