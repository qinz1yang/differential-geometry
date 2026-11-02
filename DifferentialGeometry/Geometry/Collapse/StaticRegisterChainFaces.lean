import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFacesLabel
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFaceBoundary
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSharedRemoved
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageFaceDisjoint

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
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem edgeSet_frontier_subset_disks (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) :
    (S.closedStagesAt B hT hεr A zero).cut.edgeSet ∩
        frontier (S.closedStagesAt B hT hεr A zero).cut.M₂ ⊆
      (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).horizontalDisks := by
  rw [S.horizontal_disks_eq_image B hT hεr A zero Htail F hNb hcw]
  rintro x ⟨hxE, hxM⟩
  rw [S.cut_edgeSet_eq_image B hT hεr A zero (S.goodCut_edgeSet_eq B hT hεr hNb hcw)] at hxE
  rw [S.cut_M₂_eq_image B hT hεr A zero, ← image_frontier M.ψ] at hxM
  obtain ⟨y, hyE, rfl⟩ := hxE
  obtain ⟨y', hy'M, hyy'⟩ := hxM
  have hy : y' = y := M.ψ.injective hyy'
  subst hy
  obtain ⟨hyT, hysrc⟩ := S.chain.cutEdgeSet_height_le R.two_le_Δ
    (S.goodCut B hT hεr).K₃ hyE
  exact ⟨y', ⟨hy'M, ⟨y', hysrc⟩, hyT, rfl⟩, rfl⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
