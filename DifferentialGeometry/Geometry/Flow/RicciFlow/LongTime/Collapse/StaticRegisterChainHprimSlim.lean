import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFacesLabel
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainHprimCore
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainHprimSlim
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.SlimEndFacePointCriterion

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

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz)

variable (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (hK : 5 ≤ K)
  (edge : EdgeCutExitWithCharts (S.stagesAtZ B hT hεr A))
  (final : CircleCutExitWithCharts (S.stagesAtZ B hT hεr A))

theorem slim_label_data
    (en : (S.slimPieces3 B hT hεr A hK).NewEnd)
    (e : (S.rows3 B hT hεr A hK edge final).edge.EdgeEnd)
    (hdisk : (S.rows3 B hT hεr A hK edge final).edge.disk e.1 ⊆
      (S.slimPieces3 B hT hεr A hK).endSet en.1) :
    ∃ (Ne : Set S.blockSpace) (ee : S.blockSpace → ℝ)
      (z : (S.rows3 B hT hεr A hK edge final).edge.source),
      (S.rows3 B hT hεr A hK edge final).edge.proj z = e.1 ∧
      IsOpen Ne ∧ ContDiffOn ℝ ∞ ee Ne ∧
      S.chain.slimMap (M.ψ.symm z.1) ∈ Ne ∧
      (∀ y ∈ ((S.slimPieces3 B hT hεr A hK).endNear en : Set W.Carrier),
        S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
      ∀ y ∈ ((S.slimPieces3 B hT hεr A hK).endNear en : Set W.Carrier),
        (S.slimPieces3 B hT hεr A hK).endFn en y =
          ee (S.chain.slimMap (M.ψ.symm y)) := by
  obtain ⟨Ne, ee, hNo, hee, hmem, heq⟩ := S.slimEnd3_coord B hT hεr A hK en
  obtain ⟨x₀, hx₀⟩ := (S.rows3 B hT hεr A hK edge final).disk_nonempty e.1
  have hn : x₀ ∈ ((S.slimPieces3 B hT hεr A hK).endNear en : Set W.Carrier) :=
    (S.slimPieces3 B hT hεr A hK).residualSet_subset_residualNear (Sum.inr en)
      (hdisk hx₀)
  obtain ⟨z, ⟨hzc, -⟩, rfl⟩ := hx₀
  exact ⟨Ne, ee, z, hzc, hNo, hee, hmem _ hn, hmem, heq⟩

variable (zero : ZeroDomainExit S)

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
