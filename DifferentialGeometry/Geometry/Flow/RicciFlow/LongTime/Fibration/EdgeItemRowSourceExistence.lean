import DifferentialGeometry.Geometry.Fibration.StageChainEdgeBaseExactApplications
import DifferentialGeometry.Geometry.Fibration.StageChainEdgeInteriorInhabitant
import DifferentialGeometry.Geometry.Fibration.EdgeHeightProperties
import DifferentialGeometry.Geometry.Fibration.DihedralTinyEdgeGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedChainRowsSourceRealization

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem eventually_item_b_row_at_closed_rows_source (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ᶠ m in atTop,
        ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            type_of% (S.chain.toStageChainWithPlanes.itemB_row R.two_le_Δ) := by
  have key := exists_closedFamily_with_oriented_chain K hK A hA Wseq gseq hf hg
  obtain ⟨T, hTU, hv, h1, h2, hR⟩ := key
  refine ⟨T, hTU, hv, fun R => ?_⟩
  exact (hR R).imp fun εr h => h.imp fun δ h => h.imp fun Λz ht =>
    eventually_atTop.mpr ⟨R.later.tail, fun m hm => (ht m hm).imp fun M hM =>
      ⟨hM.1, fun x₀ => (hM.2 x₀).imp fun S hS =>
        ⟨hS, by exact S.chain.toStageChainWithPlanes.itemB_row R.two_le_Δ⟩⟩⟩

section Dihedral

attribute [local instance] dihedralTinyMetricSpace

end Dihedral

section DihedralWhole

attribute [local instance] dihedralTinyMetricSpace

variable {β₂ γc Lmax σs ζ : ℝ}
  (PZ : LocalChartFamilyWithZeroSublevelTypes dihedralZeroSource dihedralTinyMetric dihedralTiny_hmetric
    dihedralTinyRho dihedralTinyRho_pos 0 (dihedralTinyRowBeta β₂) 1200 σs 0 0 0 0 0 0 0
    0 γc 0 Lmax 0 0 (1 / 2) 0 (1 / 1000) (1600 * (1000000 * 1200)) (1600 * (1000000 * 1200)) 0 ζ 0
    dihedralTinyOrientation)

end DihedralWhole

end DifferentialGeometry.Geometry.Collapse
