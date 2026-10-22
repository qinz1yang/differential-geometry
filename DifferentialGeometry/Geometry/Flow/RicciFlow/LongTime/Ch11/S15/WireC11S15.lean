import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.S15.ScalarToCanonicalC11S15
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.S15.SliceBridgeC11S15
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedSuppliesFromAstraC11P2

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Collapse Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem s15_of_s8_C11S15 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ ρ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {ε C1 C2 : ℝ}
    (hacc : LargerBallAccuracySupply_C11S δ α)
    (hS8 : LargerBallScalarLargeSupply_C11S F δ α)
    (hcanon : HistoryCanonicalSupply_C11S F ρ ε C1 C2)
    (hband : ∀ A : ℝ, 1 < A → ∀ rbar : ℝ, 0 < rbar → ∃ K₁ T : ℝ, 0 < K₁ ∧ 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → rbar * Real.sqrt t < r → 2 * r ^ 2 < (t : ℝ) →
          hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
          ∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
            K₁ * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) y →
            metricScalarAt (H.stageMetric (H.activeStage t) t) y ≤ (ρ t ^ 2)⁻¹ →
            ∃ W : SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t) ε C1 C2 y,
              W.capTubeHasNeckChart ε) :
    LargerBallCanonicalLateSupply_C11E F ε C1 C2 := by
  refine largerBallCanonicalLateSupply_of_history_C11S15 (largerBallCanonicalLate_of_large_P6A ?_)
  intro A hA
  obtain ⟨rbar, hrbar, himp⟩ :=
    largerBallCanonicalLate_of_scalarLarge_C11S15 hacc (zero_lt_one.trans hA) (hS8 A hA) hcanon
  exact himp (hband A hA rbar hrbar)

end DifferentialGeometry.RicciFlow.LongTime
