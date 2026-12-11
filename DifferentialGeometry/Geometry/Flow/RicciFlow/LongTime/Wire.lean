module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarToCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceTransport

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem s15_of_s8 {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ ρ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {ε C1 C2 : ℝ}
    (hacc : LargerBallAccuracySupply δ α)
    (hS8 : LargerBallScalarLargeSupply F δ α)
    (hcanon : HistoryCanonicalSupply F ρ ε C1 C2)
    (hband : ∀ A : ℝ, 1 < A → ∀ rbar : ℝ, 0 < rbar → ∃ K₁ T : ℝ, 0 < K₁ ∧ 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → rbar * Real.sqrt t < r → 2 * r ^ 2 < (t : ℝ) →
          hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
          ∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
            K₁ * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) y →
            metricScalarAt (H.stageMetric (H.activeStage t) t) y ≤ (ρ t ^ 2)⁻¹ →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t) ε C1 C2 y,
              W.capTubeHasNeckChart ε) :
    LargerBallCanonicalLateSupply F ε C1 C2 := by
  refine largerBallCanonicalLateSupply_of_history (largerBallCanonicalLate_of_large ?_)
  intro A hA
  obtain ⟨rbar, hrbar, himp⟩ :=
    largerBallCanonicalLate_of_scalarLarge hacc (zero_lt_one.trans hA) (hS8 A hA) hcanon
  exact himp (hband A hA rbar hrbar)

end DifferentialGeometry.RicciFlow.LongTime
