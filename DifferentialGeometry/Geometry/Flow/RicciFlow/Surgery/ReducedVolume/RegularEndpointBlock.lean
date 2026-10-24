import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.LocalUpperBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.Monotonicity
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.ReducedVolume.EndpointBlock

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_test_volume_lower_of_regular_endpoint_block
    (κ₀ C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (H : RetainedCoreHistory.{u}) (Bf : ℝ),
        (∀ (j : Fin (H.eventCount + 1)), ∀ s ∈ H.toHistory.stageDomain j,
          ∀ y : (H.stage j).Carrier,
            -Bf ≤ metricScalarAt (H.toHistory.stageMetric j s) y) →
      ∀ (t : Icc (0 : ℝ) H.toHistory.horizon)
        (x : (H.toHistory.stageAt t).Carrier) (ρ v : ℝ),
        0 < v → v ^ 2 ≤ (t : ℝ) → ρ ≤ 2 * v →
        H.toHistory.isParabolicallyRmControlledBall t x ρ →
      let a := projIcc 0 H.horizon H.horizon_nonneg ((t : ℝ) - v ^ 2)
      let first := H.toHistory.activeStage a
      let last := H.toHistory.activeStage t
      ∀ (hle : first ≤ last) (U : Set (H.stage first).Carrier),
        IsOpen U →
        ENNReal.ofReal (κ₀ * v ^ 3) ≤
          riemannianVolumeMeasure ThreeModel (H.stage first).Carrier
            (H.toHistory.stageMetric first ((t : ℝ) - v ^ 2)) U →
        (∀ q ∈ U,
          q ∈ H.toHistory.regularMinimizerEndpoints first last hle t Bf v x ∧
          H.toHistory.regularizedCost first last hle t Bf 0 v x q ≤
            ((2 * C * v : ℝ) : WithTop ℝ)) →
        ENNReal.ofReal (κ * ρ ^ 3) ≤
          riemannianVolumeMeasure ThreeModel (H.toHistory.stageAt t).Carrier
            (H.toHistory.stageMetric last t)
            (riemannianBallOf (H.toHistory.stageMetric last t) x ρ) :=
  DifferentialGeometry.PDE.RicciFlow.Perelman.ReducedVolume.exists_ball_volume_lower_of_regular_endpoint_block κ₀ C hκ₀

end DifferentialGeometry.RicciFlow.Surgery.Topology
