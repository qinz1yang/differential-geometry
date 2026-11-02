import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalNbhdLarge
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MacroWholeBallFromBufferedTrace
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AlmostEuclideanScalarBound
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Comparison.AlmostEuclideanRegularity

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem slice_top_scalar_le_of_almost_euclidean {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation,
      ∀ (x0 : (s.history.stageAt (sliceTop s)).Carrier) {r0 : ℝ}, 0 < r0 →
        r0 ≤ Hp.parameters.neckRadius s.time → ∀ {ε : ℝ}, ε ≤ 3 / 4 →
        (∀ z ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          ∀ b : ℝ, 0 < b → b ≤ r0 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3) ≤
              ballVolume (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
                z b) →
        ∀ y ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0
            (3 * r0 / 4),
          metricScalarAt (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
            y ≤ A / r0 ^ 2 := by
  obtain ⟨L, hL, hdef⟩ := canonical_volume_deficit.{u} Hp.C1 Hp.C2
  refine ⟨256 * L ^ 2 + 1, by nlinarith, fun s => ?_⟩
  have gen : ∀ j : Fin (s.history.eventCount + 1), s.history.activeStage (sliceTop s) = j →
      ∀ (x0 : (s.history.stage j).Carrier) {r0 : ℝ}, 0 < r0 →
        r0 ≤ Hp.parameters.neckRadius s.time → ∀ {ε : ℝ}, ε ≤ 3 / 4 →
        (∀ z ∈ riemannianBallOf (s.history.stageMetric j s.time) x0 r0, ∀ b : ℝ, 0 < b → b ≤ r0 →
          ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3) ≤
            ballVolume (s.history.stageMetric j s.time) z b) →
        ∀ y ∈ riemannianBallOf (s.history.stageMetric j s.time) x0 (3 * r0 / 4),
          metricScalarAt (s.history.stageMetric j s.time) y ≤ (256 * L ^ 2 + 1) / r0 ^ 2 := by
    intro j hj
    have hj' : Fin.last s.history.eventCount = j := s.history.activeStage_at_horizon.symm.trans hj
    subst hj'
    intro x0 r0 hr0 hrad ε hε hEuc y hy
    have hg : RiemannianMetricComplete (I := ThreeSpaceModel) s.metric := RiemannianMetricComplete.of_compact _
    have h := DifferentialGeometry.Geometry.metricScalarAt_le_of_almost_euclidean_balls
      (I := ThreeSpaceModel) (by simp [ThreeSpace]) L hL
      s.metric hg ((Hp.parameters.neckRadius s.time ^ 2)⁻¹)
      (fun z hz => by
        obtain ⟨W, hW⟩ := slice_canonical_above_neck Hp s z hz
        exact hdef s.metric hg Hp.epsilon_small W hW)
      hε (x0 := x0) (r0 := r0) hr0 hEuc y hy
    refine h.trans (max_le ?_ le_rfl)
    have hsq : r0 ^ 2 ≤ Hp.parameters.neckRadius s.time ^ 2 := pow_le_pow_left₀ hr0.le hrad 2
    calc (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ (r0 ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      _ = 1 / r0 ^ 2 := by rw [one_div]
      _ ≤ (256 * L ^ 2 + 1) / r0 ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  exact gen _ rfl

end DifferentialGeometry.RicciFlow.LongTime
