module

public import DifferentialGeometry.Geometry.Comparison.Volume.DyadicBall

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace DifferentialGeometry.Geometry

theorem exists_dyadic_subball_volume_drop
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (mu : Measure X) (p : X) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (n : ℕ)
    (hV0 : mu (Metric.eball p (ENNReal.ofReal r)) ≠ ⊤)
    (hlower : ∀ᶠ j : ℕ in atTop,
      ε * (r / (2 : ℝ) ^ j) ^ n ≤
        (mu (Metric.eball p (ENNReal.ofReal (r / (2 : ℝ) ^ j)))).toReal) :
    ∃ j : ℕ,
      (mu (Metric.eball p (ENNReal.ofReal (r / (2 : ℝ) ^ j)))).toReal /
          (r / (2 : ℝ) ^ j) ^ n ≤
        (mu (Metric.eball p (ENNReal.ofReal r))).toReal / r ^ n ∧
      (mu (Metric.eball p (ENNReal.ofReal (r / (2 : ℝ) ^ j)))).toReal <
        (2 : ℝ) ^ (n + 1) *
          (mu (Metric.eball p (ENNReal.ofReal ((r / (2 : ℝ) ^ j) / 2)))).toReal := by
  obtain ⟨j, hbase, hdrop⟩ :=
    DifferentialGeometry.Geometry.Riemannian.VolumeComparison.exists_dyadic_ball_volume_drop
      mu p hr n hV0 ⟨ε, hε, hlower⟩
  refine ⟨j, hbase, ?_⟩
  simpa only [pow_succ, div_div] using hdrop

end DifferentialGeometry.Geometry
