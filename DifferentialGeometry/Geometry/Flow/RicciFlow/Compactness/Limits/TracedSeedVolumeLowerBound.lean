import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.SeedVolumeScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Compactness.Limits.TracedRegionSeedVolumeLowerBound
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Topology.Homotopy.LoopModel
import DifferentialGeometry.Topology.Manifold.Background

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff ENNReal

namespace FILL910

universe u

open DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology

theorem hvol_of_traced_seed_unscaled (H : ℕ → ObservedHistory.{u})
    (t : ∀ n, Icc (0 : ℝ) (H n).horizon) (y : ∀ n, ((H n).stageAt (t n)).Carrier) (τ K : ℕ → ℝ)
    (htraced : ∀ k : ℕ, ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) ((k + 3 : ℕ) : ℝ) (τ k) (K k))
    {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
      ENNReal.ofReal (w * r₀ ^ 3) ≤
        Integral.Measure.riemannianVolumeMeasure ThreeModel ((H n).stageAt (t n)).Carrier
          ((H n).stageMetric ((H n).activeStage (t n)) (t n))
          (riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) r₀)) :
    ∀ r R : ℝ, 0 < r → r < R → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf
          ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ ThreeSpace) ≤
          Integral.Measure.riemannianVolumeMeasure ThreeModel ((H n).stageAt (t n)).Carrier
            ((H n).stageMetric ((H n).activeStage (t n)) (t n))
            (riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) x a) := by
  have hone : ∀ n, scaleMetric 1 one_pos ((H n).stageMetric ((H n).activeStage (t n)) (t n)) =
      (H n).stageMetric ((H n).activeStage (t n)) (t n) := fun n =>
    SmoothRiemannianMetric.ext_inner fun x v w => by rw [scaleMetric_one]
  have h := hvol_of_traced_seed H t y (fun _ => 1) (fun _ => one_pos) τ K
    (fun k => by simpa only [Real.sqrt_one, div_one, mul_one] using htraced k) hr₀ hw
    (by simpa only [Real.sqrt_one, div_one] using hseed)
  simpa only [hone] using h

end FILL910
