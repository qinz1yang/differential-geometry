module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CkErrNaturalitySource
public import DifferentialGeometry.Geometry.Metric.Comparison.PullbackSpeed
public import DifferentialGeometry.Geometry.Metric.Gluing

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic Set Manifold
open TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem speed_comparison (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (gN : SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N) (B : Opens H.Carrier)
    (hfB : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f B)
    (hinj : ∀ y ∈ B, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y))
    (hck : ∀ p ∈ B, LongTime.metricPullbackError H gN 1 f 0 p < 1 / 8) :
    ∀ x ∈ B, ∀ v : TangentSpace (𝓡 3) x,
      gN.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        2 * H.metric.inner x v v ∧
      H.metric.inner x v v ≤
        2 * gN.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) := by
  have herr : ∀ p ∈ B,
      DifferentialGeometry.Geometry.Metric.pullbackError H.metric gN f p < 1 / 8 := by
    intro p hp
    have h := hck p hp
    rw [ckErr_one_eq_raw] at h
    change DifferentialGeometry.Tensor0SBundle.tensor0SFiberNorm H.metric p 2
      (Geometry.Metric.Pullback.rawPullbackError gN H.metric f p) < 1 / 8 at h
    exact h
  exact DifferentialGeometry.Geometry.Metric.metric_le_two_mul_pullback_of_pullbackError_lt
    H.metric gN f B hfB hinj herr

end DifferentialGeometry.RicciFlow.LongTime
