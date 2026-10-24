import Mathlib.MeasureTheory.Integral.CircleIntegral
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConformalConnection
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskCovariantChain
import DifferentialGeometry.Geometry.Operator.ConformalDiskBoundary

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry InnerProductSpace
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem diskMapBoundaryAcceleration_inner_radial
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q) (θ : ℝ) :
    let c := circleMap 0 1
    g.inner (U (c θ))
      (covDerivAlong g (U ∘ c) (fun r => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ c) r (1 : ℝ)) θ)
      (diskMapPartial U (c θ) (c θ)) =
        -diskMapConformalCoefficient g U (c θ) -
          fderiv ℝ (diskMapConformalCoefficient g U) (c θ) (c θ) / 2 := by
  dsimp only
  exact inner_covariantDeriv_boundary_eq g hs hU hDs hconf θ

end DifferentialGeometry.Geometry
