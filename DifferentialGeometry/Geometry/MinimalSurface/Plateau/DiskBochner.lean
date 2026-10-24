import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.GreenIdentity
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskCovariantCommutation
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskCovariantCoordinates
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricDerivative
import DifferentialGeometry.Geometry.Operator.Bochner

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem second_fderiv_diskMapConformalCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {z : ℂ} (hz : z ∈ s) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ (diskMapConformalCoefficient g U)) z v w =
      2 * g.inner (U z) (diskMapCovariantThirdPartial g U z v w 1) (diskMapPartial U z 1) +
      2 * g.inner (U z) (diskMapCovariantPartial g U z w 1)
        (diskMapCovariantPartial g U z v 1) := by
  exact diskMapConformalCoefficient_second_fderiv g hs hU hz v w

theorem diskMapCovariantThirdPartial_harmonic_trace [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hharm : ∀ q ∈ s, diskMapTension g U q = 0)
    {z : ℂ} (hz : z ∈ s) :
    diskMapCovariantThirdPartial g U z 1 1 1 +
      diskMapCovariantThirdPartial g U z Complex.I Complex.I 1 =
      -riemannOp (LeviCivita g) (U z) (diskMapPartial U z 1)
        (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I) := by
  exact diskMapCovariantThirdPartial_eq_neg_riemann_of_harmonic g hs hU hharm hz

theorem laplacian_diskMapConformalCoefficient_of_harmonic [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hharm : ∀ q ∈ s, diskMapTension g U q = 0)
    {z : ℂ} (hz : z ∈ s) :
    Laplacian.laplacian (diskMapConformalCoefficient g U) z =
      2 * (g.inner (U z) (diskMapCovariantPartial g U z 1 1) (diskMapCovariantPartial g U z 1 1) +
        g.inner (U z) (diskMapCovariantPartial g U z Complex.I 1)
          (diskMapCovariantPartial g U z Complex.I 1) -
        g.inner (U z) (riemannOp (LeviCivita g) (U z) (diskMapPartial U z 1)
          (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)) (diskMapPartial U z 1)) := by
  exact DifferentialGeometry.laplacian_conformalCoefficient_of_harmonic g hs hU hharm hz

end DifferentialGeometry.Geometry
