module

public import DifferentialGeometry.Geometry.Curvature.SectionalBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sectionalBoundedBelow_zero_of_metricRm04StandardAt_eq_mul_gram
    (g : SmoothRiemannianMetric I M) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (x : M) (X Y : TangentSpace I x), metricRm04StandardAt g x X Y Y X =
      κ * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y)) :
    SectionalBoundedBelow g 0 := by
  simpa only [min_eq_right hκ] using
    sectionalBoundedBelow_of_metricRm04StandardAt_eq_mul_gram (g := g) (κ := κ) h

end DifferentialGeometry.Geometry.Riemannian
