module

public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sectionalBoundedBelow_of_metricRm04StandardAt_eq_mul_gram
    {g : SmoothRiemannianMetric I M} {κ : ℝ}
    (h : ∀ (x : M) (X Y : TangentSpace I x),
      metricRm04StandardAt g x X Y Y X =
        κ * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y)) :
    SectionalBoundedBelow g (min κ 0) := by
  intro x v w
  rw [h x v w, pow_two]
  exact mul_le_mul_of_nonneg_right (min_le_left κ 0)
    (by simpa only [Riemannian.sectionalCurvatureDenominator_def, pow_two] using
      Riemannian.sectionalCurvatureDenominator_nonneg g x v w)

theorem sectionalBoundedBelow_of_hasConstantSectionalCurvature
    [I.Boundaryless] [T2Space M]
    {g : SmoothRiemannianMetric I M} {κ : ℝ}
    (hg : HasConstantSectionalCurvature g κ) :
    SectionalBoundedBelow g (min κ 0) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact sectionalBoundedBelow_of_metricRm04StandardAt_eq_mul_gram
    ((hasConstantSectionalCurvature_iff g κ).mp hg)

end DifferentialGeometry.Geometry.Curvature
