import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalPropagation
import DifferentialGeometry.Geometry.Comparison.BallGradientBound

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T2Space M] {D : RealTimeInterval}

theorem scalar_le_four_mul_max_of_ball_gradient (S : SolutionOn (I := I) (M := M) D)
    {Cgrad : ℝ≥0} {qcan t r : ℝ} {x y : M}
    (hgrad : ∀ w ∈ riemannianBallOf (S.base.metric t) x (2 * r),
      qcan < S.scalar t w → ∀ v : TangentSpace I w,
      |scalarDifferential (I := I) S t w v| ≤
        Cgrad * S.scalar t w * Real.sqrt (S.scalar t w) *
          Real.sqrt ((S.base.metric t).inner w v v))
    (hrpos : 0 < r) (hmax : 0 < max (S.scalar t x) qcan)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (S.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := I) (S.base.metric t) x r) :
    S.scalar t y ≤ 4 * max (S.scalar t x) qcan := by
  refine DifferentialGeometry.Geometry.Comparison.le_four_mul_max_of_gradient_bound_on_ball
    (I := I) (M := M) (g := S.base.metric t) (f := S.scalar t)
    ((scalarSmoothOfSolution (I := I) S t).of_le (by simp)) ?_ hrpos hmax hr hy
  intro w hw hqw v
  have hcast : (NormedSpace.fromTangentSpace (S.scalar t w)
      (mfderiv I 𝓘(ℝ, ℝ) (fun y => S.scalar t y) w v) : ℝ) =
      scalarDifferential (I := I) S t w v := rfl
  rw [hcast]
  exact hgrad w hw hqw v

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
