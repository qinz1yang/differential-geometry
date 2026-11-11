module

public import DifferentialGeometry.Geometry.Metric.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open DifferentialGeometry
open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem inner_trans_of_inner {F G K₁ K₂ N P : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace K₁] [TopologicalSpace K₂] {J : ModelWithCorners ℝ F K₁}
    {L : ModelWithCorners ℝ G K₂} [TopologicalSpace N] [ChartedSpace K₁ N]
    [TopologicalSpace P] [ChartedSpace K₂ P] (g : SmoothRiemannianMetric I M)
    (e : PartialDiffeomorph J I N M ∞) (Θ : PartialDiffeomorph L J P N ∞)
    (q : N → F → F → ℝ) (r : P → G → G → ℝ)
    (he : ∀ y ∈ e.source, ∀ v w : TangentSpace J y,
      g.inner (e y) (mfderiv J I e y v) (mfderiv J I e y w) = q y v w)
    (hΘ : ∀ y ∈ Θ.source, ∀ v w : TangentSpace L y,
      q (Θ y) (mfderiv L J Θ y v) (mfderiv L J Θ y w) = r y v w)
    (y : P) (hy : y ∈ (Θ.trans e).source) (v w : TangentSpace L y) :
    g.inner ((Θ.trans e) y) (mfderiv L I (Θ.trans e) y v) (mfderiv L I (Θ.trans e) y w) =
      r y v w := by
  have hyΘ : y ∈ Θ.source := hy.1
  have hye : Θ y ∈ e.source := hy.2
  have hΘd : MDifferentiableAt L J Θ y := Θ.mdifferentiableAt (by decide) hyΘ
  have hed : MDifferentiableAt J I e (Θ y) := e.mdifferentiableAt (by decide) hye
  have hcomp (u : TangentSpace L y) :
      mfderiv L I (Θ.trans e) y u = mfderiv J I e (Θ y) (mfderiv L J Θ y u) :=
    mfderiv_comp_apply y hed hΘd u
  rw [hcomp, hcomp]
  exact (he (Θ y) hye _ _).trans (hΘ y hyΘ v w)

end DifferentialGeometry.Geometry
