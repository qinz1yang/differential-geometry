module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem contMDiff_and_injective_mfderiv_of_eq_comp
    {E F G H H' H'' X Y Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
    [TopologicalSpace Z] [ChartedSpace H'' Z]
    (f : X → Z) (e : Y → Z) (beta : X → Y) (he : IsLocalDiffeomorph J K ∞ e)
    (hbeta : ContMDiff I J ∞ beta) (hinj : ∀ x, Function.Injective (mfderiv I J beta x))
    (hf : f = e ∘ beta) : ContMDiff I K ∞ f ∧ ∀ x, Function.Injective (mfderiv I K f x) := by
  subst f
  refine ⟨he.contMDiff.comp hbeta, ?_⟩
  intro x
  rw [mfderiv_comp x (he.contMDiff.mdifferentiableAt (by simp)) (hbeta.mdifferentiableAt (by simp))]
  have hei : Function.Injective (mfderiv J K e (beta x)) := by
    rw [← he.mfderivToContinuousLinearEquiv_coe (by simp : (∞ : ℕ∞ω) ≠ 0)]
    exact (he.mfderivToContinuousLinearEquiv (by simp : (∞ : ℕ∞ω) ≠ 0) (beta x)).injective
  exact hei.comp (hinj x)

end DifferentialGeometry.Topology.Manifold
