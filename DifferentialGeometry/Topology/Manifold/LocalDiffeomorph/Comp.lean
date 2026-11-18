module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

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

theorem isLocalDiffeomorph_one_of_top {E F H G M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace G] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f) : IsLocalDiffeomorph I J 1 f := by
  intro x
  obtain ⟨Φ, hx, hΦ⟩ := hf x
  exact ⟨{ Φ with
    contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by norm_num)
    contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by norm_num) }, hx, hΦ⟩

end DifferentialGeometry.Topology.Manifold
