module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

noncomputable section

open Function Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry

theorem mfderiv_comp_symm_ne_zero {E H E' H' F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N]
    (e : M ≃ₘ⟮I, J⟯ N) {f : M → F} {y : N}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f (e.symm y))
    (hy : mfderiv I 𝓘(ℝ, F) f (e.symm y) ≠ 0) :
    mfderiv J 𝓘(ℝ, F) (f ∘ e.symm) y ≠ 0 := by
  have hbij : Bijective (mfderiv J I e.symm y) := by
    have h := (e.symm.mfderivToContinuousLinearEquiv (by simp) y).bijective
    rwa [← ContinuousLinearEquiv.coe_coe,
      Diffeomorph.mfderivToContinuousLinearEquiv_coe] at h
  have he : MDifferentiableAt J I e.symm y := e.symm.mdifferentiable (by simp) _
  rw [mfderiv_comp y hf he]
  intro h0
  apply hy
  ext v
  obtain ⟨u, rfl⟩ := hbij.2 v
  exact congrArg (fun L => L u) h0

end DifferentialGeometry
