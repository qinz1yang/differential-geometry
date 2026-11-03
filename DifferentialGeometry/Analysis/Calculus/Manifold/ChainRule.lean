module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_comp_ne_zero_of_deriv_ne_zero {f : M → ℝ} {φ : ℝ → ℝ} {p : M} {c : ℝ}
    (hφ : HasDerivAt φ c (f p)) (hc : c ≠ 0)
    (hf : mfderiv I 𝓘(ℝ, ℝ) f p ≠ 0) :
    mfderiv I 𝓘(ℝ, ℝ) (φ ∘ f) p ≠ 0 := by
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f p := by
    by_contra h
    exact hf (mfderiv_zero_of_not_mdifferentiableAt h)
  let L : TangentSpace I p →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f p
  have hL : HasMFDerivAt I 𝓘(ℝ, ℝ) f p L := hfd.hasMFDerivAt
  have hφL : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (f p)
      (ContinuousLinearMap.toSpanSingleton ℝ c) := hφ.hasFDerivAt.hasMFDerivAt
  have hcomp := hφL.comp p hL
  intro hzero
  rw [hcomp.mfderiv] at hzero
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace I p, mfderiv I 𝓘(ℝ, ℝ) f p v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (ContinuousLinearMap.ext h)
  have hvL : L v ≠ 0 := by
    change mfderiv I 𝓘(ℝ, ℝ) f p v ≠ 0
    exact hv
  have happ : ((ContinuousLinearMap.toSpanSingleton ℝ c).comp L) v = 0 :=
    congrArg (fun M : TangentSpace I p →L[ℝ] ℝ => M v) hzero
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] at happ
  exact (smul_ne_zero hvL hc) happ

end DifferentialGeometry
