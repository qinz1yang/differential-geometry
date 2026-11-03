module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

noncomputable section

open Filter
open scoped Topology Manifold

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem tangentSpaceCast_self {x : M} (v : TangentSpace I x) :
    tangentSpaceCast I x x v = v := rfl

private theorem mvfderiv_clm_comp {f : M → F} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (A : F →L[ℝ] F) (v : TangentSpace I x) :
    mvfderiv I (fun y => A (f y)) x v = A (mvfderiv I f x v) := by
  change mvfderiv I (⇑A ∘ f) x v = A (mvfderiv I f x v)
  rw [mvfderiv_comp_apply x A.mdifferentiableAt hf v, mvfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

theorem clm_mvfderiv_eq_of_eventually_eq (A : F →L[ℝ] F) {f : M → F} {x : M}
    (h : (fun y => A (f y)) =ᶠ[𝓝 x] f) (v : TangentSpace I x) :
    A (mvfderiv I f x v) = mvfderiv I f x v := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ, F) f x
  · have hchain : mvfderiv I (fun y => A (f y)) x v = A (mvfderiv I f x v) :=
      mvfderiv_clm_comp hf A v
    rw [← hchain]
    simp only [mvfderiv, Filter.EventuallyEq.mfderiv_eq h, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [h.eq_of_nhds, tangentSpaceCast_self]
    rfl
  · simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf]

end DifferentialGeometry.Analysis
