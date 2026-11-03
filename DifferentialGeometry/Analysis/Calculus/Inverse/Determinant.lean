module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem det_fderiv_ne_zero_of_eventually_leftInverse {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f g : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ≠ 0 := by
  have h1 : fderiv ℝ (g ∘ f) x = ContinuousLinearMap.id ℝ E := by
    change fderiv ℝ (fun y => g (f y)) x = ContinuousLinearMap.id ℝ E
    have hev : (fun y => g (f y)) =ᶠ[𝓝 x] id := h
    rw [hev.fderiv_eq, fderiv_id]
  rw [fderiv_comp x hg hf] at h1
  have hd : LinearMap.det (((fderiv ℝ g (f x)).comp (fderiv ℝ f x) : E →L[ℝ] E) :
      E →ₗ[ℝ] E) = 1 := by
    rw [h1, ContinuousLinearMap.coe_id, LinearMap.det_id]
  change LinearMap.det ((fderiv ℝ g (f x) : E →ₗ[ℝ] E).comp
    (fderiv ℝ f x : E →ₗ[ℝ] E)) = 1 at hd
  rw [LinearMap.det_comp] at hd
  intro h0
  rw [h0, mul_zero] at hd
  exact zero_ne_one hd

end DifferentialGeometry.Analysis
