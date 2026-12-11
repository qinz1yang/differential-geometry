module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.ComplexDeterminant

public section

set_option autoImplicit false

noncomputable section

open Filter Complex
open scoped Topology ComplexConjugate ContDiff

namespace DifferentialGeometry.Analysis

theorem det_fderiv_comp {f g : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℝ f (g x))
    (hg : DifferentiableAt ℝ g x) :
    (fderiv ℝ (f ∘ g) x).det = (fderiv ℝ f (g x)).det * (fderiv ℝ g x).det := by
  rw [fderiv_comp x hf hg]
  change LinearMap.det ((fderiv ℝ f (g x) : ℂ →ₗ[ℝ] ℂ) ∘ₗ (fderiv ℝ g x : ℂ →ₗ[ℝ] ℂ)) = _
  rw [LinearMap.det_comp]

theorem det_fderiv_ne_zero_of_eventually_leftInverse {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → E} {x : E}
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

theorem det_fderiv_neg_conj {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    (fderiv ℝ (fun w => -conj (g w)) z).det = -(fderiv ℝ g z).det := by
  have h : HasFDerivAt (fun w => -conj (g w))
      ((-(conjCLE : ℂ →L[ℝ] ℂ)).comp (fderiv ℝ g z)) z :=
    (-(conjCLE : ℂ →L[ℝ] ℂ)).hasFDerivAt.comp z hg.hasFDerivAt
  rw [h.fderiv]
  change LinearMap.det (((-(conjCLE : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
    (fderiv ℝ g z : ℂ →ₗ[ℝ] ℂ)) = -LinearMap.det (fderiv ℝ g z : ℂ →ₗ[ℝ] ℂ)
  rw [LinearMap.det_comp]
  have hneg : LinearMap.det ((-(conjCLE : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 :=
    Analysis.LinearAlgebra.det_neg_conj_clm
  rw [hneg]
  ring

theorem contDiffAt_neg_conj_comp {F : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (fun w => -conj (F w)) z :=
  (-(conjCLE : ℂ →L[ℝ] ℂ)).contDiff.contDiffAt.comp z h

theorem eventually_det_fderiv_ne_zero {g : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hg : ContDiffOn ℝ ∞ g D) {z : ℂ} (hz : z ∈ D) (hdet : (fderiv ℝ g z).det ≠ 0) :
    ∀ᶠ w in 𝓝 z, (fderiv ℝ g w).det ≠ 0 := by
  have hc : ContinuousOn (fun w => (fderiv ℝ g w).det) D :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hD (by simp))
  exact (hc.continuousAt (hD.mem_nhds hz)).eventually_ne hdet

theorem image_mem_nhds_of_det_fderiv_ne_zero {F : ℂ → ℂ} {z : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 z)
    (hF : ContDiffAt ℝ ∞ F z) (hdet : (fderiv ℝ F z).det ≠ 0) : F '' s ∈ 𝓝 (F z) := by
  have hstrict := hF.hasStrictFDerivAt_fderiv (by decide)
  have hrange : LinearMap.range (fderiv ℝ F z : ℂ →ₗ[ℝ] ℂ) = ⊤ := by
    have hu : IsUnit ((fderiv ℝ F z) : ℂ →ₗ[ℝ] ℂ) :=
      (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    exact (LinearMap.isUnit_iff_range_eq_top _).1 hu
  rw [← hstrict.map_nhds_eq_of_surj hrange]
  exact Filter.image_mem_map hs

end DifferentialGeometry.Analysis
