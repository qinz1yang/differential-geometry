module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Calculus.Inverse.Derivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem norm_second_fderiv_inverse_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph E F) {y : F} (hy : y ∈ e.target)
    (he2 : ContDiffAt ℝ 2 (e : E → F) (e.symm y))
    (hi2 : ContDiffAt ℝ 2 (e.symm : F → E) y) :
    ‖fderiv ℝ (fderiv ℝ (e.symm : F → E)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ (e : E → F)) (e.symm y)‖ *
        ‖fderiv ℝ (e.symm : F → E) y‖ ^ 3 := by
  have hed : DifferentiableAt ℝ (e : E → F) (e.symm y) :=
    he2.differentiableAt two_ne_zero
  have hid : DifferentiableAt ℝ (e.symm : F → E) y :=
    hi2.differentiableAt two_ne_zero
  have hDe := ((he2.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt).comp
    y hid.hasFDerivAt
  have hDi := (hi2.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hprod := hDe.clm_comp hDi
  have heq : (fun q : F => (fderiv ℝ (e : E → F) (e.symm q)).comp
      (fderiv ℝ (e.symm : F → E) q)) =ᶠ[𝓝 y]
        fun _ => ContinuousLinearMap.id ℝ F := by
    have hnear_e : ∀ᶠ q in 𝓝 y, ContDiffAt ℝ 2 (e : E → F) (e.symm q) :=
      hi2.continuousAt.tendsto.eventually (he2.eventually (by norm_num))
    have hnear_i : ∀ᶠ q in 𝓝 y, ContDiffAt ℝ 2 (e.symm : F → E) q :=
      hi2.eventually (by norm_num)
    filter_upwards [e.open_target.mem_nhds hy, hnear_e, hnear_i] with q hq heq2 hiq2
    exact e.fderiv_comp_symm_eq_id hq (heq2.differentiableAt two_ne_zero)
      (hiq2.differentiableAt two_ne_zero)
  have hzero := (hprod.congr_of_eventuallyEq heq.symm).unique
    (hasFDerivAt_const (ContinuousLinearMap.id ℝ F) y)
  have hleft : (fderiv ℝ (e.symm : F → E) y).comp
      (fderiv ℝ (e : E → F) (e.symm y)) = ContinuousLinearMap.id ℝ E := by
    have hh := e.symm.fderiv_comp_symm_eq_id (e.map_target hy)
      (show DifferentiableAt ℝ (e.symm : F → E) (e (e.symm y)) by
        rw [e.right_inv hy]
        exact hid) hed
    simpa only [e.symm_symm, e.right_inv hy] using hh
  have hcancel (v w : F) :
      fderiv ℝ (fderiv ℝ (e.symm : F → E)) y v w =
        -(fderiv ℝ (e.symm : F → E) y)
          (fderiv ℝ (fderiv ℝ (e : E → F)) (e.symm y)
            (fderiv ℝ (e.symm : F → E) y v)
            (fderiv ℝ (e.symm : F → E) y w)) := by
    have hsum := congrArg (fun L : F →L[ℝ] F →L[ℝ] F => L v w) hzero
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, add_apply, zero_apply] at hsum
    have hh := congrArg (fderiv ℝ (e.symm : F → E) y) hsum
    have hleft_apply (z : E) :
        fderiv ℝ (e.symm : F → E) y
          (fderiv ℝ (e : E → F) (e.symm y) z) = z :=
      congrArg (fun L : E →L[ℝ] E => L z) hleft
    simp only [Function.comp_apply, map_add, map_zero, hleft_apply] at hh
    exact eq_neg_of_add_eq_zero_left hh
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [hcancel, norm_neg]
  let D := fderiv ℝ (e.symm : F → E) y
  let B := fderiv ℝ (fderiv ℝ (e : E → F)) (e.symm y)
  change ‖D (B (D v) (D w))‖ ≤ (‖B‖ * ‖D‖ ^ 3 * ‖v‖) * ‖w‖
  calc
    _ ≤ ‖D‖ * ‖B (D v) (D w)‖ := D.le_opNorm _
    _ ≤ ‖D‖ * (‖B‖ * ‖D v‖ * ‖D w‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm₂ _ _) (norm_nonneg _)
    _ ≤ ‖D‖ * (‖B‖ * (‖D‖ * ‖v‖) * (‖D‖ * ‖w‖)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg _))
        (D.le_opNorm w) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end DifferentialGeometry.Analysis
