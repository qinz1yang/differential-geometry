module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate ContDiff

namespace Complex

def poincareDisk (z : ℂ) : ℂ := z / ((1 + Real.sqrt (1 + normSq z) : ℝ) : ℂ)

def poincareDiskInv (w : ℂ) : ℂ := 2 * w / ((1 - normSq w : ℝ) : ℂ)

theorem one_add_sqrt_normSq_pos (p : ℂ) : 0 < 1 + Real.sqrt (1 + normSq p) := by positivity

theorem poincareDisk_eq_smul (p : ℂ) :
    poincareDisk p = (1 + Real.sqrt (1 + normSq p))⁻¹ • p := by
  rw [poincareDisk, Complex.real_smul, div_eq_inv_mul, ofReal_inv]

theorem norm_poincareDisk_lt_one (p : ℂ) : ‖poincareDisk p‖ < 1 := by
  have hs : ‖p‖ < Real.sqrt (1 + normSq p) := by
    rw [normSq_eq_norm_sq]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  rw [poincareDisk, norm_div, norm_real, Real.norm_of_nonneg (one_add_sqrt_normSq_pos p).le,
    div_lt_one (one_add_sqrt_normSq_pos p)]
  linarith

theorem poincareDisk_conj (p : ℂ) : poincareDisk (conj p) = conj (poincareDisk p) := by
  rw [poincareDisk, poincareDisk, map_div₀, conj_ofReal, normSq_conj]

theorem poincareDisk_mul_circle (θ : ℝ) (p : ℂ) :
    poincareDisk ((Circle.exp θ : ℂ) * p) = (Circle.exp θ : ℂ) * poincareDisk p := by
  unfold poincareDisk
  rw [normSq_mul, Complex.normSq_eq_norm_sq (Circle.exp θ : ℂ), Circle.norm_coe]
  rw [one_pow, one_mul, mul_div_assoc]

theorem normSq_poincareDisk (p : ℂ) :
    normSq (poincareDisk p) = normSq p / (1 + Real.sqrt (1 + normSq p)) ^ 2 := by
  rw [poincareDisk, normSq_div, normSq_ofReal, sq]

theorem poincareDiskInv_eq_smul (w : ℂ) :
    poincareDiskInv w = (2 / (1 - normSq w)) • w := by
  rw [poincareDiskInv, Complex.real_smul]
  push_cast
  ring

theorem contDiff_normSq : ContDiff ℝ ∞ (fun u : ℂ => normSq u) := by
  have : (fun u : ℂ => normSq u) = fun u => u.re * u.re + u.im * u.im := by
    funext u
    rw [normSq_apply]
  rw [this]
  exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

theorem contDiff_poincareDisk : ContDiff ℝ ∞ poincareDisk := by
  have hf : ContDiff ℝ ∞ (fun p : ℂ => (1 + Real.sqrt (1 + normSq p))⁻¹) := by
    refine ContDiff.inv (contDiff_const.add (ContDiff.sqrt (contDiff_const.add contDiff_normSq)
      fun p => ?_)) fun p => (one_add_sqrt_normSq_pos p).ne'
    have := normSq_nonneg p
    positivity
  have : poincareDisk = fun p => (1 + Real.sqrt (1 + normSq p))⁻¹ • p :=
    funext poincareDisk_eq_smul
  rw [this]
  exact hf.smul contDiff_id

theorem contDiffAt_poincareDiskInv {w : ℂ} (hw : normSq w ≠ 1) :
    ContDiffAt ℝ ∞ poincareDiskInv w := by
  have : poincareDiskInv = fun w => (2 / (1 - normSq w)) • w := funext poincareDiskInv_eq_smul
  rw [this]
  exact (contDiffAt_const.div (contDiffAt_const.sub contDiff_normSq.contDiffAt)
    (sub_ne_zero.mpr (Ne.symm hw))).smul contDiffAt_id

theorem normSq_poincareDisk_lt_one (p : ℂ) : normSq (poincareDisk p) < 1 := by
  rw [normSq_eq_norm_sq]
  have := norm_poincareDisk_lt_one p
  nlinarith [norm_nonneg (poincareDisk p)]

theorem poincareDisk_poincareDiskInv {w : ℂ} (hw : ‖w‖ < 1) :
    poincareDisk (poincareDiskInv w) = w := by
  have hn : normSq w < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have h1 : 0 < 1 - normSq w := by linarith
  have h0 := normSq_nonneg w
  have hs : Real.sqrt (1 + normSq (poincareDiskInv w)) = (1 + normSq w) / (1 - normSq w) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by linarith [normSq_nonneg (poincareDiskInv w)])
      (div_nonneg (by linarith) h1.le)]
    unfold poincareDiskInv
    rw [normSq_div, normSq_mul, normSq_ofReal]
    have : normSq (2 : ℂ) = 4 := by norm_num [normSq_apply]
    rw [this]
    field_simp
    ring
  have e : (1 + (1 + normSq w) / (1 - normSq w) : ℝ) = 2 / (1 - normSq w) := by
    field_simp
    ring
  unfold poincareDisk
  rw [hs, e]
  unfold poincareDiskInv
  have hne : (1 : ℂ) - (normSq w : ℂ) ≠ 0 := by
    have : ((1 - normSq w : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1.ne'
    simpa using this
  push_cast
  field_simp

theorem poincareDiskInv_poincareDisk (p : ℂ) : poincareDiskInv (poincareDisk p) = p := by
  have hd := one_add_sqrt_normSq_pos p
  have hn := normSq_nonneg p
  have hs := Real.sq_sqrt (show 0 ≤ 1 + normSq p by linarith)
  have e : 1 - normSq (poincareDisk p) = 2 / (1 + Real.sqrt (1 + normSq p)) := by
    rw [normSq_poincareDisk]
    field_simp
    nlinarith [hs]
  unfold poincareDiskInv
  rw [e, poincareDisk]
  have hd' : ((1 + Real.sqrt (1 + normSq p) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  push_cast
  push_cast at hd'
  field_simp

theorem fderiv_poincareDisk_injective (p : ℂ) :
    Function.Injective (fderiv ℝ poincareDisk p) := by
  have h1 : HasFDerivAt poincareDisk (fderiv ℝ poincareDisk p) p :=
    (contDiff_poincareDisk.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt poincareDiskInv (fderiv ℝ poincareDiskInv (poincareDisk p))
      (poincareDisk p) :=
    ((contDiffAt_poincareDiskInv (normSq_poincareDisk_lt_one p).ne).differentiableAt
      (by simp)).hasFDerivAt
  have hc := h2.comp p h1
  have hid : (poincareDiskInv ∘ poincareDisk) = id := funext poincareDiskInv_poincareDisk
  rw [hid] at hc
  have heq := hc.unique (hasFDerivAt_id p)
  intro u v huv
  have := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) heq
  have h' := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h'
  rw [← this, ← h', huv]

theorem det_fderiv_poincareDisk_ne_zero (p : ℂ) : (fderiv ℝ poincareDisk p).det ≠ 0 := by
  have hk : LinearMap.ker (fderiv ℝ poincareDisk p : ℂ →ₗ[ℝ] ℂ) = ⊥ :=
    LinearMap.ker_eq_bot.2 (fderiv_poincareDisk_injective p)
  have hu := (LinearMap.isUnit_iff_ker_eq_bot _).2 hk
  exact ((LinearMap.isUnit_iff_isUnit_det _).1 hu).ne_zero

end Complex

end
