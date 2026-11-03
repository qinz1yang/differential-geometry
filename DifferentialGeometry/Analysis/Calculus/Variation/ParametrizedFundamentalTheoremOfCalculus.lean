module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem sub_eq_integral_fderiv_snd
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : Set (X × Y)} (hD : IsOpen D) {R : X × Y → ℝ}
    (hR : ContDiffOn ℝ ∞ R D) {y : X} {q₁ q₂ : Y}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (y, (1 - t) • q₂ + t • q₁) ∈ D) :
    R (y, q₁) - R (y, q₂) =
      ∫ t in (0 : ℝ)..1,
        (fderiv ℝ R (y, (1 - t) • q₂ + t • q₁)) (0, q₁ - q₂) := by
  let J : ℝ → Y := fun t => (1 - t) • q₂ + t • q₁
  have hJ (t : ℝ) : HasDerivAt J (q₁ - q₂) t := by
    have hd : HasDerivAt (fun x : ℝ => (1 - x) • q₂ + x • q₁)
        ((0 - 1 : ℝ) • q₂ + (1 : ℝ) • q₁) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const q₂).add
        ((hasDerivAt_id t).smul_const q₁)
    exact hd.congr_deriv
      (by rw [zero_sub, neg_one_smul, one_smul, sub_eq_add_neg, add_comm])
  have hDR : ContinuousOn (fun t =>
      (fderiv ℝ R (y, J t)) (0, q₁ - q₂)) (Icc (0 : ℝ) 1) :=
    (((hR.fderiv_of_isOpen (m := ∞) hD (by simp)).continuousOn.comp
      (continuousOn_const.prodMk (by fun_prop))
      (fun t ht => hseg t ht)).clm_apply continuousOn_const)
  have hderiv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => R (y, J t))
        ((fderiv ℝ R (y, J t)) (0, q₁ - q₂)) t := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using ht
    have hd := ((hR.contDiffAt (hD.mem_nhds (hseg t ht'))).differentiableAt
      (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hJ t))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by simpa using hDR : ContinuousOn (fun t =>
      (fderiv ℝ R (y, J t)) (0, q₁ - q₂)) (uIcc (0 : ℝ) 1)).intervalIntegrable)
  simpa only [J, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero]
    using hFTC.symm

end DifferentialGeometry.Analysis
