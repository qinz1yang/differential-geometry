module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem intervalIntegral_abs_deriv_le_sub_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) :
    (∫ x in a..b, |deriv f x|) ≤ f b - f a := by
  have hf' : MonotoneOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hcongr : (∫ x in a..b, |deriv f x|) = ∫ x in a..b, deriv f x := by
    refine intervalIntegral.integral_congr_uIoo ?_
    intro x hx
    rw [uIoo_of_le hab] at hx
    change |deriv f x| = deriv f x
    have hnonneg : 0 ≤ deriv f x := by
      rw [show deriv f x = derivWithin f (Icc a b) x from
        (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm]
      exact MonotoneOn.derivWithin_nonneg hf
    rw [abs_of_nonneg hnonneg]
  rw [hcongr]
  have hmem := hf'.intervalIntegral_deriv_mem_uIcc
  have hle : f a ≤ f b := hf (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  rw [uIcc_of_le (sub_nonneg.mpr hle), mem_Icc] at hmem
  exact hmem.2

theorem intervalIntegral_abs_deriv_le_sub_of_antitoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : AntitoneOn f (Icc a b)) :
    (∫ x in a..b, |deriv f x|) ≤ f a - f b := by
  have hmono : MonotoneOn (-f) (Icc a b) := fun x hx y hy hxy => by
    have := hf hx hy hxy
    simp only [Pi.neg_apply]
    linarith
  have h := intervalIntegral_abs_deriv_le_sub_of_monotoneOn (f := -f) hab hmono
  have hpt : (fun x : ℝ => |deriv (-f) x|) = fun x : ℝ => |deriv f x| := by
    funext x
    rw [deriv.neg, abs_neg]
  rw [hpt] at h
  have hsub : (-f) b - (-f) a = f a - f b := by
    simp only [Pi.neg_apply]
    ring
  rw [hsub] at h
  exact h

theorem intervalIntegral_abs_deriv_arctan_comp_le_pi {psi : ℝ → ℝ} {c lambda : ℝ}
    (hpsi : ContDiff ℝ 1 psi) (h0 : psi 0 = 0) (h1 : psi 1 = 0)
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, psi (1 - x) = psi x)
    (hmono : MonotoneOn psi (Icc (0 : ℝ) (1 / 2)))
    (hc : 0 ≤ c) (hlambda : 0 < lambda) :
    (∫ x in (0 : ℝ)..1, |deriv (fun x : ℝ => Real.arctan (c * psi x / lambda)) x|)
      ≤ Real.pi := by
  set g : ℝ → ℝ := fun y => Real.arctan (c * psi y / lambda) with hg
  have hcoef : 0 ≤ c / lambda := div_nonneg hc hlambda.le
  have hflat : ∀ y : ℝ, c * psi y / lambda = (c / lambda) * psi y := fun y => by ring
  have hg0 : g 0 = 0 := by
    simp only [hg]
    rw [h0, mul_zero, zero_div, Real.arctan_zero]
  have hg1 : g 1 = 0 := by
    simp only [hg]
    rw [h1, mul_zero, zero_div, Real.arctan_zero]
  have hgmono : MonotoneOn g (Icc (0 : ℝ) (1 / 2)) := by
    intro x hx y hy hxy
    simp only [hg]
    rw [hflat x, hflat y, Real.arctan_le_arctan_iff]
    exact mul_le_mul_of_nonneg_left (hmono hx hy hxy) hcoef
  have hganti : AntitoneOn g (Icc (1 / 2 : ℝ) 1) := by
    intro x hx y hy hxy
    have hx1 : (1 - x) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy1 : (1 - y) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h1' : psi x = psi (1 - x) := (hsym x ⟨by linarith [hx.1], hx.2⟩).symm
    have h2' : psi y = psi (1 - y) := (hsym y ⟨by linarith [hy.1], hy.2⟩).symm
    have h3 : psi (1 - y) ≤ psi (1 - x) := hmono hy1 hx1 (by linarith)
    simp only [hg]
    rw [hflat x, hflat y, Real.arctan_le_arctan_iff, h1', h2']
    exact mul_le_mul_of_nonneg_left h3 hcoef
  have hleq : g (1 / 2) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have hleft : (∫ x in (0 : ℝ)..(1 / 2), |deriv g x|) ≤ Real.pi / 2 := by
    have h := intervalIntegral_abs_deriv_le_sub_of_monotoneOn
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hgmono
    rw [hg0, sub_zero] at h
    exact h.trans hleq
  have hright : (∫ x in (1 / 2 : ℝ)..1, |deriv g x|) ≤ Real.pi / 2 := by
    have h := intervalIntegral_abs_deriv_le_sub_of_antitoneOn
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hganti
    rw [hg1, sub_zero] at h
    exact h.trans hleq
  have hgdiff : ContDiff ℝ 1 g := by
    rw [hg]
    exact Real.contDiff_arctan.comp ((contDiff_const.mul hpsi).div_const lambda)
  have hcont : Continuous (fun x : ℝ => |deriv g x|) := (hgdiff.continuous_deriv (by norm_num)).abs
  have hsplit : (∫ x in (0 : ℝ)..1, |deriv g x|) =
      (∫ x in (0 : ℝ)..(1 / 2), |deriv g x|) + (∫ x in (1 / 2 : ℝ)..1, |deriv g x|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  linarith

end DifferentialGeometry.Analysis
