module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

private theorem zero_jets_left {f : ℝ → ℝ} {x : ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : EqOn f (fun _ => 0) (Iio x)) (m : ℕ) : iteratedDeriv m f x = 0 := by
  have heq : EqOn (iteratedDeriv m f) (fun _ => 0) (Iio x) := by
    intro y hy
    simpa only [iteratedDeriv_fun_const_zero] using (hz.iteratedDeriv_of_isOpen isOpen_Iio m) hy
  exact heq.closure (ContDiff.continuous_iteratedDeriv' m (contDiff_infty.mp hf m)) continuous_const
    (by simp only [closure_Iio, mem_Iic, le_refl])

private theorem zero_jets_right {f : ℝ → ℝ} {x : ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : EqOn f (fun _ => 0) (Ioi x)) (m : ℕ) : iteratedDeriv m f x = 0 := by
  have heq : EqOn (iteratedDeriv m f) (fun _ => 0) (Ioi x) := by
    intro y hy
    simpa only [iteratedDeriv_fun_const_zero] using (hz.iteratedDeriv_of_isOpen isOpen_Ioi m) hy
  exact heq.closure (ContDiff.continuous_iteratedDeriv' m (contDiff_infty.mp hf m)) continuous_const
    (by simp only [closure_Ioi, mem_Ici, le_refl])

theorem exists_smoothFlatteningProfile :
    ∃ psi : ℝ → ℝ, ContDiff ℝ ∞ psi ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ psi x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < psi x) ∧
      (∫ x in (0 : ℝ)..1, psi x) = 1 ∧
      (∀ m : ℕ, iteratedDeriv m psi 0 = 0 ∧ iteratedDeriv m psi 1 = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, psi (1 - x) = psi x) ∧
      MonotoneOn psi (Icc (0 : ℝ) (1 / 2)) := by
  let raw : ℝ → ℝ := fun x => expNegInvGlue (x * (1 - x))
  have hraw : ContDiff ℝ ∞ raw :=
    expNegInvGlue.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))
  have hrawpos (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < raw x :=
    expNegInvGlue.pos_of_pos (mul_pos hx.1 (sub_pos.mpr hx.2))
  let Z : ℝ := ∫ x in (0 : ℝ)..1, raw x
  have hZ : 0 < Z := intervalIntegral.integral_pos (by norm_num)
    hraw.continuous.continuousOn (fun x _ => expNegInvGlue.nonneg _)
    ⟨1 / 2, by norm_num, hrawpos _ (by norm_num)⟩
  let psi : ℝ → ℝ := fun x => raw x / Z
  have hpsi : ContDiff ℝ ∞ psi := hraw.div_const Z
  refine ⟨psi, hpsi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _hx
    exact div_nonneg (expNegInvGlue.nonneg _) hZ.le
  · intro x hx
    exact div_pos (hrawpos x hx) hZ
  · change (∫ x in (0 : ℝ)..1, raw x / Z) = 1
    rw [intervalIntegral.integral_div]
    exact div_self hZ.ne'
  · intro m
    constructor
    · apply zero_jets_left hpsi ?_ m
      intro x hx
      change x < 0 at hx
      have hz : raw x = 0 := expNegInvGlue.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (show x ≤ 0 from le_of_lt hx) (by linarith))
      simp only [psi, hz, zero_div]
    · apply zero_jets_right hpsi ?_ m
      intro x hx
      change 1 < x at hx
      have hz : raw x = 0 := expNegInvGlue.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by linarith [hx]) (by linarith [hx]))
      simp only [psi, hz, zero_div]
  · intro x _hx
    change expNegInvGlue ((1 - x) * (1 - (1 - x))) / Z =
      expNegInvGlue (x * (1 - x)) / Z
    congr 2
    ring
  · intro x hx y hy hxy
    apply div_le_div_of_nonneg_right _ hZ.le
    apply expNegInvGlue.monotone
    have hx' : x ≤ 1 / 2 := hx.2
    have hy' : y ≤ 1 / 2 := hy.2
    nlinarith


theorem exists_smoothTransition_eq {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, Real.smoothTransition t = τ := by
  have h := intermediate_value_Icc (zero_le_one' ℝ) Real.smoothTransition.continuous.continuousOn
  rw [Real.smoothTransition.zero, Real.smoothTransition.one] at h
  exact h hτ

end DifferentialGeometry.Analysis
