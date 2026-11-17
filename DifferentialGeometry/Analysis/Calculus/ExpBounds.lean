module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Calculus

private theorem hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -a * s) (-a) t := by
    simpa using (hasDerivAt_id t).const_mul (-a)
  have h2 := (Real.hasDerivAt_exp (-a * t)).comp t h1
  rw [mul_comm] at h2
  exact h2

theorem abs_mul_exp_neg_mul_le {a τ s : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hs : τ ≤ s) : |a * Real.exp (-a * s)| ≤ 1 / (Real.exp 1 * τ) := by
  have hs_pos : 0 < s := lt_of_lt_of_le hτ hs
  have hbound : Real.exp 1 * (a * s) ≤ Real.exp (a * s) := Real.exp_one_mul_le_exp
  have hexp_pos : (0 : ℝ) < Real.exp (a * s) := Real.exp_pos _
  have het_pos : (0 : ℝ) < Real.exp 1 * s := mul_pos (Real.exp_pos 1) hs_pos
  have hmain : a * Real.exp (-a * s) ≤ 1 / (Real.exp 1 * s) := by
    rw [le_div_iff₀ het_pos]
    have hexp_neg : Real.exp (-a * s) = (Real.exp (a * s))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    rw [hexp_neg]
    rw [mul_comm (Real.exp 1) s]
    have hkey : a * (Real.exp (a * s))⁻¹ * (s * Real.exp 1) =
        (Real.exp 1 * (a * s)) * (Real.exp (a * s))⁻¹ := by ring
    rw [hkey]
    rw [mul_inv_le_iff₀ hexp_pos, one_mul]
    exact hbound
  have hnn : 0 ≤ a * Real.exp (-a * s) := mul_nonneg ha (Real.exp_pos _).le
  rw [abs_of_nonneg hnn]
  exact hmain.trans (one_div_le_one_div_of_le (mul_pos (Real.exp_pos 1) hτ)
    (mul_le_mul_of_nonneg_left hs (Real.exp_pos 1).le))

theorem abs_exp_neg_mul_le_and_lipschitzOn {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) :
    (∀ s, τ ≤ s → |a * Real.exp (-a * s)| ≤ 1 / (Real.exp 1 * τ)) ∧
      (∀ u w, τ ≤ u → τ ≤ w → |Real.exp (-a * w) - Real.exp (-a * u)| ≤
        (1 / (Real.exp 1 * τ)) * |w - u|) := by
  refine ⟨fun s hs => abs_mul_exp_neg_mul_le ha hτ hs, ?_⟩
  intro u w hu hw
  have hconv : Convex ℝ (Ici τ) := convex_Ici τ
  have hdiff : ∀ x ∈ Ici τ,
      DifferentiableAt ℝ (fun s : ℝ => Real.exp (-a * s)) x :=
    fun x _ => (hasDerivAt_exp_neg_mul a x).differentiableAt
  have hbound : ∀ x ∈ Ici τ,
      ‖deriv (fun s : ℝ => Real.exp (-a * s)) x‖ ≤ 1 / (Real.exp 1 * τ) := by
    intro x hx
    rw [(hasDerivAt_exp_neg_mul a x).deriv]
    rw [Real.norm_eq_abs]
    rw [show (-a * Real.exp (-a * x)) = -(a * Real.exp (-a * x)) by ring, abs_neg]
    exact abs_mul_exp_neg_mul_le ha hτ hx
  have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hbound
    (mem_Ici.mpr hu) (mem_Ici.mpr hw)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt

theorem le_zero_of_forall_exp_mul_le {u c B : ℝ} (hc : 0 < c)
    (h : ∀ a : ℝ, a < 0 → u ≤ Real.exp (c * a) * B) : u ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hBε : B ≤ ε
  · have h1 := h (-1) (by norm_num)
    have hexp : Real.exp (c * (-1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have h2 : Real.exp (c * (-1)) * B ≤ ε := by
      by_cases hB0 : B ≤ 0
      · have h : Real.exp (c * (-1)) * B ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (c * (-1))).le hB0
        linarith
      · have hB0' : 0 < B := lt_of_not_ge hB0
        have h : Real.exp (c * (-1)) * B ≤ B :=
          mul_le_of_le_one_left hB0'.le hexp
        linarith
    linarith
  · have hεB : ε < B := lt_of_not_ge hBε
    have hBpos : 0 < B := lt_trans hε hεB
    have hratio : 0 < ε / B := div_pos hε hBpos
    have hratio1 : ε / B < 1 := (div_lt_one hBpos).mpr hεB
    have hlog : Real.log (ε / B) < 0 := Real.log_neg hratio hratio1
    have haneq : Real.log (ε / B) / c - 1 < 0 := by
      have hquot : Real.log (ε / B) / c < 0 := div_neg_of_neg_of_pos hlog hc
      linarith
    have hbound := h (Real.log (ε / B) / c - 1) haneq
    have hval : Real.exp (c * (Real.log (ε / B) / c - 1)) * B = ε * Real.exp (-c) := by
      have harg : c * (Real.log (ε / B) / c - 1) = Real.log (ε / B) - c := by
        rw [mul_sub, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hc)]
      rw [harg, Real.exp_sub, Real.exp_log hratio, Real.exp_neg]
      field_simp
    rw [hval] at hbound
    have hlt : ε * Real.exp (-c) < ε := by
      have hone : Real.exp (-c) < 1 := by
        rw [Real.exp_lt_one_iff]
        linarith
      nlinarith
    linarith

theorem ennreal_ofReal_exp_neg_ne_two_mul_exp_neg :
    ENNReal.ofReal (Real.exp (-1)) ≠ ENNReal.ofReal (2 * Real.exp (-1)) := by
  intro h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (Real.exp_pos (-1)).le,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-1))] at hreal
  have hpos : (0 : ℝ) < Real.exp (-1) := Real.exp_pos _
  linarith

theorem exp_neg_div_two_mul_le_exp_of_lower_bound
    {A v C : ℝ} (hv : 0 < v)
    (hA : -(2 * C / 3) * v ^ 3 ≤ A) :
    ENNReal.ofReal (Real.exp (-A / (2 * v) - (3 / 2 : ℝ) * Real.log (v ^ 2) -
        (3 / 2 : ℝ) * Real.log (4 * Real.pi))) ≤
      ENNReal.ofReal (Real.exp (C * v ^ 2 / 3 - (3 / 2 : ℝ) * Real.log (v ^ 2) -
        (3 / 2 : ℝ) * Real.log (4 * Real.pi))) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hdiv : -A / (2 * v) ≤ C * v ^ 2 / 3 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * v)]
    nlinarith
  linarith

end DifferentialGeometry.Analysis.Calculus
