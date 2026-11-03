module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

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

end DifferentialGeometry.Analysis.Calculus
