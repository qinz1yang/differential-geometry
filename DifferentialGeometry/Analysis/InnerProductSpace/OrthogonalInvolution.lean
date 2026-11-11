module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

@[expose] public section

noncomputable section

namespace LinearIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem eq_neg_of_involutive_of_forall_unit_ne (A : E ≃ₗᵢ[ℝ] E)
    (hinv : ∀ x : E, ‖x‖ = 1 → A (A x) = x)
    (hfree : ∀ x : E, ‖x‖ = 1 → A x ≠ x) :
    A = LinearIsometryEquiv.neg ℝ := by
  ext x
  change A x = -x
  by_cases hx : x = 0
  · rw [hx, map_zero, neg_zero]
  · have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let u : E := (‖x‖⁻¹ : ℝ) • x
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
    have hux : (‖x‖ : ℝ) • u = x := by
      change (‖x‖ : ℝ) • ((‖x‖⁻¹ : ℝ) • x) = x
      rw [smul_smul, mul_inv_cancel₀ hxnorm, one_smul]
    have hAu : A u = -u := by
      by_contra hne
      have hne' : u + A u ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_right h)
      have hfix : A (u + A u) = u + A u := by
        rw [map_add, hinv u hu, add_comm]
      have hn : ‖(‖u + A u‖⁻¹ : ℝ) • (u + A u)‖ = 1 := norm_smul_inv_norm hne'
      apply hfree _ hn
      rw [map_smul, hfix]
    calc
      A x = A ((‖x‖ : ℝ) • u) := congrArg A hux.symm
      _ = (‖x‖ : ℝ) • A u := by rw [map_smul]
      _ = (‖x‖ : ℝ) • (-u) := by rw [hAu]
      _ = -((‖x‖ : ℝ) • u) := smul_neg _ _
      _ = -x := congrArg Neg.neg hux

end LinearIsometryEquiv

end
