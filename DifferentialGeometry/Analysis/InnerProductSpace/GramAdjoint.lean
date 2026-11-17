module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace V] [CompleteSpace F] in
theorem gram_upper_scale (A : V →L[ℝ] F) {γ : ℝ}
    (hup : ∀ w : V, ‖w‖ = 1 → ‖A w‖ ≤ 1 + γ) (w : V) : ‖A w‖ ≤ (1 + γ) * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
  have h := hup _ hu
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn] at h
  rwa [inv_mul_le_iff₀ hn, mul_comm] at h

theorem gram_adjoint_upper (A : V →L[ℝ] F) {γ : ℝ} (hγ : 0 ≤ γ)
    (hup : ∀ w : V, ‖w‖ = 1 → ‖A w‖ ≤ 1 + γ) (ξ : F) :
    ‖ContinuousLinearMap.adjoint A ξ‖ ≤ (1 + γ) * ‖ξ‖ := by
  set y := ContinuousLinearMap.adjoint A ξ with hy
  have h1 : ‖y‖ ^ 2 = inner ℝ (A y) ξ := by
    rw [← real_inner_self_eq_norm_sq, hy, ContinuousLinearMap.adjoint_inner_right]
  have h2 : inner ℝ (A y) ξ ≤ ‖A y‖ * ‖ξ‖ := real_inner_le_norm _ _
  have h3 := gram_upper_scale A hup y
  rcases eq_or_ne ‖y‖ 0 with h0 | h0
  · rw [h0]; positivity
  have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have h4 : ‖y‖ ^ 2 ≤ (1 + γ) * ‖y‖ * ‖ξ‖ :=
    h1 ▸ h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  have h5 : ‖y‖ * ‖y‖ ≤ ‖y‖ * ((1 + γ) * ‖ξ‖) := by nlinarith
  exact le_of_mul_le_mul_left h5 hpos

theorem gram_adjoint_lower (A : V →L[ℝ] F) {d : ℝ}
    (hlow : ∀ ξ : F, ‖ξ‖ = 1 → ∃ w : V, ‖w‖ = 1 ∧ 1 - d < inner ℝ (A w) ξ) (ξ : F) :
    (1 - d) * ‖ξ‖ ≤ ‖ContinuousLinearMap.adjoint A ξ‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hu : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
  obtain ⟨w, hw, hlt⟩ := hlow _ hu
  have h1 : inner ℝ (ContinuousLinearMap.adjoint A ξ) w = ‖ξ‖ * inner ℝ (A w) (‖ξ‖⁻¹ • ξ) := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, real_inner_smul_right,
      ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have h2 : inner ℝ (ContinuousLinearMap.adjoint A ξ) w ≤ ‖ContinuousLinearMap.adjoint A ξ‖ := by
    have := real_inner_le_norm (ContinuousLinearMap.adjoint A ξ) w
    rwa [hw, mul_one] at this
  have h3 : (1 - d) * ‖ξ‖ ≤ ‖ξ‖ * inner ℝ (A w) (‖ξ‖⁻¹ • ξ) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hlt.le hn.le
  linarith

theorem gram_inner_self (A : V →L[ℝ] F) (ξ : F) :
    inner ℝ ((A.comp (ContinuousLinearMap.adjoint A) - ContinuousLinearMap.id ℝ F) ξ) ξ =
      ‖ContinuousLinearMap.adjoint A ξ‖ ^ 2 - ‖ξ‖ ^ 2 := by
  rw [sub_apply, inner_sub_left, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ← ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem gram_isSymmetric (A : V →L[ℝ] F) :
    (A.comp (ContinuousLinearMap.adjoint A) - ContinuousLinearMap.id ℝ F).IsSymmetric := by
  intro x y
  change inner ℝ ((A.comp (ContinuousLinearMap.adjoint A) - ContinuousLinearMap.id ℝ F) x) y =
    inner ℝ x ((A.comp (ContinuousLinearMap.adjoint A) - ContinuousLinearMap.id ℝ F) y)
  rw [sub_apply, sub_apply, inner_sub_left,
    inner_sub_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

theorem gram_external_kernel (A : V →L[ℝ] F) {γ d : ℝ} (hγ : 0 ≤ γ) (hγd : γ ≤ d)
    (hd1 : d < 1) (hup : ∀ w : V, ‖w‖ = 1 → ‖A w‖ ≤ 1 + γ)
    (hlow : ∀ ξ : F, ‖ξ‖ = 1 → ∃ w : V, ‖w‖ = 1 ∧ 1 - d < inner ℝ (A w) ξ) :
    (∀ ξ : F, ‖ξ‖ = 1 →
      1 - d ≤ ‖ContinuousLinearMap.adjoint A ξ‖ ∧ ‖ContinuousLinearMap.adjoint A ξ‖ ≤ 1 + γ) ∧
    ‖A.comp (ContinuousLinearMap.adjoint A) - ContinuousLinearMap.id ℝ F‖ ≤ 2 * d + d ^ 2 := by
  have hup' := gram_adjoint_upper A hγ hup
  have hlow' := gram_adjoint_lower A hlow
  refine ⟨fun ξ hξ => ⟨?_, ?_⟩, ?_⟩
  · have := hlow' ξ; rwa [hξ, mul_one] at this
  · have := hup' ξ; rwa [hξ, mul_one] at this
  set T := A.comp (ContinuousLinearMap.adjoint A) - ContinuousLinearMap.id ℝ F with hT
  have hd0 : 0 ≤ d := hγ.trans hγd
  have hc0 : 0 ≤ 2 * d + d ^ 2 := by positivity
  have hbound : ∀ ξ : F, |inner ℝ (T ξ) ξ| ≤ (2 * d + d ^ 2) * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [hT, gram_inner_self]
    have hu := hup' ξ
    have hl := hlow' ξ
    have hn := norm_nonneg ξ
    have ha := norm_nonneg (ContinuousLinearMap.adjoint A ξ)
    have h1 : ((1 - d) * ‖ξ‖) ^ 2 ≤ ‖ContinuousLinearMap.adjoint A ξ‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hn) hl 2
    have h2 : ‖ContinuousLinearMap.adjoint A ξ‖ ^ 2 ≤ ((1 + γ) * ‖ξ‖) ^ 2 :=
      pow_le_pow_left₀ ha hu 2
    have h3 : ((1 + γ) * ‖ξ‖) ^ 2 ≤ ((1 + d) * ‖ξ‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hn) 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖ξ‖, sq_nonneg d]
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T (hT ▸ gram_isSymmetric A)]
  refine ciSup_le fun ξ => ?_
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    RCLike.re_to_real, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ξ‖ ^ 2)]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simpa using hc0
  have hn : 0 < ‖ξ‖ ^ 2 := by have := norm_pos_iff.mpr hξ; positivity
  rw [div_le_iff₀ hn]
  exact hbound ξ

theorem gram_external_budget {γ β γT : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hγT : γ ≤ γT / 20)
    (hβT : β ≤ γT / 20) (hT : 0 < γT) (hT1 : γT ≤ 1) :
    2 * (γ + β) + (γ + β) ^ 2 < γT / 4 := by
  have hd : γ + β ≤ γT / 10 := by linarith
  have hd0 : 0 ≤ γ + β := by linarith
  have h2 : (γ + β) ^ 2 ≤ (γT / 10) ^ 2 := pow_le_pow_left₀ hd0 hd 2
  nlinarith

end DifferentialGeometry.Analysis
