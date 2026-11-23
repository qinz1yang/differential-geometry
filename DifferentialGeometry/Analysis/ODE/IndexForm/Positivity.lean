module

public import DifferentialGeometry.Analysis.ODE.IndexForm.Basic
public import DifferentialGeometry.Analysis.ODE.IndexForm.SmoothNegativeDirection
public import DifferentialGeometry.Analysis.Sobolev.Interval.Poincare

@[expose] public section

open Set intervalIntegral MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem IsJacobiFieldOn.inner_velocity_position_at_right_pos
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F} {a b κ : ℝ}
    (hsol : IsJacobiFieldOn R a b y v)
    (hab : a ≤ b) (hya : y a = 0)
    (hy_ne : ¬ EqOn y (fun _ => 0) (Icc a b))
    (hκ : κ * (b - a) ^ 2 < (Real.pi / 2) ^ 2)
    (hupper : ∀ t ∈ Ioo a b, ⟪R t (y t), y t⟫ ≤ κ * ‖y t‖ ^ 2) :
    0 < ⟪v b, y b⟫ := by
  have hablt : a < b := by
    rcases hab.lt_or_eq with hab | rfl
    · exact hab
    · exact False.elim (hy_ne fun t ht => by
        simpa only [le_antisymm ht.2 ht.1] using hya)
  have hyint : IntervalIntegrable (fun t => (⟪y t, y t⟫ : ℝ)) volume a b :=
    (hsol.contOn_fst.inner hsol.contOn_fst).intervalIntegrable_of_Icc hab
  have hvint : IntervalIntegrable (fun t => (⟪v t, v t⟫ : ℝ)) volume a b :=
    (hsol.contOn_snd.inner hsol.contOn_snd).intervalIntegrable_of_Icc hab
  have hlower : ContinuousOn (fun t => (⟪v t, v t⟫ : ℝ) - κ * ⟪y t, y t⟫)
      (Icc a b) :=
    (hsol.contOn_snd.inner hsol.contOn_snd).sub
      ((hsol.contOn_fst.inner hsol.contOn_fst).const_mul κ)
  have hmono : (∫ t in a..b, (⟪v t, v t⟫ : ℝ) - κ * ⟪y t, y t⟫) ≤
      ⟪v b, y b⟫ - ⟪v a, y a⟫ := by
    apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
      (hsol.contOn_snd.inner hsol.contOn_fst)
      (fun t ht => (hsol.hasDerivAt_inner hsol.deriv_fst ht).hasDerivWithinAt)
      hlower.integrableOn_Icc
    intro t ht
    unfold indexIntegrand
    simp only [real_inner_self_eq_norm_sq]
    exact sub_le_sub_left (hupper t ht) _
  rw [hya, inner_zero_right, sub_zero,
    intervalIntegral.integral_sub hvint (hyint.const_mul κ),
    intervalIntegral.integral_const_mul] at hmono
  have hp := DifferentialGeometry.Analysis.poincare_interval_lt_of_eq_zero_left hablt hsol.deriv_fst
    hsol.contOn_snd hya hy_ne hκ
  linarith

end DifferentialGeometry.Analysis.ODE
end

section

open Set intervalIntegral MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem IsJacobiFieldOn.eq_zero_of_endpoints_eq_zero
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F} {a b κ : ℝ}
    (hsol : IsJacobiFieldOn R a b y v)
    (hab : a ≤ b) (hya : y a = 0) (hyb : y b = 0)
    (hκ : κ * (b - a) ^ 2 < (Real.pi / 2) ^ 2)
    (hupper : ∀ t ∈ Ioo a b, ⟪R t (y t), y t⟫ ≤ κ * ‖y t‖ ^ 2) :
    EqOn y (fun _ => 0) (Icc a b) := by
  by_contra hne
  have hp := IsJacobiFieldOn.inner_velocity_position_at_right_pos
    hsol hab hya hne hκ hupper
  simp only [hyb, inner_zero_right, lt_self_iff_false] at hp


theorem IsJacobiFieldOn.eq_zero_of_endpoints_eq_zero_of_index_nonneg
    {R : ℝ → F →L[ℝ] F} {a b c r : ℝ} {J V : ℝ → F}
    (hsol : IsJacobiFieldOn R a b J V) (hc : c ∈ Ioo a b) (hr : 0 < r)
    (hR : ContinuousOn R (Icc a b))
    (hSym : ∀ t ∈ Icc a b, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hJs : ContDiffOn ℝ ∞ J (Ioo (a - r) (b + r)))
    (hJ0 : J a = 0) (hJc : J c = 0)
    (hnn : ∀ (X W : ℝ → F), (∀ t ∈ Icc a b, HasDerivWithinAt X (W t) (Icc a b) t) →
      X a = 0 → X b = 0 → 0 ≤ indexForm R a b X W X W) :
    EqOn J (fun _ => 0) (Icc a c) := by
  by_contra h
  rw [EqOn] at h
  push Not at h
  obtain ⟨t, ht, hJt⟩ := h
  have hne : ∃ t ∈ Icc a b, J t ≠ 0 :=
    ⟨t, ⟨ht.1, ht.2.trans hc.2.le⟩, hJt⟩
  have hsub : Icc a b ⊆ Ioo (a - r) (b + r) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨W, hW, hWa, hWb, hWneg⟩ :=
    hsol.exists_contDiff_indexForm_neg hc hR hSym hJs isOpen_Ioo hsub hJ0 hJc hne
  have hWd : ∀ t ∈ Icc a b, HasDerivWithinAt W (deriv W t) (Icc a b) t := fun t _ =>
    ((hW.differentiable (by simp)).differentiableAt.hasDerivAt).hasDerivWithinAt
  have hnonneg := hnn W (deriv W) hWd hWa hWb
  linarith

end DifferentialGeometry.Analysis.ODE

end

end
