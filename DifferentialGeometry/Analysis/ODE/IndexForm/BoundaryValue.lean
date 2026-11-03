module

public import DifferentialGeometry.Analysis.ODE.IndexForm.Positivity
public import DifferentialGeometry.Analysis.ODE.IndexForm.SmoothNegativeDirection

@[expose] public section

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
