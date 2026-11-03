module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem eq_smul_of_transport_relation {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u u' : E} {v v' : F} {κ : ℝ} (hu : u ≠ 0)
    (hprod : ∀ (φ : E →L[ℝ] ℝ) (ψ : F →L[ℝ] ℝ),
      φ u' * ψ v + φ u * ψ v' = -κ * φ u * ψ v)
    (hlev : inner ℝ v v' = inner ℝ u u')
    (hv0 : v = 0 → u' = 0 ∧ v' = 0) :
    u' = (-κ * (‖v‖ ^ 2 / (‖u‖ ^ 2 + ‖v‖ ^ 2))) • u ∧
      v' = (-κ * (‖u‖ ^ 2 / (‖u‖ ^ 2 + ‖v‖ ^ 2))) • v := by
  by_cases hv : v = 0
  · obtain ⟨hu', hv'⟩ := hv0 hv
    subst v
    rw [hu', hv']
    simp
  · have hvp : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
    have hup : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) 2
    set α : ℝ := -κ - inner ℝ v v' / ‖v‖ ^ 2 with hα
    set β : ℝ := -κ - inner ℝ u u' / ‖u‖ ^ 2 with hβ
    have hu' : u' = α • u := by
      refine ext_inner_left ℝ fun x => ?_
      have h := hprod (innerSL ℝ x) (innerSL ℝ v)
      simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h
      rw [hα, real_inner_smul_right]
      field_simp [hvp.ne']
      nlinarith
    have hv' : v' = β • v := by
      refine ext_inner_left ℝ fun y => ?_
      have h := hprod (innerSL ℝ u) (innerSL ℝ y)
      simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h
      rw [hβ, real_inner_smul_right]
      field_simp [hup.ne']
      nlinarith
    have hsum : α + β = -κ := by
      have h := hprod (innerSL ℝ u) (innerSL ℝ v)
      simp only [innerSL_apply_apply] at h
      rw [hu', hv', real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
      have hfac : (α + β + κ) * (‖u‖ ^ 2 * ‖v‖ ^ 2) = 0 := by
        nlinarith
      have hne : ‖u‖ ^ 2 * ‖v‖ ^ 2 ≠ 0 := mul_ne_zero hup.ne' hvp.ne'
      have hzero : α + β + κ = 0 := (mul_eq_zero.mp hfac).resolve_right hne
      linarith
    have hlev' : β * ‖v‖ ^ 2 = α * ‖u‖ ^ 2 := by
      rw [hu', hv'] at hlev
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at hlev
      exact hlev
    have hden : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 := by linarith
    have hαv : α = -κ * (‖v‖ ^ 2 / (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
      field_simp [hden.ne']
      nlinarith
    have hβv : β = -κ * (‖u‖ ^ 2 / (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
      field_simp [hden.ne']
      nlinarith
    exact ⟨by rw [hu', hαv], by rw [hv', hβv]⟩

end DifferentialGeometry.Analysis.InnerProductSpace
