module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.ODE

theorem scalar_temporal_scale_comparison_of_le {R R' : ℝ → ℝ} {η c t : ℝ}
    (hη : 0 < η) (hct : c ≤ t) (hRt : 0 < R t) (hlen : t - c ≤ (2 * η * R t)⁻¹)
    (hpos : ∀ s ∈ Icc c t, 0 < R s)
    (hderiv : ∀ s ∈ Icc c t, HasDerivWithinAt R (R' s) (Icc c t) s)
    (hmono : ∀ s ∈ Icc c t, 0 ≤ R' s)
    (hupper : ∀ s ∈ Icc c t, R' s ≤ η * R s ^ 2) :
    ∀ s ∈ Icc c t, 2 / 3 * R t ≤ R s ∧ R s ≤ R t := by
  have hηne : η ≠ 0 := hη.ne'
  have hRtne : R t ≠ 0 := hRt.ne'
  have hconv : Convex ℝ (Icc c t) := convex_Icc c t
  have htmem : t ∈ Icc c t := ⟨hct, le_rfl⟩
  have hcont : ContinuousOn R (Icc c t) := fun s hs => (hderiv s hs).continuousWithinAt
  have hmonoR : MonotoneOn R (Icc c t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg hconv hcont
      (fun s hs => (hderiv s (interior_subset hs)).mono interior_subset)
      (fun s hs => hmono s (interior_subset hs))
  have hwderiv : ∀ s ∈ Icc c t,
      HasDerivWithinAt (fun r : ℝ => (R r)⁻¹ + η * r)
        (-(R' s) / R s ^ 2 + η) (Icc c t) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun r : ℝ => (R r)⁻¹) (-(R' s) / R s ^ 2) (Icc c t) s :=
      (hderiv s hs).inv (hpos s hs).ne'
    have h2 : HasDerivWithinAt (fun r : ℝ => η * r) η (Icc c t) s := by
      simpa using (hasDerivWithinAt_id s (Icc c t)).const_mul η
    exact h1.add h2
  have hwmono : MonotoneOn (fun r : ℝ => (R r)⁻¹ + η * r) (Icc c t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg hconv
      (fun s hs => (hwderiv s hs).continuousWithinAt)
      (fun s hs => (hwderiv s (interior_subset hs)).mono interior_subset) ?_
    intro s hs
    have hs' : s ∈ Icc c t := interior_subset hs
    have hR2 : 0 < R s ^ 2 := pow_pos (hpos s hs') 2
    have hdiv : R' s / R s ^ 2 ≤ η := (div_le_iff₀ hR2).mpr (hupper s hs')
    rw [neg_div]
    linarith
  intro s hs
  have hRs : 0 < R s := hpos s hs
  have hRsne : R s ≠ 0 := hRs.ne'
  refine ⟨?_, hmonoR hs htmem hs.2⟩
  have hwle := hwmono hs htmem hs.2
  have hts : t - s ≤ (2 * η * R t)⁻¹ := le_trans (by linarith [hs.1]) hlen
  have hcalc : η * (2 * η * R t)⁻¹ = 1 / 2 * (R t)⁻¹ := by field_simp
  have hshort : η * (t - s) ≤ 1 / 2 * (R t)⁻¹ := by
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left hts hη.le
  have hexpand : η * (t - s) = η * t - η * s := by ring
  have hBA : (R s)⁻¹ ≤ 3 / 2 * (R t)⁻¹ := by
    simp only at hwle
    linarith
  have hsi : (R s)⁻¹ * R s = 1 := inv_mul_cancel₀ hRsne
  have hti : (R t)⁻¹ * R t = 1 := inv_mul_cancel₀ hRtne
  have hstep : (1 : ℝ) ≤ 3 / 2 * (R t)⁻¹ * R s := by
    have h := mul_le_mul_of_nonneg_right hBA hRs.le
    rwa [hsi] at h
  have hstep2 : R t ≤ 3 / 2 * R s := by
    have h := mul_le_mul_of_nonneg_right hstep hRt.le
    rw [one_mul] at h
    calc R t ≤ 3 / 2 * (R t)⁻¹ * R s * R t := h
      _ = 3 / 2 * ((R t)⁻¹ * R t) * R s := by ring
      _ = 3 / 2 * R s := by rw [hti]; ring
  linarith

theorem scalar_temporal_scale_comparison {R R' : ℝ → ℝ} {η t : ℝ}
    (hη : 0 < η) (hRt : 0 < R t)
    (hpos : ∀ s ∈ Icc (t - (2 * η * R t)⁻¹) t, 0 < R s)
    (hderiv : ∀ s ∈ Icc (t - (2 * η * R t)⁻¹) t,
      HasDerivWithinAt R (R' s) (Icc (t - (2 * η * R t)⁻¹) t) s)
    (hmono : ∀ s ∈ Icc (t - (2 * η * R t)⁻¹) t, 0 ≤ R' s)
    (hupper : ∀ s ∈ Icc (t - (2 * η * R t)⁻¹) t, R' s ≤ η * R s ^ 2) :
    ∀ s ∈ Icc (t - (2 * η * R t)⁻¹) t, 2 / 3 * R t ≤ R s ∧ R s ≤ R t :=
  scalar_temporal_scale_comparison_of_le hη
    (sub_le_self t (by positivity)) hRt (le_of_eq (sub_sub_cancel t _))
    hpos hderiv hmono hupper

end DifferentialGeometry.Analysis.ODE
