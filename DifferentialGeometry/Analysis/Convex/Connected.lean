module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace Convex

theorem isConnected_sdiff_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : Convex ℝ A) {c : E} {r : ℝ} (hr : 0 < r)
    (hsphere : IsPathConnected (Metric.sphere c r)) (hs : Metric.sphere c r ⊆ A) :
    IsConnected (A \ Metric.ball c r) := by
  have hsphereS : Metric.sphere c r ⊆ A \ Metric.ball c r := by
    intro z hz
    refine ⟨hs hz, ?_⟩
    rw [Metric.mem_ball]
    have hzr : dist z c = r := by simpa only [Metric.mem_sphere] using hz
    linarith
  have hpre : IsPreconnected (Metric.sphere c r) := hsphere.isConnected.isPreconnected
  obtain ⟨p, hp⟩ := hsphere.nonempty
  refine ⟨⟨p, hsphereS hp⟩, isPreconnected_of_forall p ?_⟩
  intro x hx
  have hxA : x ∈ A := hx.1
  have hxr : r ≤ dist x c := not_lt.mp hx.2
  let d : E := x - c
  let u : E := ‖d‖⁻¹ • d
  let y : E := c + r • u
  have hd : r ≤ ‖d‖ := by
    simpa only [d, dist_eq_norm] using hxr
  have hdne : d ≠ 0 := by
    intro h
    rw [h, norm_zero] at hd
    linarith
  have hdu : d = ‖d‖ • u := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hdne), one_smul]
  have hnormu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg d)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdne)]
  have hy : y ∈ Metric.sphere c r := by
    rw [Metric.mem_sphere, dist_eq_norm]
    dsimp only [y]
    rw [add_sub_cancel_left, norm_smul, hnormu, Real.norm_of_nonneg hr.le, mul_one]
  have hseg : segment ℝ x y ⊆ A \ Metric.ball c r := by
    intro z hz
    have hzA : z ∈ A := hA.segment_subset hxA (hs hy) hz
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hzA, ?_⟩
    have hcoef : r ≤ a * ‖d‖ + b * r := by
      nlinarith [hd, ha, hb, hab, hr.le]
    have hxcd : x = c + d := by
      dsimp only [d]
      abel
    have hx' : x = c + ‖d‖ • u := by
      rw [hxcd]
      conv_lhs => rw [hdu]
    have hzc : a • x + b • y - c = (a * ‖d‖ + b * r) • u := by
      rw [hx']
      dsimp only [y]
      calc
        a • (c + ‖d‖ • u) + b • (c + r • u) - c =
            (a + b) • c + (a * ‖d‖ + b * r) • u - c := by
          module
        _ = (a * ‖d‖ + b * r) • u := by
          rw [hab, one_smul]
          module
    have hcoef_nonneg : 0 ≤ a * ‖d‖ + b * r := by
      nlinarith [norm_nonneg d, ha, hb, hr.le]
    have hnorm : ‖a • x + b • y - c‖ = a * ‖d‖ + b * r := by
      rw [hzc, norm_smul, hnormu, mul_one, Real.norm_of_nonneg hcoef_nonneg]
    rw [Metric.mem_ball, dist_eq_norm, hnorm]
    exact not_lt.mpr hcoef
  refine ⟨Metric.sphere c r ∪ segment ℝ x y, union_subset hsphereS hseg,
    Or.inl hp, Or.inr (left_mem_segment ℝ x y), ?_⟩
  exact hpre.union y hy (right_mem_segment ℝ x y) (convex_segment x y).isPreconnected

end Convex
