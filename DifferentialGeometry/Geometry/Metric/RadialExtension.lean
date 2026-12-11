module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radialExtensionOnSphere
    (β : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) (z : E) : E := by
  classical
  exact if h : z = 0 then 0 else
    ‖z‖ • (β ⟨(‖z‖ : ℝ)⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩ : E)

@[simp] theorem radialExtensionOnSphere_zero
    (β : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) :
    radialExtensionOnSphere β 0 = 0 := by
  unfold radialExtensionOnSphere
  simp

theorem radialExtensionOnSphere_smul
    (β : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    {r : ℝ} (hr : 0 ≤ r) {ξ : E} (hξ : ξ ∈ Metric.sphere (0 : E) 1) :
    radialExtensionOnSphere β (r • ξ) = r • (β ⟨ξ, hξ⟩ : E) := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  rcases hr.eq_or_lt with rfl | hr'
  · simp [radialExtensionOnSphere_zero]
  · have hne : r • ξ ≠ 0 := smul_ne_zero hr'.ne' (by rintro rfl; simp at hξn)
    have hnorm : ‖r • ξ‖ = r := by rw [norm_smul, hξn, mul_one, Real.norm_of_nonneg hr]
    have hrne : (r : ℝ) ≠ 0 := hr'.ne'
    have harg : (⟨(‖r • ξ‖ : ℝ)⁻¹ • (r • ξ), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩ : Metric.sphere (0 : E) 1) =
        ⟨ξ, hξ⟩ := by
      apply Subtype.ext
      change (‖r • ξ‖ : ℝ)⁻¹ • (r • ξ) = ξ
      rw [hnorm, smul_smul, inv_mul_cancel₀ hrne, one_smul]
    unfold radialExtensionOnSphere
    rw [dite_eq_right hne, harg, hnorm]

private theorem exists_eq_norm_smul_of_ne_zero {z : E} (hz : z ≠ 0) :
    ∃ ξ ∈ Metric.sphere (0 : E) 1, z = ‖z‖ • ξ := by
  have hn : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨(‖z‖ : ℝ)⁻¹ • z, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn]
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem radialExtensionOnSphere_norm
    (β : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) (z : E) :
    ‖radialExtensionOnSphere β z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · rw [hz, radialExtensionOnSphere_zero]
  · obtain ⟨ξ, hξ, hz'⟩ := exists_eq_norm_smul_of_ne_zero hz
    have h1 : ‖(β ⟨ξ, hξ⟩ : E)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (β ⟨ξ, hξ⟩).property
    conv_lhs => rw [hz']
    rw [radialExtensionOnSphere_smul β (norm_nonneg z) hξ, norm_smul, h1, mul_one,
      norm_norm]

private theorem radial_norm_sub_le {r s K : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hK : 1 ≤ K)
    {a b ξ η : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    (h : ‖a - b‖ ≤ K * ‖ξ - η‖) : ‖r • a - s • b‖ ≤ K * ‖r • ξ - s • η‖ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hsq : ‖a - b‖ ^ 2 ≤ (K * ‖ξ - η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hrs : 0 ≤ r * s := mul_nonneg hr hs
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hmain : ‖r • a - s • b‖ ^ 2 ≤ (K * ‖r • ξ - s • η‖) ^ 2 := by
    have hsq₁ : ‖r • a - s • b‖ ^ 2 = (r - s) ^ 2 + r * s * ‖a - b‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, ha, hb, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs]
      ring
    have hsq₂ : ‖r • ξ - s • η‖ ^ 2 = (r - s) ^ 2 + r * s * ‖ξ - η‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, hξ, hη, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs]
      ring
    rw [hsq₁, mul_pow, hsq₂]
    have h1 : (r - s) ^ 2 ≤ K ^ 2 * (r - s) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hK2
    have h2 : r * s * ‖a - b‖ ^ 2 ≤ r * s * (K ^ 2 * ‖ξ - η‖ ^ 2) := by
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_left hsq hrs
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
    two_ne_zero).mp hmain

theorem radialExtension_dist_le
    (β : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) {K : ℝ} (hK : 1 ≤ K)
    (hβ : ∀ x y : Metric.sphere (0 : E) 1,
      dist (β x) (β y) ≤ K * dist x y ∧
        dist x y ≤ K * dist (β x) (β y)) (x y : E) :
    dist (radialExtensionOnSphere β x) (radialExtensionOnSphere β y) ≤ K * dist x y ∧
      dist x y ≤ K * dist (radialExtensionOnSphere β x) (radialExtensionOnSphere β y) := by
  by_cases hx0 : x = 0
  · subst x
    rw [radialExtensionOnSphere_zero, dist_zero_left, radialExtensionOnSphere_norm,
      dist_zero_left]
    constructor <;> nlinarith [norm_nonneg y, hK]
  · by_cases hy0 : y = 0
    · subst y
      rw [radialExtensionOnSphere_zero, dist_zero_right, radialExtensionOnSphere_norm,
        dist_zero_right]
      constructor <;> nlinarith [norm_nonneg x, hK]
    · obtain ⟨ξ, hξ, hx⟩ := exists_eq_norm_smul_of_ne_zero hx0
      obtain ⟨η, hη, hy⟩ := exists_eq_norm_smul_of_ne_zero hy0
      have hEx : radialExtensionOnSphere β x = ‖x‖ • (β ⟨ξ, hξ⟩ : E) := by
        conv_lhs => rw [hx]
        exact radialExtensionOnSphere_smul β (norm_nonneg x) hξ
      have hEy : radialExtensionOnSphere β y = ‖y‖ • (β ⟨η, hη⟩ : E) := by
        conv_lhs => rw [hy]
        exact radialExtensionOnSphere_smul β (norm_nonneg y) hη
      have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
      have hηn : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
      have haξ : ‖(β ⟨ξ, hξ⟩ : E)‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (β ⟨ξ, hξ⟩).property
      have haη : ‖(β ⟨η, hη⟩ : E)‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (β ⟨η, hη⟩).property
      obtain ⟨h₁, h₂⟩ := hβ ⟨ξ, hξ⟩ ⟨η, hη⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h₁ h₂
      have hxy : x - y = ‖x‖ • ξ - ‖y‖ • η := by rw [← hx, ← hy]
      rw [hEx, hEy, dist_eq_norm, dist_eq_norm, hxy]
      exact ⟨radial_norm_sub_le (norm_nonneg x) (norm_nonneg y) hK haξ haη hξn hηn h₁,
        radial_norm_sub_le (norm_nonneg x) (norm_nonneg y) hK hξn hηn haξ haη h₂⟩

theorem radialExtension_bilipschitz
    (β : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) {K : ℝ} (hK : 1 ≤ K)
    (hβ : ∀ x y : Metric.sphere (0 : E) 1,
      dist (β x) (β y) ≤ K * dist x y ∧
        dist x y ≤ K * dist (β x) (β y)) (hβbij : Function.Bijective β) :
    (∀ x y : E,
      dist (radialExtensionOnSphere β x) (radialExtensionOnSphere β y) ≤ K * dist x y ∧
        dist x y ≤
          K * dist (radialExtensionOnSphere β x) (radialExtensionOnSphere β y)) ∧
      BijOn (radialExtensionOnSphere β) (Metric.closedBall (0 : E) 1)
        (Metric.closedBall (0 : E) 1) ∧
        ∀ (z : E) (hz : z ∈ Metric.sphere (0 : E) 1),
          radialExtensionOnSphere β z = (β ⟨z, hz⟩ : E) := by
  have hdist := radialExtension_dist_le β hK hβ
  refine ⟨?_, ?_, ?_⟩
  · exact hdist
  · refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [mem_closedBall_zero_iff, radialExtensionOnSphere_norm]
      exact mem_closedBall_zero_iff.mp hz
    · intro x _ y _ hxy
      have h := (hdist x y).2
      rw [hxy, dist_self, mul_zero] at h
      exact dist_le_zero.mp h
    · intro w hw
      by_cases hw0 : w = 0
      · subst w
        exact ⟨0, by simp, by simp [radialExtensionOnSphere_zero]⟩
      · obtain ⟨η, hη, hwη⟩ := exists_eq_norm_smul_of_ne_zero hw0
        obtain ⟨ξ, hξ⟩ := hβbij.surjective ⟨η, hη⟩
        refine ⟨‖w‖ • (ξ : E), ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul]
          have hξn : ‖(ξ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.property
          rw [hξn, mul_one, norm_norm]
          exact mem_closedBall_zero_iff.mp hw
        · rw [radialExtensionOnSphere_smul β (norm_nonneg w) ξ.property]
          change ‖w‖ • (β ξ : E) = w
          rw [hξ, ← hwη]
  · intro z hz
    simpa only [one_smul] using radialExtensionOnSphere_smul β zero_le_one hz

end DifferentialGeometry.Geometry
