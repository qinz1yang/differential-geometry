import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal RealInnerProductSpace ComplexConjugate

namespace DifferentialGeometry.Geometry

def BilipschitzOn_R13 (b : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∃ K : ℝ≥0, ∀ x ∈ S, ∀ y ∈ S, dist (b x) (b y) ≤ K * dist x y ∧ dist x y ≤ K * dist (b x) (b y)

def radialExtension_R13 (β : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else (‖z‖ : ℂ) * β (z / (‖z‖ : ℂ))

theorem bilipschitzOn_id_R13 (S : Set ℂ) : BilipschitzOn_R13 id S :=
  ⟨1, fun x _ y _ => by simp⟩

theorem BilipschitzOn_R13.mono {b : ℂ → ℂ} {S T : Set ℂ} (hb : BilipschitzOn_R13 b T)
    (hST : S ⊆ T) : BilipschitzOn_R13 b S := by
  obtain ⟨K, hK⟩ := hb
  exact ⟨K, fun x hx y hy => hK x (hST hx) y (hST hy)⟩

theorem BilipschitzOn_R13.exists_one_le {b : ℂ → ℂ} {S : Set ℂ} (hb : BilipschitzOn_R13 b S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ S, ∀ y ∈ S,
      dist (b x) (b y) ≤ K * dist x y ∧ dist x y ≤ K * dist (b x) (b y) := by
  obtain ⟨K, hK⟩ := hb
  refine ⟨max (K : ℝ) 1, le_max_right _ _, fun x hx y hy => ?_⟩
  obtain ⟨h₁, h₂⟩ := hK x hx y hy
  have hd₁ : 0 ≤ dist x y := dist_nonneg
  have hd₂ : 0 ≤ dist (b x) (b y) := dist_nonneg
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd₁),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd₂)⟩

theorem radial_norm_sub_sq_R13 (r s : ℝ) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖r • a - s • b‖ ^ 2 = (r - s) ^ 2 + r * s * ‖a - b‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, ha, hb, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    sq_abs]
  ring

theorem radial_norm_sub_le_R13 {r s K : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hK : 1 ≤ K)
    {a b ξ η : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    (h : ‖a - b‖ ≤ K * ‖ξ - η‖) : ‖r • a - s • b‖ ≤ K * ‖r • ξ - s • η‖ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hsq : ‖a - b‖ ^ 2 ≤ (K * ‖ξ - η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hrs : 0 ≤ r * s := mul_nonneg hr hs
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hmain : ‖r • a - s • b‖ ^ 2 ≤ (K * ‖r • ξ - s • η‖) ^ 2 := by
    rw [radial_norm_sub_sq_R13 r s ha hb, mul_pow, radial_norm_sub_sq_R13 r s hξ hη]
    have h1 : (r - s) ^ 2 ≤ K ^ 2 * (r - s) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hK2
    have h2 : r * s * ‖a - b‖ ^ 2 ≤ r * s * (K ^ 2 * ‖ξ - η‖ ^ 2) := by
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_left hsq hrs
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
    two_ne_zero).mp hmain

theorem exists_mem_sphere_eq_norm_smul_R13 (z : ℂ) :
    ∃ ξ ∈ Metric.sphere (0 : ℂ) 1, z = ‖z‖ • ξ := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, div_self (norm_ne_zero_iff.mpr hz)]
    · rw [Complex.real_smul, mul_div_cancel₀ z hn]

theorem radialExtension_smul_R13 (β : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) {ξ : ℂ}
    (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) : radialExtension_R13 β (r • ξ) = r • β ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  rcases hr.eq_or_lt with rfl | hr'
  · simp [radialExtension_R13]
  · have hne : r • ξ ≠ 0 := smul_ne_zero hr'.ne' (by rintro rfl; simp at hξn)
    have hnorm : ‖r • ξ‖ = r := by rw [norm_smul, hξn, mul_one, Real.norm_of_nonneg hr]
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
    unfold radialExtension_R13
    simp only [hne, ↓reduceIte]
    rw [hnorm, Complex.real_smul, Complex.real_smul, mul_div_cancel_left₀ ξ hrc]

theorem radialExtension_eqOn_sphere_R13 (β : ℂ → ℂ) :
    EqOn (radialExtension_R13 β) β (Metric.sphere 0 1) := by
  intro z hz
  simpa only [one_smul] using radialExtension_smul_R13 β zero_le_one hz

theorem norm_radialExtension_R13 {β : ℂ → ℂ}
    (hβS : MapsTo β (Metric.sphere 0 1) (Metric.sphere 0 1)) (z : ℂ) :
    ‖radialExtension_R13 β z‖ = ‖z‖ := by
  obtain ⟨ξ, hξ, hz⟩ := exists_mem_sphere_eq_norm_smul_R13 z
  have h1 : ‖β ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hβS hξ)
  conv_lhs => rw [hz]
  rw [radialExtension_smul_R13 β (norm_nonneg z) hξ, norm_smul, h1, mul_one, norm_norm]

theorem radialExtension_bilipschitz_univ_R13 {β : ℂ → ℂ} {K : ℝ} (hK : 1 ≤ K)
    (hβ : ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1,
      dist (β x) (β y) ≤ K * dist x y ∧ dist x y ≤ K * dist (β x) (β y))
    (hβS : MapsTo β (Metric.sphere 0 1) (Metric.sphere 0 1)) (x y : ℂ) :
    dist (radialExtension_R13 β x) (radialExtension_R13 β y) ≤ K * dist x y ∧
      dist x y ≤ K * dist (radialExtension_R13 β x) (radialExtension_R13 β y) := by
  obtain ⟨ξ, hξ, hx⟩ := exists_mem_sphere_eq_norm_smul_R13 x
  obtain ⟨η, hη, hy⟩ := exists_mem_sphere_eq_norm_smul_R13 y
  have hEx : radialExtension_R13 β x = ‖x‖ • β ξ := by
    conv_lhs => rw [hx]
    exact radialExtension_smul_R13 β (norm_nonneg x) hξ
  have hEy : radialExtension_R13 β y = ‖y‖ • β η := by
    conv_lhs => rw [hy]
    exact radialExtension_smul_R13 β (norm_nonneg y) hη
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hηn : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  have haξ : ‖β ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hβS hξ)
  have haη : ‖β η‖ = 1 := mem_sphere_zero_iff_norm.mp (hβS hη)
  obtain ⟨h₁, h₂⟩ := hβ ξ hξ η hη
  rw [dist_eq_norm, dist_eq_norm] at h₁ h₂
  have hxy : x - y = ‖x‖ • ξ - ‖y‖ • η := by rw [← hx, ← hy]
  rw [hEx, hEy, dist_eq_norm, dist_eq_norm, hxy]
  exact ⟨radial_norm_sub_le_R13 (norm_nonneg x) (norm_nonneg y) hK haξ haη hξn hηn h₁,
    radial_norm_sub_le_R13 (norm_nonneg x) (norm_nonneg y) hK hξn hηn haξ haη h₂⟩

theorem radial_extension_bilipschitz_R13 {β : ℂ → ℂ}
    (hβ : BilipschitzOn_R13 β (Metric.sphere 0 1))
    (hβS : BijOn β (Metric.sphere 0 1) (Metric.sphere 0 1)) :
    BilipschitzOn_R13 (radialExtension_R13 β) (Metric.closedBall 0 1) ∧
      BijOn (radialExtension_R13 β) (Metric.closedBall 0 1) (Metric.closedBall 0 1) ∧
      EqOn (radialExtension_R13 β) β (Metric.sphere 0 1) := by
  obtain ⟨K, hK, hKβ⟩ := hβ.exists_one_le
  have hglob := radialExtension_bilipschitz_univ_R13 hK hKβ hβS.mapsTo
  refine ⟨⟨⟨K, zero_le_one.trans hK⟩, fun x _ y _ => hglob x y⟩, ⟨?_, ?_, ?_⟩,
    radialExtension_eqOn_sphere_R13 β⟩
  · intro z hz
    rw [mem_closedBall_zero_iff, norm_radialExtension_R13 hβS.mapsTo]
    exact mem_closedBall_zero_iff.mp hz
  · intro x _ y _ hxy
    have h := (hglob x y).2
    rw [hxy, dist_self, mul_zero] at h
    exact dist_le_zero.mp h
  · intro w hw
    obtain ⟨ω, hω, hwω⟩ := exists_mem_sphere_eq_norm_smul_R13 w
    obtain ⟨ξ, hξ, hβξ⟩ := hβS.surjOn hω
    refine ⟨‖w‖ • ξ, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp hξ, mul_one,
        norm_norm]
      exact mem_closedBall_zero_iff.mp hw
    · rw [radialExtension_smul_R13 β (norm_nonneg w) hξ, hβξ, ← hwω]

end DifferentialGeometry.Geometry
