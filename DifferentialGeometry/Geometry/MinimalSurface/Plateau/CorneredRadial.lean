module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import DifferentialGeometry.Geometry.Metric.RadialExtension

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal RealInnerProductSpace ComplexConjugate

namespace DifferentialGeometry.Geometry

def BilipschitzOn (b : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∃ K : ℝ≥0, ∀ x ∈ S, ∀ y ∈ S, dist (b x) (b y) ≤ K * dist x y ∧ dist x y ≤ K * dist (b x) (b y)

def radialExtension (β : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else (‖z‖ : ℂ) * β (z / (‖z‖ : ℂ))

theorem bilipschitzOn_id (S : Set ℂ) : BilipschitzOn id S :=
  ⟨1, fun x _ y _ => by simp⟩

theorem BilipschitzOn.mono {b : ℂ → ℂ} {S T : Set ℂ} (hb : BilipschitzOn b T)
    (hST : S ⊆ T) : BilipschitzOn b S := by
  obtain ⟨K, hK⟩ := hb
  exact ⟨K, fun x hx y hy => hK x (hST hx) y (hST hy)⟩

theorem BilipschitzOn.exists_one_le {b : ℂ → ℂ} {S : Set ℂ} (hb : BilipschitzOn b S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ S, ∀ y ∈ S,
      dist (b x) (b y) ≤ K * dist x y ∧ dist x y ≤ K * dist (b x) (b y) := by
  obtain ⟨K, hK⟩ := hb
  refine ⟨max (K : ℝ) 1, le_max_right _ _, fun x hx y hy => ?_⟩
  obtain ⟨h₁, h₂⟩ := hK x hx y hy
  have hd₁ : 0 ≤ dist x y := dist_nonneg
  have hd₂ : 0 ≤ dist (b x) (b y) := dist_nonneg
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd₁),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd₂)⟩

theorem radial_norm_sub_sq (r s : ℝ) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖r • a - s • b‖ ^ 2 = (r - s) ^ 2 + r * s * ‖a - b‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, ha, hb, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    sq_abs]
  ring

theorem radial_norm_sub_le {r s K : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hK : 1 ≤ K)
    {a b ξ η : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    (h : ‖a - b‖ ≤ K * ‖ξ - η‖) : ‖r • a - s • b‖ ≤ K * ‖r • ξ - s • η‖ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hsq : ‖a - b‖ ^ 2 ≤ (K * ‖ξ - η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hrs : 0 ≤ r * s := mul_nonneg hr hs
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hmain : ‖r • a - s • b‖ ^ 2 ≤ (K * ‖r • ξ - s • η‖) ^ 2 := by
    rw [radial_norm_sub_sq r s ha hb, mul_pow, radial_norm_sub_sq r s hξ hη]
    have h1 : (r - s) ^ 2 ≤ K ^ 2 * (r - s) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hK2
    have h2 : r * s * ‖a - b‖ ^ 2 ≤ r * s * (K ^ 2 * ‖ξ - η‖ ^ 2) := by
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_left hsq hrs
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
    two_ne_zero).mp hmain

theorem exists_mem_sphere_eq_norm_smul (z : ℂ) :
    ∃ ξ ∈ Metric.sphere (0 : ℂ) 1, z = ‖z‖ • ξ := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, div_self (norm_ne_zero_iff.mpr hz)]
    · rw [Complex.real_smul, mul_div_cancel₀ z hn]

theorem radialExtension_smul (β : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) {ξ : ℂ}
    (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) : radialExtension β (r • ξ) = r • β ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  rcases hr.eq_or_lt with rfl | hr'
  · simp [radialExtension]
  · have hne : r • ξ ≠ 0 := smul_ne_zero hr'.ne' (by rintro rfl; simp at hξn)
    have hnorm : ‖r • ξ‖ = r := by rw [norm_smul, hξn, mul_one, Real.norm_of_nonneg hr]
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
    unfold radialExtension
    simp only [hne, ↓reduceIte]
    rw [hnorm, Complex.real_smul, Complex.real_smul, mul_div_cancel_left₀ ξ hrc]

theorem radialExtension_eqOn_sphere (β : ℂ → ℂ) :
    EqOn (radialExtension β) β (Metric.sphere 0 1) := by
  intro z hz
  simpa only [one_smul] using radialExtension_smul β zero_le_one hz

theorem norm_radialExtension {β : ℂ → ℂ}
    (hβS : MapsTo β (Metric.sphere 0 1) (Metric.sphere 0 1)) (z : ℂ) :
    ‖radialExtension β z‖ = ‖z‖ := by
  obtain ⟨ξ, hξ, hz⟩ := exists_mem_sphere_eq_norm_smul z
  have h1 : ‖β ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hβS hξ)
  conv_lhs => rw [hz]
  rw [radialExtension_smul β (norm_nonneg z) hξ, norm_smul, h1, mul_one, norm_norm]

theorem radialExtension_bilipschitz_univ {β : ℂ → ℂ} {K : ℝ} (hK : 1 ≤ K)
    (hβ : ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1,
      dist (β x) (β y) ≤ K * dist x y ∧ dist x y ≤ K * dist (β x) (β y))
    (hβS : MapsTo β (Metric.sphere 0 1) (Metric.sphere 0 1)) (x y : ℂ) :
    dist (radialExtension β x) (radialExtension β y) ≤ K * dist x y ∧
      dist x y ≤ K * dist (radialExtension β x) (radialExtension β y) := by
  let βs : Metric.sphere (0 : ℂ) 1 → Metric.sphere (0 : ℂ) 1 :=
    fun x => ⟨β (x : ℂ), hβS x.property⟩
  have hβs : ∀ x y : Metric.sphere (0 : ℂ) 1,
      dist (βs x) (βs y) ≤ K * dist x y ∧
        dist x y ≤ K * dist (βs x) (βs y) := by
    intro x y
    simpa [βs, Subtype.dist_eq] using hβ x x.property y y.property
  have hEq : ∀ z : ℂ, radialExtension β z = radialExtensionOnSphere βs z := by
    intro z
    obtain ⟨ξ, hξ, hz⟩ := exists_mem_sphere_eq_norm_smul z
    rw [hz, radialExtension_smul β (norm_nonneg z) hξ,
      radialExtensionOnSphere_smul βs (norm_nonneg z) hξ]
  have hdist := radialExtension_dist_le βs hK hβs
  rw [hEq x, hEq y]
  exact hdist x y

theorem radial_extension_bilipschitz {β : ℂ → ℂ}
    (hβ : BilipschitzOn β (Metric.sphere 0 1))
    (hβS : BijOn β (Metric.sphere 0 1) (Metric.sphere 0 1)) :
    BilipschitzOn (radialExtension β) (Metric.closedBall 0 1) ∧
      BijOn (radialExtension β) (Metric.closedBall 0 1) (Metric.closedBall 0 1) ∧
      EqOn (radialExtension β) β (Metric.sphere 0 1) := by
  obtain ⟨K, hK, hKβ⟩ := hβ.exists_one_le
  let βs : Metric.sphere (0 : ℂ) 1 → Metric.sphere (0 : ℂ) 1 :=
    fun x => ⟨β (x : ℂ), hβS.mapsTo x.property⟩
  have hβs : ∀ x y : Metric.sphere (0 : ℂ) 1,
      dist (βs x) (βs y) ≤ K * dist x y ∧
        dist x y ≤ K * dist (βs x) (βs y) := by
    intro x y
    simpa [βs, Subtype.dist_eq] using hKβ x x.property y y.property
  have hbij : Function.Bijective βs := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact hβS.injOn x.property y.property (congrArg Subtype.val hxy)
    · intro y
      obtain ⟨x, hx, hxy⟩ := hβS.surjOn y.property
      refine ⟨⟨x, hx⟩, ?_⟩
      exact Subtype.ext hxy
  have hEq : ∀ z : ℂ, radialExtension β z = radialExtensionOnSphere βs z := by
    intro z
    obtain ⟨ξ, hξ, hz⟩ := exists_mem_sphere_eq_norm_smul z
    rw [hz, radialExtension_smul β (norm_nonneg z) hξ,
      radialExtensionOnSphere_smul βs (norm_nonneg z) hξ]
  have hmain := radialExtension_bilipschitz βs hK hβs hbij
  refine ⟨⟨⟨K, zero_le_one.trans hK⟩, fun x _ y _ => ?_⟩, ?_,
    radialExtension_eqOn_sphere β⟩
  · rw [hEq x, hEq y]
    exact hmain.1 x y
  · exact hmain.2.1.congr (fun z _ => (hEq z).symm)

end DifferentialGeometry.Geometry
