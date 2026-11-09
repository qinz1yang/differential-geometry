module

public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LaplacianCalculus
public import DifferentialGeometry.Geometry.Conformal.ConformalPlane

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter intervalIntegral InnerProductSpace
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis

theorem log_conformalFactor_eventuallyEq {u lam ρ : ℂ → ℝ} {z : ℂ}
    (hu : ContinuousAt u z) (hlam : ContinuousAt lam z) (hu0 : 0 < u z) (hlam0 : 0 < lam z)
    (hρ : ∀ p, ρ p = u p * Real.sqrt (lam p)) :
    (fun p => Real.log (ρ p)) =ᶠ[𝓝 z] fun p => Real.log (u p) + Real.log (lam p) / 2 := by
  filter_upwards [hu.eventually (lt_mem_nhds hu0), hlam.eventually (lt_mem_nhds hlam0)]
    with p hp hp'
  rw [hρ p, Real.log_mul hp.ne' (Real.sqrt_pos.2 hp').ne', Real.log_sqrt hp'.le]

theorem conformalCurvature_eq {u lam q ρ : ℂ → ℝ} {μ : ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hlam : ContDiffAt ℝ 2 lam z)
    (hu0 : 0 < u z) (hlam0 : 0 < lam z) (hρ : ∀ p, ρ p = u p * Real.sqrt (lam p))
    (hpde : Laplacian.laplacian u z = lam z *
      (-Laplacian.laplacian (fun p => Real.log (lam p)) z / (2 * lam z) - q z - μ) * u z) :
    -(ρ z)⁻¹ ^ 2 * Laplacian.laplacian (fun p => Real.log (ρ p)) z =
      (u z)⁻¹ ^ 2 * (q z + μ + (lam z)⁻¹ * (fderiv ℝ (fun p => Real.log (u p)) z 1 ^ 2 +
        fderiv ℝ (fun p => Real.log (u p)) z Complex.I ^ 2)) := by
  have hlogu : ContDiffAt ℝ 2 (fun p => Real.log (u p)) z :=
    (Real.contDiffAt_log.2 hu0.ne').comp z hu
  have hloglam : ContDiffAt ℝ 2 (fun p => Real.log (lam p)) z :=
    (Real.contDiffAt_log.2 hlam0.ne').comp z hlam
  rw [(laplacian_congr_nhds (log_conformalFactor_eventuallyEq
    (hu.continuousAt) (hlam.continuousAt) hu0 hlam0 hρ)).eq_of_nhds]
  have hhalf : ContDiffAt ℝ 2 (fun p => Real.log (lam p) / 2) z := hloglam.div_const 2
  have hadd : Laplacian.laplacian (fun p => Real.log (u p) + Real.log (lam p) / 2) z =
      Laplacian.laplacian (fun p => Real.log (u p)) z +
        Laplacian.laplacian (fun p => Real.log (lam p)) z / 2 := by
    have h1 := hlogu.laplacian_add hhalf
    have h2 : Laplacian.laplacian (fun p => Real.log (lam p) / 2) z =
        Laplacian.laplacian (fun p => Real.log (lam p)) z / 2 := by
      have h3 := laplacian_smul (E := ℂ) (F := ℝ) (1 / 2 : ℝ) hloglam
      have h4 : (fun p => Real.log (lam p) / 2) = (1 / 2 : ℝ) • (fun p => Real.log (lam p)) := by
        funext p
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h4, h3]
      simp only [smul_eq_mul]
      ring
    rw [h2] at h1
    exact h1
  rw [hadd, laplacian_log hu hu0.ne']
  set A := fderiv ℝ u z 1
  set B := fderiv ℝ u z Complex.I
  have hdu : fderiv ℝ (fun p => Real.log (u p)) z = (u z)⁻¹ • fderiv ℝ u z := by
    have := (hu.differentiableAt (by norm_num)).hasFDerivAt.log hu0.ne'
    exact this.fderiv
  have hA : fderiv ℝ (fun p => Real.log (u p)) z 1 = A / u z := by
    rw [hdu]; simp [A, div_eq_inv_mul]
  have hB : fderiv ℝ (fun p => Real.log (u p)) z Complex.I = B / u z := by
    rw [hdu]; simp [B, div_eq_inv_mul]
  rw [hA, hB, hρ z]
  have hs : Real.sqrt (lam z) ^ 2 = lam z := Real.sq_sqrt hlam0.le
  set D := Laplacian.laplacian (fun p => Real.log (lam p)) z
  set Δu := Laplacian.laplacian u z
  have hΔu : Δu / u z = -D / 2 - lam z * (q z + μ) := by
    rw [hpde]
    field_simp
    ring
  have hu1 : u z ≠ 0 := hu0.ne'
  have hl1 : lam z ≠ 0 := hlam0.ne'
  have hsq : Real.sqrt (lam z) ≠ 0 := (Real.sqrt_pos.2 hlam0).ne'
  have hmain : -(u z * Real.sqrt (lam z))⁻¹ ^ 2 * (Δu / u z - (A ^ 2 + B ^ 2) / u z ^ 2 + D / 2) =
      (u z)⁻¹ ^ 2 * (q z + μ + (lam z)⁻¹ * ((A / u z) ^ 2 + (B / u z) ^ 2)) := by
    rw [hΔu]
    rw [inv_pow, mul_pow, hs]
    field_simp
    ring
  exact hmain

theorem planeGaussianCurvature_eq {u lam q ρ f : ℂ → ℝ} {μ : ℝ} {z : ℂ}
    (hf : ContDiff ℝ ∞ f) (hfρ : f =ᶠ[𝓝 z] fun p => Real.log (ρ p))
    (hu : ContDiffAt ℝ 2 u z) (hlam : ContDiffAt ℝ 2 lam z)
    (hu0 : 0 < u z) (hlam0 : 0 < lam z) (hρ : ∀ p, ρ p = u p * Real.sqrt (lam p))
    (hpde : Laplacian.laplacian u z = lam z *
      (-Laplacian.laplacian (fun p => Real.log (lam p)) z / (2 * lam z) - q z - μ) * u z) :
    planeGaussianCurvature (conformalEuclideanMetric f hf) z =
      (u z)⁻¹ ^ 2 * (q z + μ + (lam z)⁻¹ * (fderiv ℝ (fun p => Real.log (u p)) z 1 ^ 2 +
        fderiv ℝ (fun p => Real.log (u p)) z Complex.I ^ 2)) := by
  rw [planeGaussianCurvature_conformal hf, (laplacian_congr_nhds hfρ).eq_of_nhds,
    ← conformalCurvature_eq hu hlam hu0 hlam0 hρ hpde]
  have hρz : 0 < ρ z := by
    rw [hρ z]
    exact mul_pos hu0 (Real.sqrt_pos.2 hlam0)
  have hfz : f z = Real.log (ρ z) := hfρ.self_of_nhds
  rw [hfz, show -2 * Real.log (ρ z) = -(2 * Real.log (ρ z)) by ring, Real.exp_neg,
    show 2 * Real.log (ρ z) = Real.log (ρ z ^ 2) by
      rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity), inv_pow]

theorem fderiv_apply_eq (f : ℂ → ℝ) (z w : ℂ) :
    fderiv ℝ f z w = w.re * fderiv ℝ f z 1 + w.im * fderiv ℝ f z Complex.I := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem sigma_half_add_sq_le {g : ℂ → ℝ} {z w : ℂ} {lamz qz μ σ : ℝ} (hlam : 0 < lamz)
    (hw : lamz * ‖w‖ ^ 2 = 1) (hq : σ / 2 ≤ qz) (hμ : 0 ≤ μ) :
    σ / 2 + (fderiv ℝ g z w) ^ 2 ≤
      qz + μ + lamz⁻¹ * (fderiv ℝ g z 1 ^ 2 + fderiv ℝ g z Complex.I ^ 2) := by
  rw [fderiv_apply_eq g z w]
  set a := fderiv ℝ g z 1
  set b := fderiv ℝ g z Complex.I
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hinv : lamz⁻¹ = w.re ^ 2 + w.im ^ 2 := by
    rw [← hn]
    field_simp
    linarith
  have hcs : (w.re * a + w.im * b) ^ 2 ≤ (w.re ^ 2 + w.im ^ 2) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (w.re * b - w.im * a)]
  rw [hinv]
  linarith

theorem weighted_stability_of_second_variation
    {u lam q ρ : ℂ → ℝ} {μ L : ℝ} {c : ℝ → ℂ} {v Q : ℝ → ℝ} (hL : 0 ≤ L)
    (hρ : ∀ p, ρ p = u p * Real.sqrt (lam p))
    (hu0 : ∀ s ∈ Icc 0 L, 0 < u (c s)) (hlam0 : ∀ s ∈ Icc 0 L, 0 < lam (c s))
    (hu : ∀ s ∈ Icc 0 L, ContDiffAt ℝ 2 u (c s))
    (hlam : ∀ s ∈ Icc 0 L, ContDiffAt ℝ 2 lam (c s))
    (hpde : ∀ s ∈ Icc 0 L, Laplacian.laplacian u (c s) = lam (c s) *
      (-Laplacian.laplacian (fun p => Real.log (lam p)) (c s) / (2 * lam (c s)) - q (c s) - μ) *
        u (c s))
    (harc : ∀ s ∈ Icc 0 L, lam (c s) * ‖deriv c s‖ ^ 2 = 1)
    (hv : ∀ s ∈ Icc 0 L, v s = Real.log (u (c s)))
    (hQ : ∀ s ∈ Icc 0 L, Q s = q (c s) + μ + (lam (c s))⁻¹ *
      (fderiv ℝ (fun p => Real.log (u p)) (c s) 1 ^ 2 +
        fderiv ℝ (fun p => Real.log (u p)) (c s) Complex.I ^ 2))
    (hd : ∀ φ φ' : ℝ → ℝ, (∀ s, HasDerivAt φ (φ' s) s) → Continuous φ' → φ 0 = 0 → φ L = 0 →
      0 ≤ ∫ s in (0 : ℝ)..L, (φ' s ^ 2 / (ρ (c s) * ‖deriv c s‖) -
        (-(ρ (c s))⁻¹ ^ 2 * Laplacian.laplacian (fun p => Real.log (ρ p)) (c s)) *
          (ρ (c s) * ‖deriv c s‖) * φ s ^ 2)) :
    ∀ φ φ' : ℝ → ℝ, (∀ s, HasDerivAt φ (φ' s) s) → Continuous φ' → φ 0 = 0 → φ L = 0 →
      0 ≤ ∫ s in (0 : ℝ)..L, Real.exp (-v s) * (φ' s ^ 2 - Q s * φ s ^ 2) := by
  intro φ φ' h1 h2 h3 h4
  refine (hd φ φ' h1 h2 h3 h4).trans_eq (intervalIntegral.integral_congr fun s hs => ?_)
  have hs' : s ∈ Icc 0 L := by rwa [uIcc_of_le hL] at hs
  have hu1 := hu0 s hs'
  have hl1 := hlam0 s hs'
  have hsq : Real.sqrt (lam (c s)) * ‖deriv c s‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg (deriv c s)), ← Real.sqrt_mul hl1.le, harc s hs',
      Real.sqrt_one]
  have hê : ρ (c s) * ‖deriv c s‖ = u (c s) := by
    rw [hρ, mul_assoc, hsq, mul_one]
  have hK := conformalCurvature_eq (q := q) (μ := μ) (hu s hs') (hlam s hs') hu1 hl1 hρ
    (hpde s hs')
  rw [hê, hK, ← hQ s hs', hv s hs', Real.exp_neg, Real.exp_log hu1]
  field_simp

end DifferentialGeometry.Geometry
