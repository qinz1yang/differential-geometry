module

public import DifferentialGeometry.Geometry.Geodesic.ConformalPlane.SphereStabilityRadius

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Geometry

theorem radius_lt_eight_of_sphere {Ω : Set ℂ} (hΩ : IsOpen Ω) {lam u q d : ℂ → ℝ}
    {μ : ℝ} (hlam : ContDiffOn ℝ ∞ lam Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hlam0 : ∀ z ∈ Ω, 0 < lam z) (hu0 : ∀ z ∈ Ω, 0 < u z) (hq : ContinuousOn q Ω)
    (hμ : 0 ≤ μ) (hd : ContinuousOn d Ω)
    (hseg : ∀ x y : ℂ, segment ℝ x y ⊆ Ω →
      d y ≤ d x + ∫ t in (0 : ℝ)..1, Real.sqrt (lam (x + t • (y - x))) * ‖y - x‖)
    {p : ℂ} (hp : p ∈ Ω) (hdp : d p = 0) {r : ℝ} (hr : 0 < r)
    (hK : IsCompact {z | z ∈ Ω ∧ d z ≤ r})
    (hqσ : ∀ z ∈ Ω, d z ≤ r → (1 / 2 : ℝ) / 2 ≤ q z)
    (hpde : ∀ z ∈ Ω, d z ≤ r → Laplacian.laplacian u z = lam z *
      (-Laplacian.laplacian (fun p => Real.log (lam p)) z / (2 * lam z) - q z - μ) * u z) :
    r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2))) ∧ r < 8 := by
  have h := radius_le_of_sphere (σ := 1 / 2) hΩ hlam hu hlam0 hu0 hq (by norm_num) hμ hd hseg
    hp hdp hr hK hqσ hpde
  exact ⟨h, h.trans_lt DifferentialGeometry.Analysis.two_pi_sqrt_two_div_three_half_lt_eight⟩

end DifferentialGeometry.Geometry
