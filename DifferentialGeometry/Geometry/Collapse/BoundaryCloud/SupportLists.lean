module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Collapse.BoundaryCloud

variable {X : Type*} [PseudoMetricSpace X]

theorem reference_radius_lt_two_mul {ρ : X → ℝ} {Λ : NNReal} (hρ : LipschitzWith Λ ρ) {p x : X}
    {C r : ℝ} (hp : 0 ≤ ρ p) (hsmall : (Λ : ℝ) * C ≤ 1 / 2) (hx : dist x p ≤ C * ρ p)
    (hxr : ρ x < r) : ρ p < 2 * r := by
  have h1 := hρ.dist_le_mul p x
  rw [Real.dist_eq, dist_comm] at h1
  have h2 : (Λ : ℝ) * dist x p ≤ (Λ : ℝ) * (C * ρ p) := mul_le_mul_of_nonneg_left hx Λ.coe_nonneg
  have h3 : (Λ : ℝ) * C * ρ p ≤ 1 / 2 * ρ p := mul_le_mul_of_nonneg_right hsmall hp
  have h4 : ρ p - ρ x ≤ |ρ p - ρ x| := le_abs_self _
  nlinarith

theorem dist_lt_of_mem_reference_ball {p x y : X} {C R L r : ℝ} (hC : C ≤ 95 / 100 * L)
    (hL : 0 < L) (hR0 : 0 ≤ R) (hR : R < 2 * r) (hr : r * (1000 * L) < 1)
    (hx : dist x p < C * R) (hy : dist y p < C * R) : dist x y < 1 / 250 := by
  have htri := dist_triangle_right x y p
  have h1 : C * R ≤ 95 / 100 * L * R := mul_le_mul_of_nonneg_right hC hR0
  have h2 : L * R < L * (2 * r) := mul_lt_mul_of_pos_left hR hL
  nlinarith

theorem eq_of_supports_meet_small_set {ι : Type*} (S : ι → Set X) (D : Set X) {δ : ℝ}
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, δ ≤ dist x y)
    (hD : ∀ x ∈ D, ∀ y ∈ D, dist x y < δ) {i j : ι} (hi : (S i ∩ D).Nonempty)
    (hj : (S j ∩ D).Nonempty) : i = j := by
  by_contra hij
  obtain ⟨x, hxS, hxD⟩ := hi
  obtain ⟨y, hyS, hyD⟩ := hj
  exact absurd (hD x hxD y hyD) (not_lt.mpr (hsep i j hij x hxS y hyS))

end DifferentialGeometry.Geometry.Collapse.BoundaryCloud
