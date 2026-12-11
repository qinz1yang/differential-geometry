module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.CoarseGeometry.MetricSpace

structure IsQuasiIsometricEmbedding {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (K C : ℝ) (f : X → Y) : Prop where
  hK : 1 ≤ K
  hC : 0 ≤ C
  upper : ∀ x y, dist (f x) (f y) ≤ K * dist x y + C
  lower : ∀ x y, K⁻¹ * dist x y - C ≤ dist (f x) (f y)

theorem IsQuasiIsometricEmbedding.of_isometry {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (h : ∀ x y, dist (f x) (f y) = dist x y) :
    IsQuasiIsometricEmbedding 1 0 f where
  hK := le_refl 1
  hC := le_refl 0
  upper x y := by rw [h, one_mul, add_zero]
  lower x y := by rw [h, inv_one, one_mul, sub_zero]

theorem isQuasiIsometricEmbedding_id (X : Type*) [PseudoMetricSpace X] :
    IsQuasiIsometricEmbedding 1 0 (id : X → X) :=
  IsQuasiIsometricEmbedding.of_isometry fun _ _ => rfl

theorem IsQuasiIsometricEmbedding.comp {X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {K₁ C₁ K₂ C₂ : ℝ} {Φ₁ : Y → Z}
    {Φ₂ : X → Y} (h₁ : IsQuasiIsometricEmbedding K₁ C₁ Φ₁)
    (h₂ : IsQuasiIsometricEmbedding K₂ C₂ Φ₂) :
    IsQuasiIsometricEmbedding (K₁ * K₂) (K₁ * C₂ + C₁) (Φ₁ ∘ Φ₂) where
  hK := one_le_mul_of_one_le_of_one_le h₁.hK h₂.hK
  hC := add_nonneg (mul_nonneg (zero_le_one.trans h₁.hK) h₂.hC) h₁.hC
  upper x y := by
    calc dist ((Φ₁ ∘ Φ₂) x) ((Φ₁ ∘ Φ₂) y) = dist (Φ₁ (Φ₂ x)) (Φ₁ (Φ₂ y)) := rfl
      _ ≤ K₁ * dist (Φ₂ x) (Φ₂ y) + C₁ := h₁.upper _ _
      _ ≤ K₁ * (K₂ * dist x y + C₂) + C₁ :=
        add_le_add_left (mul_le_mul_of_nonneg_left (h₂.upper x y)
          (zero_le_one.trans h₁.hK)) C₁
      _ = K₁ * K₂ * dist x y + (K₁ * C₂ + C₁) := by ring
  lower x y := by
    have hK₁0 : (0 : ℝ) < K₁ := zero_lt_one.trans_le h₁.hK
    have hinv : K₁⁻¹ ≤ K₁ := (inv_le_one_of_one_le₀ h₁.hK).trans h₁.hK
    calc (K₁ * K₂)⁻¹ * dist x y - (K₁ * C₂ + C₁)
        = K₁⁻¹ * K₂⁻¹ * dist x y - (K₁ * C₂ + C₁) := by rw [mul_inv]
      _ ≤ K₁⁻¹ * K₂⁻¹ * dist x y - (K₁⁻¹ * C₂ + C₁) :=
        sub_le_sub_left
          (add_le_add_left
            (mul_le_mul hinv (le_refl C₂) h₂.hC hK₁0.le) C₁) _
      _ = K₁⁻¹ * (K₂⁻¹ * dist x y - C₂) - C₁ := by ring
      _ ≤ K₁⁻¹ * dist (Φ₂ x) (Φ₂ y) - C₁ :=
        sub_le_sub_right
          (mul_le_mul_of_nonneg_left (h₂.lower x y) (inv_nonneg.mpr hK₁0.le)) C₁
      _ ≤ dist (Φ₁ (Φ₂ x)) (Φ₁ (Φ₂ y)) := h₁.lower _ _

theorem IsQuasiIsometricEmbedding.of_upper_and_coarseInverse {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {Φ : X → Y} {Ψ : Y → X}
    {K C E : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hΦ : ∀ x y, dist (Φ x) (Φ y) ≤ K * dist x y + C)
    (hΨ : ∀ y z, dist (Ψ y) (Ψ z) ≤ K * dist y z + C)
    (hleft : ∀ x, dist (Ψ (Φ x)) x ≤ E) :
    IsQuasiIsometricEmbedding K (C + 2 * E) Φ where
  hK := hK
  hC := add_nonneg hC (by positivity)
  upper x y := (hΦ x y).trans (by linarith)
  lower x y := by
    have hKpos : (0 : ℝ) < K := zero_lt_one.trans_le hK
    have hx : dist x (Ψ (Φ x)) ≤ E := by
      rw [dist_comm]
      exact hleft x
    have hy : dist (Ψ (Φ y)) y ≤ E := hleft y
    have hmid := hΨ (Φ x) (Φ y)
    have hbound : dist x y ≤ K * dist (Φ x) (Φ y) + (C + 2 * E) := by
      linarith [dist_triangle x (Ψ (Φ x)) y,
        dist_triangle (Ψ (Φ x)) (Ψ (Φ y)) y, hx, hy, hmid]
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hKpos.le)
    have hrewrite : K⁻¹ * (K * dist (Φ x) (Φ y) + (C + 2 * E)) =
        dist (Φ x) (Φ y) + K⁻¹ * (C + 2 * E) := by
      field_simp [hKpos.ne']
    have hrewrite' : K⁻¹ * (C + 2 * E) ≤ C + 2 * E := by
      calc K⁻¹ * (C + 2 * E) ≤ 1 * (C + 2 * E) :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hK) (by positivity)
        _ = C + 2 * E := one_mul _
    linarith

end DifferentialGeometry.Topology.CoarseGeometry.MetricSpace
