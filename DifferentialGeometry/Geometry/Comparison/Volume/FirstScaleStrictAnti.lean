module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.FirstScaleEverywhere

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem firstVolumeScale_strictAntiOn_everywhere (p : W.Carrier) :
    StrictAntiOn (firstVolumeScale g p) (Ioo 0 (Riemannian.euclideanThreeUnitBallVolume / 4)) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  obtain ⟨hr₁, he₁, -⟩ := firstVolumeScale_spec_everywhere W g p hw₁.1 hw₁.2
  obtain ⟨-, he₂, hb₂⟩ := firstVolumeScale_spec_everywhere W g p hw₂.1 hw₂.2
  have hcube := mul_lt_mul_of_pos_right hlt (pow_pos hr₁ 3)
  rcases lt_or_ge (firstVolumeScale g p w₂) (firstVolumeScale g p w₁) with hgoal | hle
  · exact hgoal
  · rcases hle.eq_or_lt with heq | hgt
    · rw [← heq, he₁] at he₂
      exact absurd he₂ hcube.ne
    · have hh := hb₂ (firstVolumeScale g p w₁) hr₁ hgt
      rw [he₁] at hh
      exact absurd hh (not_lt_of_ge hcube.le)

theorem firstVolumeScale_ballVolume_eq_and_strictAntiOn (p : W.Carrier) :
    (∀ w : ℝ, 0 < w → w < Riemannian.euclideanThreeUnitBallVolume / 4 →
      0 < firstVolumeScale g p w ∧
        (ballVolume g p (firstVolumeScale g p w)).toReal = w * firstVolumeScale g p w ^ 3 ∧
        ∀ r : ℝ, 0 < r → r < firstVolumeScale g p w → w * r ^ 3 < (ballVolume g p r).toReal) ∧
      ∀ w₁ w₂ : ℝ, 0 < w₁ → w₁ < w₂ → w₂ < Riemannian.euclideanThreeUnitBallVolume / 4 →
        firstVolumeScale g p w₂ < firstVolumeScale g p w₁ := by
  exact ⟨fun w hw hwc => firstVolumeScale_spec_everywhere W g p hw hwc,
    fun w₁ w₂ hw₁ h₁₂ hw₂ =>
      firstVolumeScale_strictAntiOn_everywhere W g p ⟨hw₁, h₁₂.trans hw₂⟩ ⟨hw₁.trans h₁₂, hw₂⟩ h₁₂⟩

theorem firstVolumeScale_lt_modified_everywhere (p : W.Carrier) {Λ w : ℝ} (hΛ : 0 < Λ)
    (hw : 0 < w) (hwc : w < Riemannian.euclideanThreeUnitBallVolume / 4) :
    firstVolumeScale g p w < firstVolumeScale g p (w / (2 * (1 + 2 / Λ) ^ 3)) := by
  have hS : 1 < 1 + 2 / Λ := lt_add_of_pos_right 1 (div_pos two_pos hΛ)
  have hden : 1 < 2 * (1 + 2 / Λ) ^ 3 := by
    have hx3 : 1 < (1 + 2 / Λ) ^ 3 := one_lt_pow₀ hS (by decide)
    exact lt_trans one_lt_two
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hx3 two_pos)
  have hw' : 0 < w / (2 * (1 + 2 / Λ) ^ 3) := div_pos hw (lt_trans zero_lt_one hden)
  have hlt : w / (2 * (1 + 2 / Λ) ^ 3) < w := div_lt_self hw hden
  exact (firstVolumeScale_ballVolume_eq_and_strictAntiOn W g p).2 _ _ hw' hlt hwc

end DifferentialGeometry.Geometry.Collapse
