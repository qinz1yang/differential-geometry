module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v

variable {M : Type u} [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}

theorem scaledSplittingRank_eq_one
    (h1 : @HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1))
    (not_two : ¬ @HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (not_three : ¬ @HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    scaledSplittingRank.{u, v} ρ hρ β p = 1 := by
  refine scaledSplittingRank_eq_iff.{u, v}.mpr ⟨by norm_num, fun _ => h1, fun j hj hj3 => ?_⟩
  obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
  · exact not_two
  · exact not_three

theorem scaledSplittingRank_le_one
    (not_two : ¬ @HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (not_three : ¬ @HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    scaledSplittingRank.{u, v} ρ hρ β p ≤ 1 := by
  have hle := scaledSplittingRank_le.{u, v} ρ hρ β p
  have hk := (scaledSplittingRank_eq_iff.{u, v} (ρ := ρ) (hρ := hρ) (β := β) (p := p)
    (k := scaledSplittingRank.{u, v} ρ hρ β p)).mp rfl
  by_contra hgt
  obtain h2 | h3 : scaledSplittingRank.{u, v} ρ hρ β p = 2 ∨
      scaledSplittingRank.{u, v} ρ hρ β p = 3 := by omega
  · have hs := hk.2.1 (by omega)
    rw [h2] at hs
    exact not_two hs
  · have hs := hk.2.1 (by omega)
    rw [h3] at hs
    exact not_three hs

theorem scaledSplittingRank_eq_two
    (h2 : @HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (not_three : ¬ @HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    scaledSplittingRank.{u, v} ρ hρ β p = 2 := by
  refine scaledSplittingRank_eq_iff.{u, v}.mpr ⟨by norm_num, fun _ => h2, fun j hj hj3 => ?_⟩
  obtain rfl : j = 3 := by omega
  exact not_three

theorem scaledSplittingRank_le_two
    (not_three : ¬ @HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    scaledSplittingRank.{u, v} ρ hρ β p ≤ 2 := by
  have hle := scaledSplittingRank_le.{u, v} ρ hρ β p
  have hk := (scaledSplittingRank_eq_iff.{u, v} (ρ := ρ) (hρ := hρ) (β := β) (p := p)
    (k := scaledSplittingRank.{u, v} ρ hρ β p)).mp rfl
  by_contra hgt
  have h3 : scaledSplittingRank.{u, v} ρ hρ β p = 3 := by omega
  have hs := hk.2.1 (by omega)
  rw [h3] at hs
  exact not_three hs

end DifferentialGeometry.MetricGeometry
