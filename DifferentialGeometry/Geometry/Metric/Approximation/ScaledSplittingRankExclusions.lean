module

public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneExclusion
public import DifferentialGeometry.Geometry.Metric.Rank.LineExclusion
public import DifferentialGeometry.Geometry.Metric.Approximation.PlanarExclusion
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u v

section Binding

variable {M : Type u} [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}
  {εm : ℝ}

theorem scaledSplittingRank_eq_one_of_line_ball
    (h1 : @SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1))
    (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : M → ℝ)
    (hπ : ∀ x y : M, (ρ p)⁻¹ * dist x p < 6 → (ρ p)⁻¹ * dist y p < 6 →
      |((ρ p)⁻¹ * dist x y - |π x - π y|)| ≤ εm) :
    SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = 1 :=
  scaledSplittingRank_eq_one h1
    (@Rank.not_two_of_line_ball.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p (β 2) εm
      hβ₂ hεm π fun x hx y hy => hπ x y hx hy)
    (@Rank.not_three_of_line_ball.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p (β 3) εm
      hβ₃ hεm π fun x hx y hy => hπ x y hx hy)

theorem scaledSplittingRank_le_one_of_halfplane_boundary {h : ℝ}
    (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) (hεm : εm ≤ 1 / 100)
    (π : M → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x y : M, (ρ p)⁻¹ * dist x p < 6 → (ρ p)⁻¹ * dist y p < 6 →
      |(ρ p)⁻¹ * dist x y - ‖π x - π y‖| ≤ εm)
    (hH : ∀ x : M, (ρ p)⁻¹ * dist x p < 6 → 0 ≤ π x 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20)
    (hp0 : π p 0 = 0) (hp1 : π p 1 = h) :
    SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p ≤ 1 :=
  scaledSplittingRank_le_one
    (@not_hasEuclideanSplitting_ge_two_at_halfplane_boundary.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p (β 2) εm h hβ₂ hεm π
      (fun x hx y hy => hπ x y hx hy) (fun x hx => hH x hx) hh0 hh1 hp0 hp1 2 le_rfl)
    (@not_hasEuclideanSplitting_ge_two_at_halfplane_boundary.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p (β 3) εm h hβ₃ hεm π
      (fun x hx y hy => hπ x y hx hy) (fun x hx => hH x hx) hh0 hh1 hp0 hp1 3 (by norm_num))

theorem scaledSplittingRank_eq_one_of_halfplane_boundary {h : ℝ}
    (h1 : @SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1))
    (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) (hεm : εm ≤ 1 / 100)
    (π : M → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x y : M, (ρ p)⁻¹ * dist x p < 6 → (ρ p)⁻¹ * dist y p < 6 →
      |(ρ p)⁻¹ * dist x y - ‖π x - π y‖| ≤ εm)
    (hH : ∀ x : M, (ρ p)⁻¹ * dist x p < 6 → 0 ≤ π x 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20)
    (hp0 : π p 0 = 0) (hp1 : π p 1 = h) :
    SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = 1 :=
  scaledSplittingRank_eq_one h1
    (@not_hasEuclideanSplitting_ge_two_at_halfplane_boundary.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p (β 2) εm h hβ₂ hεm π
      (fun x hx y hy => hπ x y hx hy) (fun x hx => hH x hx) hh0 hh1 hp0 hp1 2 le_rfl)
    (@not_hasEuclideanSplitting_ge_two_at_halfplane_boundary.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p (β 3) εm h hβ₃ hεm π
      (fun x hx y hy => hπ x y hx hy) (fun x hx => hH x hx) hh0 hh1 hp0 hp1 3 (by norm_num))

theorem scaledSplittingRank_le_two_of_planar_ball
    (hβ₃ : β 3 ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : M → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x y : M, (ρ p)⁻¹ * dist x p < 6 → (ρ p)⁻¹ * dist y p < 6 →
      |(ρ p)⁻¹ * dist x y - ‖π x - π y‖| ≤ εm) :
    SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p ≤ 2 :=
  scaledSplittingRank_le_two
    (@not_three_of_planar_ball.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p (β 3) εm
      hβ₃ hεm π fun x hx y hy => hπ x y hx hy)

theorem scaledSplittingRank_eq_two_of_planar_ball
    (h2 : @SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (hβ₃ : β 3 ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : M → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x y : M, (ρ p)⁻¹ * dist x p < 6 → (ρ p)⁻¹ * dist y p < 6 →
      |(ρ p)⁻¹ * dist x y - ‖π x - π y‖| ≤ εm) :
    SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = 2 :=
  scaledSplittingRank_eq_two h2
    (@not_three_of_planar_ball.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p (β 3) εm
      hβ₃ hεm π fun x hx y hy => hπ x y hx hy)

end Binding

end DifferentialGeometry.Geometry.Metric.Approximation
