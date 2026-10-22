import DifferentialGeometry.Geometry.Collapse.MetricRank.ApproxRankWiring
import DifferentialGeometry.Geometry.Collapse.MetricRank.SplittingOfThinProduct

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u w

section RankLevel

variable {M : Type u} [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}
  {Z : Type w} [MetricSpace Z] {z : Z} {δ D : ℝ}

theorem scaledSplittingRank_eq_one_of_thin_line_only_SMR {a : ℝ}
    (f : @KleinerLottApprox M (WithLp 2 (ℝ × Z)) (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p
      (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₁ : 2 * δ ≤ β 1) (hβ₁1 : β 1 < 1) (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) :
    scaledSplittingRank.{u, w} ρ hρ β p = 1 :=
  scaledSplittingRank_eq_one_of_thin_line_SMR f hZ hε
    (@exists_splitting_of_thin_product_line_SMR M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p δ
      (β 1) Z _ z a f hβ₁ hβ₁1) hβ₂ hβ₃

theorem scaledSplittingRank_eq_two_of_thin_plane_only_SMR {a : EuclideanSpace ℝ (Fin 2)}
    (f : @KleinerLottApprox M (WithLp 2 (EuclideanSpace ℝ (Fin 2) × Z))
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₂ : 2 * δ ≤ β 2) (hβ₂1 : β 2 < 1) (hβ₃ : β 3 ≤ 3 / 20) :
    scaledSplittingRank.{u, w} ρ hρ β p = 2 :=
  scaledSplittingRank_eq_two_of_thin_plane_SMR f hZ hε
    (@exists_splitting_of_thin_product_plane_SMR M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p δ
      (β 2) Z _ z a f hβ₂ hβ₂1) hβ₃

theorem two_mul_le_of_thin_SMR (hD : 0 ≤ D) (hε : δ + D ≤ 1 / 100) {b : ℝ} (hb : 1 / 50 ≤ b) :
    2 * δ ≤ b := by
  linarith

theorem scaledSplittingRank_eq_one_of_thin_line_only_of_hundredth_SMR {a : ℝ}
    (f : @KleinerLottApprox M (WithLp 2 (ℝ × Z)) (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p
      (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₁ : 1 / 50 ≤ β 1) (hβ₁1 : β 1 < 1) (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) :
    scaledSplittingRank.{u, w} ρ hρ β p = 1 :=
  scaledSplittingRank_eq_one_of_thin_line_only_SMR f hZ hε
    (two_mul_le_of_thin_SMR (le_trans dist_nonneg (hZ z z)) hε hβ₁) hβ₁1 hβ₂ hβ₃

theorem scaledSplittingRank_eq_two_of_thin_plane_only_of_hundredth_SMR
    {a : EuclideanSpace ℝ (Fin 2)}
    (f : @KleinerLottApprox M (WithLp 2 (EuclideanSpace ℝ (Fin 2) × Z))
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₂ : 1 / 50 ≤ β 2) (hβ₂1 : β 2 < 1) (hβ₃ : β 3 ≤ 3 / 20) :
    scaledSplittingRank.{u, w} ρ hρ β p = 2 :=
  scaledSplittingRank_eq_two_of_thin_plane_only_SMR f hZ hε
    (two_mul_le_of_thin_SMR (le_trans dist_nonneg (hZ z z)) hε hβ₂) hβ₂1 hβ₃

end RankLevel

end DifferentialGeometry.MetricGeometry
