module

public import DifferentialGeometry.Geometry.Metric.Approximation.ThinHalfPlaneRank

public import DifferentialGeometry.Geometry.Collapse.MetricRank.ApproxRankWiring
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottRelaxation
public import DifferentialGeometry.Geometry.Metric.Approximation.ThinProductSplitting
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneNested

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u w

local notation "HP" => {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}
local notation "HR" => {t : ℝ // 0 ≤ t}

section Splitting

variable {X : Type u} [MetricSpace X] {p : X} {δ β : ℝ} {Z : Type w} [MetricSpace Z] {z : Z}

end Splitting

section RankLevel

variable {M : Type u} [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}
  {Z : Type w} [MetricSpace Z] {z : Z} {δ D : ℝ}

theorem scaledSplittingRank_eq_one_of_thin_halfplane_only_of_hundredth {h : ℝ} {a : HP}
    (f : @KleinerLottApprox M (WithLp 2 (HP × Z)) (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p
      (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₁ : 1 / 50 ≤ β 1) (hβ₁1 : β 1 < 1) (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20) (ha0 : a.1 0 = 0) (ha1 : a.1 1 = h) :
    scaledSplittingRank.{u, w} ρ hρ β p = 1 := by
  have hD : 0 ≤ D := le_trans dist_nonneg (hZ z z)
  have h2δ : 2 * δ ≤ β 1 := by linarith only [hε, hD, hβ₁]
  exact scaledSplittingRank_eq_one_of_thin_halfplane_only f hZ hε h2δ hβ₁1 hβ₂ hβ₃
    hh0 hh1 ha0 ha1

end RankLevel

end DifferentialGeometry.MetricGeometry
