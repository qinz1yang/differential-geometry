import DifferentialGeometry.Geometry.Metric.Approximation.Bilipschitz
import DifferentialGeometry.Geometry.Metric.Approximation.RealSplitting
import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v

theorem hasEuclideanSplitting_one_of_bilipschitz_product {X : Type u} [MetricSpace X]
    {Y : Type v} [MetricSpace Y] {p : X} {y₀ : Y} {β a : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) (herr : 2 * a * (β⁻¹ + β) < β / 4)
    (F : X → WithLp 2 (ℝ × Y)) (hbase : F p = WithLp.toLp 2 (0, y₀))
    (hdist : ∀ x x', dist x p ≤ β⁻¹ + β → dist x' p ≤ β⁻¹ + β →
      (1 - a) * dist x x' ≤ dist (F x) (F x') ∧ dist (F x) (F x') ≤ (1 + a) * dist x x')
    (hcov : ∀ y, dist y (WithLp.toLp 2 ((0 : ℝ), y₀)) ≤ β⁻¹ + β - β / 4 →
      ∃ x, dist x p ≤ β⁻¹ + β ∧ dist y (F x) < β / 4) :
    HasEuclideanSplitting.{u, v} p 1 β := by
  have hε : 0 < β / 4 := by positivity
  have hεR : β / 4 < β⁻¹ + β := by
    have := inv_pos.mpr hβ
    linarith
  let f : PointedBallApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) (β⁻¹ + β) (β / 4) :=
    PointedBallApprox.ofBilipschitz ⟨ha, ha1⟩ hε hεR herr (fun x => F x.val) hbase
      (fun x x' => hdist x.val x'.val x.property x'.property)
      (fun y hy => by
        obtain ⟨x, hx, hxy⟩ := hcov y hy
        exact ⟨⟨x, hx⟩, hxy⟩)
  exact hasEuclideanSplitting_one_iff.mpr
    ⟨Y, inferInstance, y₀, ⟨f.toKleinerLott hβ hβ1⟩⟩

end DifferentialGeometry.MetricGeometry
