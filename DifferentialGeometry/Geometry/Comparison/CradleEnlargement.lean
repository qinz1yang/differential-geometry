import DifferentialGeometry.Geometry.Comparison.CradleIteration
import DifferentialGeometry.Geometry.Comparison.GeometricCradleStep
import DifferentialGeometry.Geometry.Comparison.CradleEnlargementThreeFifths

set_option autoImplicit false

open Set

namespace Metric.MinimizingHinge

open DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X] {p q : X}

theorem modelSide_ge_dist_of_small_hinges (H : MinimizingHinge p q)
    {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ)
    (hp : endpointHingeComparison κ p (2 * ℓ / 3))
    (hq : endpointHingeComparison κ q (2 * ℓ / 3))
    (hjoins : ∀ z : X, dist z p + dist z q < ℓ →
      ∃ J : MinimizingHinge p q, J.center = z)
    (hlocal : ∀ z : X, dist z p + dist z q < ℓ →
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω)
    (hsum : dist H.center p + dist H.center q < ℓ) : dist p q ≤ H.modelSide κ := by
  exact H.modelSide_ge_dist_of_small_hinges_three_fifths hκ hℓ
    (hp.mono (by linarith)) (hq.mono (by linarith)) hjoins hlocal hsum
end Metric.MinimizingHinge

namespace Metric.MinimizingHinge

open DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X] {p q : X}

theorem comparisonAngle_le_of_small_hinges (H : MinimizingHinge p q)
    {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ)
    (hp : endpointHingeComparison κ p (2 * ℓ / 3))
    (hq : endpointHingeComparison κ q (2 * ℓ / 3))
    (hjoins : ∀ z : X, dist z p + dist z q < ℓ →
      ∃ J : MinimizingHinge p q, J.center = z)
    (hlocal : ∀ z : X, dist z p + dist z q < ℓ →
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω)
    (ha : 0 < dist H.center p) (hb : 0 < dist H.center q)
    (hsum : dist H.center p + dist H.center q < ℓ) :
    comparisonAngleNegCurvature κ (dist H.center p) (dist H.center q) (dist p q) ≤
      H.germAngle κ :=
  (H.comparisonAngle_le_iff_dist_le_modelSide hκ ha hb).mpr
    (H.modelSide_ge_dist_of_small_hinges hκ hℓ hp hq hjoins hlocal hsum)

end Metric.MinimizingHinge
