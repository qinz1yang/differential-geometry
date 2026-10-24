import DifferentialGeometry.Geometry.Comparison.CradleEnlargement
import DifferentialGeometry.Geometry.Comparison.HingeOfGerms
import DifferentialGeometry.Geometry.Comparison.EndpointEnlargementThreeFifths

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem endpointHingeComparison_enlarge
    {X : Type*} [MetricSpace X] {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {p : X}
    (hp : endpointHingeComparison κ p (2 * ℓ / 3))
    (hq : ∀ q ∈ ball p ℓ, endpointHingeComparison κ q (2 * ℓ / 3))
    (hjoins : ∀ q ∈ ball p ℓ, ∀ z : X, dist z p + dist z q < ℓ →
      ∃ J : MinimizingHinge p q, J.center = z)
    (hlocal : ∀ z ∈ ball p ℓ,
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω) :
    endpointHingeComparison κ p ℓ := by
  exact endpointHingeComparison_enlarge_three_fifths hκ hℓ
    (hp.mono (by linarith))
    (fun q hqball => (hq q hqball).mono (by linarith)) hjoins hlocal
end DifferentialGeometry.Geometry.Comparison.Toponogov
