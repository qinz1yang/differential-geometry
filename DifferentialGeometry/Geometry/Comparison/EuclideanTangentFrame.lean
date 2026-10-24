import DifferentialGeometry.Geometry.Comparison.OriginalFactorGeometry
import DifferentialGeometry.Geometry.Comparison.OrthogonalLineSplitting
import DifferentialGeometry.Geometry.Metric.ConeAntipodalLine
import DifferentialGeometry.Geometry.Metric.TangentCone
import DifferentialGeometry.Geometry.Comparison.TangentCone

set_option autoImplicit false

open Set Metric Filter Topology
open scoped NNReal
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_pointed_euclidean_tangent_of_orthogonal_frame
    {X : Type*} [MetricSpace X] (q : X) [HasAnglesAt q] [ProperSpace (TangentCone q)]
    {m : ℕ} (hcomp : fourPointComparison 0 (univ : Set (TangentCone q)))
    (hsegments : ∀ x y : TangentCone q, ∃ f : unitInterval → TangentCone q,
      Continuous f ∧ f 0 = x ∧ f 1 = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    (hdim : dimH (univ : Set (TangentCone q)) ≤ m)
    (v : (Fin m × Bool) → SpaceOfDirections q)
    (hopposite : ∀ i, dist (v (i, true)) (v (i, false)) = Real.pi)
    (horthogonal : ∀ i j, i ≠ j → dist (v (i, true)) (v (j, true)) = Real.pi / 2) :
    ∃ e : TangentCone q ≃ᵢ EuclideanSpace ℝ (Fin m), e EuclideanCone.tip = 0 := by
  exact isometryEquiv_euclideanSpace_of_orthogonal_frame
    (Y := SpaceOfDirections q) inferInstance hcomp hsegments hdim v hopposite horthogonal

end DifferentialGeometry.Geometry.Comparison.Toponogov
