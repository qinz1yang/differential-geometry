module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottRelaxation
public import DifferentialGeometry.Geometry.Metric.Approximation.ThinProductSplitting
public import DifferentialGeometry.Geometry.Metric.L2Product

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v w

section Splitting

variable {X : Type u} [MetricSpace X] {p : X} {δ β : ℝ} {Z : Type v} [MetricSpace Z] {z : Z}

theorem exists_splitting_of_thin_product (k : ℕ) {a : EuclideanSpace ℝ (Fin k)}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, v} p k β :=
  exists_splitting_of_product k (IsometryEquiv.subRight a) (by simp) f hβ hβ1

theorem exists_splitting_of_thin_product_line {a : ℝ}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, v} p 1 β :=
  exists_splitting_of_product 1
    ((IsometryEquiv.subRight a).trans realEuclideanOneIso) (by simp [realEuclideanOneIso])
    f hβ hβ1

theorem exists_splitting_of_thin_product_plane {a : EuclideanSpace ℝ (Fin 2)}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, v} p 2 β :=
  exists_splitting_of_thin_product 2 f hβ hβ1

end Splitting

end DifferentialGeometry.MetricGeometry
