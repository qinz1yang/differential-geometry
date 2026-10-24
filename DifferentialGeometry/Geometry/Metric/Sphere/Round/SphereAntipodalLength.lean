import Mathlib.Analysis.Normed.Module.Connected
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Intrinsic
import DifferentialGeometry.Geometry.Metric.Sphere.Round.SphereAntipodal

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff _root_.Topology ENNReal RealInnerProductSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

private local instance antipodalSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem sphere2_antipodal_riemannianEDist_lower (p : SpatialNeckSphere) :
    ENNReal.ofReal Real.pi ≤ riemannianEDistOf (I := 𝓡 2)
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p (-p) :=
  DifferentialGeometry.Geometry.roundSphere_antipodal_distance_ge_pi p

theorem sphere2_antipodal_length_lower {γ : ℝ → SpatialNeckSphere} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 1 γ (Icc a b))
    (hanti : γ b = -γ a) :
    ENNReal.ofReal Real.pi ≤ metricPathELength (I := 𝓡 2)
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) γ a b :=
  DifferentialGeometry.Geometry.roundSphere_antipodal_length_ge_pi hab hγ hanti

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
