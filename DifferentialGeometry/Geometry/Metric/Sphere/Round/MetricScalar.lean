module

public import DifferentialGeometry.Geometry.Metric.Sphere.Round.ConstCurvature
public import DifferentialGeometry.Geometry.Metric.Product.ScalarCurvature
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

public section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace Manifold Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Curvature

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
local notation "sphereMetric" => roundMetric (E := SphereAmbient) (n := 2)

theorem roundSphereTwo_metricScalarAt (x : SphereTwo) :
    metricScalarAt (I := 𝓡 2) sphereMetric x = 2 := by
  classical
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) x) = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
    simp
  have hb := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
    (I := 𝓡 2) sphereMetric x
  rw [hdim] at hb
  obtain ⟨b, hb⟩ := hb
  rw [Metric.metricScalarAt_eq_sum_sum_metricRm04At_of_orthonormal sphereMetric b hb]
  change (∑ i : Fin 2, ∑ j : Fin 2,
    metricRm04StandardAt (I := 𝓡 2) sphereMetric x (b j) (b i) (b i) (b j)) = 2
  simp_rw [roundMetric_sec_value, hb]
  norm_num [Fin.sum_univ_two]

end DifferentialGeometry.Geometry
