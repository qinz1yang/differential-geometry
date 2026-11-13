module

public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SectionalScalarBound
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

theorem roundTwoSphereShrinkerMetric_sectionalBoundedBelow_zero :
    SectionalBoundedBelow (I := 𝓡 2) roundTwoSphereShrinkerMetric 0 :=
  (sectionalBoundedBelow_iff_two_mul_le_scalar_of_finrank_eq_two finrank_euclideanSpace_fin).2
    fun x => by rw [roundTwoSphereShrinkerMetric_scalarCurvature x]; norm_num

end DifferentialGeometry.Geometry.Curvature
