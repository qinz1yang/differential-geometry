import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.BoundaryAffineOrbit
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.BoundaryAffineRigidity
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.FiniteBoundaryOrbit
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.GromovProduct
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.HorosphereMetric
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.ModelAtlas

set_option autoImplicit false

namespace DifferentialGeometry.Hyperboloid

theorem four_point_log32_HGI2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w x y z : Hyperboloid E) :
    dist w y + dist x z ≤
      max (dist w x + dist y z) (dist w z + dist x y) + Real.log 32 :=
  four_point_inequality w x y z

end DifferentialGeometry.Hyperboloid
