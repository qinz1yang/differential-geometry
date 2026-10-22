import DifferentialGeometry.Tensor.LinearAlgebra.ComplexDeterminant

set_option autoImplicit false

namespace LinearMap

theorem det_complex (A : ℂ →ₗ[ℝ] ℂ) :
    A.det = (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im :=
  DifferentialGeometry.Geometry.complex_linearMap_det A

end LinearMap
