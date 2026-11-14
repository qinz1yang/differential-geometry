module

public import Mathlib.Basic.Real.Basic

@[expose] public section



set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {M : Type*}

def traceFreeRicciNormSqAtOf (scalar ricciNormSq : Real) : Real :=
  ricciNormSq - scalar ^ 2 / 3

def traceFreeRicciNormSqOf
    (scalar ricciNormSq : Real -> M -> Real) (t : Real) (x : M) : Real :=
  traceFreeRicciNormSqAtOf (scalar t x) (ricciNormSq t x)

end DifferentialGeometry.Geometry.Curvature.DimensionThree
