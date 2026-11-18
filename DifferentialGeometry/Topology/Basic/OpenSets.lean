module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace DifferentialGeometry.Topology

theorem isOpen_setOf_norm_lt :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) × Circle | ‖p.1‖ < 1} :=
  isOpen_lt (continuous_norm.comp continuous_fst) continuous_const

end DifferentialGeometry.Topology
