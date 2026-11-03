module

public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Topology.Manifold.Isotopy

def graphMap {N M : Type*} (F : ℝ × N → M) : ℝ × N → ℝ × M := fun p => (p.1, F p)

@[simp] theorem graphMap_apply {N M : Type*} (F : ℝ × N → M) (p : ℝ × N) :
    graphMap F p = (p.1, F p) := rfl

end DifferentialGeometry.Topology.Manifold.Isotopy
