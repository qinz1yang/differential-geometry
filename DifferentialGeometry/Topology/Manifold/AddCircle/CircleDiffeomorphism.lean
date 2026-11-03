module

public import DifferentialGeometry.Topology.Manifold.AddCircle.Circle

@[expose] public section

set_option autoImplicit false

open scoped ContDiff Manifold

namespace AddCircle

@[simp] theorem diffeomorphCircle_apply_coe (t : ℝ) :
    diffeomorphCircle (t : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * t) := by
  change homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ)) = _
  rw [homeomorphCircle_apply, toCircle_apply_mk]
  congr 1
  ring

@[simp] theorem diffeomorphCircle_symm_apply_exp (t : ℝ) :
    diffeomorphCircle.symm (Circle.exp (2 * Real.pi * t)) = (t : AddCircle (1 : ℝ)) := by
  rw [← diffeomorphCircle_apply_coe]
  exact diffeomorphCircle.symm_apply_apply _

end AddCircle
