module

public import DifferentialGeometry.Geometry.Hyperbolic.CoordinateIsometries

@[expose] public section

set_option autoImplicit false

noncomputable section
open Complex
open DifferentialGeometry DifferentialGeometry.Geometry

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem eq_zero_of_logPointDeriv_eq_zero {q v : ModelCoordinates}
    (h : logPointDeriv q v = 0) : v 0 = 0 ∧ v 1 = 0 := by
  rw [logPointDeriv_apply] at h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_zero,
    add_zero, zero_re, add_im, mul_im, zero_add, zero_im] at h0 h1
  refine ⟨by simpa using h0, ?_⟩
  have he := Real.exp_pos (q 1)
  have : Real.exp (q 1) * v 1 = 0 := by simpa using h1
  exact (mul_eq_zero.1 this).resolve_left he.ne'

end DifferentialGeometry.Topology.ThreeManifold.Seifert
