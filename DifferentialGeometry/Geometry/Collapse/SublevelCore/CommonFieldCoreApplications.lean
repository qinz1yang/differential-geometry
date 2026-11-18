module

public import DifferentialGeometry.Topology.Morse.RegularLevel.OutwardFieldIsotopy

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem mvfderiv_real_sub_const (c x v : ℝ) :
    mvfderiv (I := 𝓘(ℝ, ℝ)) (fun y : ℝ => y - c) x v = v := by
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, fderiv_sub_const, fderiv_fun_id]
  rfl

end DifferentialGeometry.Geometry.Collapse
