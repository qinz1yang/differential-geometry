module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import DifferentialGeometry.Analysis.Calculus.Derivative.LeftEndpoint

@[expose] public section

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem derivWithin_inter_Iic_eq_of_differentiableWithinAt {f : ℝ → F} {J : Set ℝ} {t : ℝ}
    (hf : DifferentiableWithinAt ℝ f J t) (h : UniqueDiffWithinAt ℝ (J ∩ Iic t) t) :
    derivWithin f (J ∩ Iic t) t = derivWithin f J t :=
  (hf.hasDerivWithinAt.mono inter_subset_left).derivWithin h

end DifferentialGeometry.Analysis
