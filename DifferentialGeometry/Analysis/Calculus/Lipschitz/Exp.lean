import DifferentialGeometry.Analysis.Calculus.LocallyLipschitzExponentialProduct

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

namespace LocallyLipschitzOn

variable {X : Type*} [PseudoEMetricSpace X] {s : Set X} {a b : X → ℝ}

theorem mul_exp_neg (ha : LocallyLipschitzOn s a) (hb : LocallyLipschitzOn s b) :
    LocallyLipschitzOn s (fun x => a x * Real.exp (-b x)) :=
  locallyLipschitzOn_mul_exp_neg ha hb

end LocallyLipschitzOn

end DifferentialGeometry.Analysis
