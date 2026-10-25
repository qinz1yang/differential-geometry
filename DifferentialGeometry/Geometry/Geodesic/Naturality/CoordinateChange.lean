import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.ODE.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import DifferentialGeometry.Analysis.ODE.SprayNaturality

set_option autoImplicit false

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end DifferentialGeometry.Geometry.Connection
