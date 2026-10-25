import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.TransitionBounds
import DifferentialGeometry.Analysis.Calculus.MapConvergence.AlmostIsometry

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section FiniteDimensional

variable [FiniteDimensional ℝ E] [CompleteSpace E]

end FiniteDimensional

end DifferentialGeometry.CheegerGromovCompactness
