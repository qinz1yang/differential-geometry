module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped ContDiff Topology BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Topology.FiberBundle.BallTrivialization

section Ball

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def normedBallOpens (r : ℝ) : TopologicalSpace.Opens F := ⟨ball 0 r, isOpen_ball⟩

@[expose] def normedBallInner (r R : ℝ) : TopologicalSpace.Opens (normedBallOpens (F := F) r) :=
  ⟨Subtype.val ⁻¹' ball 0 R, isOpen_ball.preimage continuous_subtype_val⟩

end Ball

end DifferentialGeometry.Topology.FiberBundle.BallTrivialization
