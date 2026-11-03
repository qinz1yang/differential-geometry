/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceLink

@[expose] public section

set_option autoImplicit false

open Set Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end

end DifferentialGeometry.RicciFlow.LongTime
