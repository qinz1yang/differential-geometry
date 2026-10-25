/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Topology.Subpath
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.MobiusEmbedding
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCutting

set_option autoImplicit false

open Set Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end

end DifferentialGeometry.RicciFlow.LongTime
