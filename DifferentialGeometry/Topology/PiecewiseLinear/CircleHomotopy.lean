/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.FundamentalGroup.Circle
import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnected
import DifferentialGeometry.Topology.PiecewiseLinear.CircleParametrization

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.not_simplyConnectedSpace_one {J : Set E} (hJ : IsPLSphere 1 J) :
    ¬ SimplyConnectedSpace J := by
  obtain ⟨e⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  exact not_simplyConnectedSpace_of_homeomorph_circle
    (e.symm.trans (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero))

end DifferentialGeometry.Topology.PiecewiseLinear
