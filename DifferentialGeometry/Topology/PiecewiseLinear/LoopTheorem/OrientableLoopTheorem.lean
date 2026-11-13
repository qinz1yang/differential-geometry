/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ExtendedLoopTheoremOrientable
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPositionInDouble
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.OrientableDoubleCoverReduction
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.DescentStepOrientable

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem orientable_loop_theorem : OrientableLoopTheorem :=
  orientable_loop_theorem_of_lemma_two_orientable
    (lemmaTwoBufferedOrientableStatement_of_generalPosition_of_descentStepOrientable
      generalPositionInDoubleBuffered descentStepOrientableStatement)

theorem orientable_loop_theorem_unbuffered : orientableLoopTheorem :=
  orientable_loop_theorem_unbuffered_of_orientable_loop_theorem orientable_loop_theorem

end DifferentialGeometry.Topology.PiecewiseLinear
