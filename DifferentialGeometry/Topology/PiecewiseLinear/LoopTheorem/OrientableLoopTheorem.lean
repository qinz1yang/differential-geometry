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

theorem moise252 : OrientableLoopTheorem :=
  moise252_of_lemmaTwoOrientable
    (lemmaTwoBufferedOrientableStatement_of_generalPosition_of_descentStepOrientable
      generalPositionInDoubleBuffered descentStepOrientableStatement)

theorem moise264Orientable : orientableLoopTheorem :=
  moise264_orientable moise252

end DifferentialGeometry.Topology.PiecewiseLinear
