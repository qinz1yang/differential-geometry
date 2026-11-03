/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPositionInDouble
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.OrientableDoubleCoverReduction
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.DescentStepOrientable

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem moise304 : SphericalShellContainsSeparatingPLSphere :=
  moise304_of_generalPositionBuffered_of_descentStepOrientable generalPositionInDoubleBuffered
    descentStepOrientableStatement

theorem moise305Tame : BicollaredNestedCellsContainPLBall :=
  moise305_tame_of_moise304 moise304

end DifferentialGeometry.Topology.PiecewiseLinear
