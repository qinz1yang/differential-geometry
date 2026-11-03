/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PseudoCellSplitting
public import DifferentialGeometry.Topology.PiecewiseLinear.Compact

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem moise331OnTube : PLTubeApproximationExtension :=
  moise331OnTube_of_moise323_of_moise324_of_moise264Orientable moise323 moise324
    moise264Orientable

theorem moise331 : PLGraphEmbeddingApproximation :=
  PLTubeApproximationExtension.toGraphApproximation moise331OnTube

theorem moise341 : PLBallEmbeddingApproximation :=
  moise341_of_onNeighborhood moise331OnTube

end DifferentialGeometry.Topology.PiecewiseLinear
