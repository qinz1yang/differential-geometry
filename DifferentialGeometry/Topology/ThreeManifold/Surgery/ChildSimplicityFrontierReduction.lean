module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CellAttachmentKernel
public import DifferentialGeometry.Topology.VanKampen.DisjointSimplyConnectedCover
public import DifferentialGeometry.Topology.Connected.LocallyPathConnected
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

public section

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

universe u v



variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem pathConnectedSpace_childCore (c : ConnectedComponents Q.Carrier) :
    PathConnectedSpace (E.ChildCore c) := by
  let _ : LocallyPathConnectedSpace (EuclideanHalfSpace 3) :=
    (EuclideanHalfSpace.convex (n := 3)).locallyPathConnectedSpace
  let _ : ChartedSpace (EuclideanHalfSpace 3) ↥E.trace.tubes.core := E.coreCharts
  let _ : LocallyPathConnectedSpace ↥E.trace.tubes.core :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) ↥E.trace.tubes.core
  exact pathConnectedSpace_componentCarrier_of_locallyPathConnected (E.childCoreComponent c)



end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
