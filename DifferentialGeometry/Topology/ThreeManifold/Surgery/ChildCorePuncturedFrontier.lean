module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCarrierCoreCapCoverFrontier
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreRetraction
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemCoreRetraction
public import DifferentialGeometry.Topology.Connected.LocallyPathConnected
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreComponentRetraction
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemDeformationRetract

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

universe u



variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem nonempty_puncturedCoreComponent_childCoreComponent (c : ConnectedComponents Q.Carrier) :
    (E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)).Nonempty := by
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (E.childCoreComponent c)
  exact ⟨⟨(x : E.trace.tubes.core), E.trace.tubes.core_subset_puncturedCore x.2⟩,
    E.trace.tubes.mem_puncturedCoreComponent_of_mem_connectedComponents hx⟩



end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
