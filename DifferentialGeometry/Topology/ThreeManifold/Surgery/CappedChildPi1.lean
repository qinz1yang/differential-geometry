module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.CappingCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Geometry.Manifold.OrientedThreeStage.Components
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds
public import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ContinuousMap

namespace DifferentialGeometry

namespace Topology

universe u v

end Topology

end DifferentialGeometry

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

def cappedChildHomotopyEquivalentCore (c : ConnectedComponents Q.Carrier) : Prop :=
  Nonempty (E.ChildCore c ≃ₕ Q.Carrier)

theorem childCore_simplyConnected_of_cappedChildHomotopyEquivalentCore
    (c : ConnectedComponents Q.Carrier)
    (hcap : cappedChildHomotopyEquivalentCore E c)
    [SimplyConnectedSpace Q.Carrier] :
    SimplyConnectedSpace (E.ChildCore c) :=
  ContinuousMap.HomotopyEquiv.simplyConnectedSpace hcap.some

end SmoothCutCapTransition

end DifferentialGeometry.RicciFlow.Surgery.Topology
