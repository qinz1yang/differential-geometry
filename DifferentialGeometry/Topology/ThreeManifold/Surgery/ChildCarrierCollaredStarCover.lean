module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCarrierCoreCapCoverFrontier
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.CappingCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Components
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedStarCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreDescendants
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreComponentRetraction
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemDeformationRetract

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff ContinuousMap

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

universe u



variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem disjoint_range_childCap {c : ConnectedComponents Q.Carrier}
    {b₁ b₂ : E.ChildCapBoundary c} (hne : b₁ ≠ b₂) :
    Disjoint (Set.range (E.childCap c b₁)) (Set.range (E.childCap c b₂)) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
  obtain ⟨z₁, rfl⟩ := hx₁
  obtain ⟨z₂, hz⟩ := hx₂
  have hne' : b₁.1 ≠ b₂.1 := fun h => hne (Subtype.ext h)
  have hpres : E.trace.presentation (E.trace.capping.cap b₂.1 z₂) =
      E.trace.presentation (E.trace.capping.cap b₁.1 z₁) := by
    rw [E.childCapFun_eq c b₁ z₁, E.childCapFun_eq c b₂ z₂]
    exact congrArg Sum.inl (congrArg Subtype.val hz)
  have hcap : E.trace.capping.cap b₂.1 z₂ = E.trace.capping.cap b₁.1 z₁ :=
    E.trace.presentation.injective hpres
  exact Set.disjoint_left.mp (E.trace.capping.cap_disjoint hne')
    (Set.mem_range_self z₁) ⟨z₂, hcap⟩

namespace ChildCarrierCollaredStarCover

end ChildCarrierCollaredStarCover

theorem simplyConnectedSpace_puncturedCoreComponent_iff_childCore
    (c : ConnectedComponents Q.Carrier) :
    SimplyConnectedSpace ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) ↔
      SimplyConnectedSpace (E.ChildCore c) :=
  E.trace.tubes.simplyConnectedSpace_puncturedCoreComponent_iff_coreComponent
    (fun a => E.tube_smooth a) (E.childCoreComponent c)



end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
