module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildParentReduction
public import Mathlib.Topology.Homotopy.Equiv
public import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnectedComponents
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCarrierCollaredStarCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.StandardNeckCutCapInstance

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem not_simplyConnectedSpace_childCarrier_of_capRange_eq_univ
    {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (E : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)
    (c : ConnectedComponents Q.Carrier) {b₁ b₂ : E.ChildCapBoundary c} (hne : b₁ ≠ b₂)
    (huniv : (⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) = Set.univ) :
    ¬ SimplyConnectedSpace (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.ChildCarrier c) := by
  intro hsc
  have hiff : SimplyConnectedSpace ↥(univ : Set (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.ChildCarrier c)) ↔
      SimplyConnectedSpace (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.ChildCarrier c) :=
    (Homeomorph.Set.univ (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.ChildCarrier c)).toHomotopyEquiv.simplyConnectedSpace_iff
  exact E.not_simplyConnectedSpace_of_capRange_subset_of_two_caps c hne
    (W := Set.univ) (subset_univ _) (subset_univ _) (by rw [huniv])
    (hiff.mpr hsc)

end DifferentialGeometry.RicciFlow.Surgery.Topology
