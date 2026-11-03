module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Nat.Nth
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteHistory
public import DifferentialGeometry.Topology.ThreeManifold.CutCapDecomposition

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem incidenceConnected_of_finiteSurgeryHistory
    (H : DifferentialGeometry.RicciFlow.Surgery.FiniteSurgeryHistory.{u})
    (i : Fin H.eventCount) (C : ConnectedComponents (H.stage i.castSucc).Carrier) :
    ((H.cutCapTrace.transition i).cutIncidenceGraph C).Connected :=
  DifferentialGeometry.Topology.FiniteCutCapTrace.cutIncidenceGraph_connected H.cutCapTrace i C

theorem componentConnectedSumDecomposition_iff_localReconstruction
    (H : DifferentialGeometry.RicciFlow.Surgery.FiniteSurgeryHistory.{u}) :
    (∀ i : Fin H.eventCount,
        (H.cutCapTrace.transition i).componentConnectedSumDecomposition) ↔
      ∀ i : Fin H.eventCount, (H.cutCapTrace.transition i).localReconstruction :=
  H.cutCapTrace.componentConnectedSumDecomposition_iff_localReconstruction

theorem finiteConnectedSum_orientedDiffeomorph_of_forall₂
    (L K : List (DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3))
    (h : List.Forall₂ (fun
        (M N : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3) =>
      Nonempty (DifferentialGeometry.Topology.ClosedOrientedManifold.OrientedDiffeomorph
        M.toClosedOrientedManifold N.toClosedOrientedManifold)) L K) :
    Nonempty (DifferentialGeometry.Topology.ClosedOrientedManifold.OrientedDiffeomorph
      (DifferentialGeometry.Topology.finiteConnectedSum L).toClosedOrientedManifold
      (DifferentialGeometry.Topology.finiteConnectedSum K).toClosedOrientedManifold) :=
  DifferentialGeometry.Topology.finiteConnectedSum_congr_of_connectedSumLaws
    DifferentialGeometry.Topology.connectedSumLaws_holds h

end DifferentialGeometry.RicciFlow.Surgery.Topology
