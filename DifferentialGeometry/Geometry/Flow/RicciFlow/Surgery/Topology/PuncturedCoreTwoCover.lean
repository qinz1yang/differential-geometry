module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.PuncturedCoreTwoCover
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import Mathlib.Topology.Connected.Clopen
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreRetraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MiddleSphereSliceEmbedding
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemCoreRetraction
public import DifferentialGeometry.Topology.VanKampen.TwoCoverChain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace DifferentialGeometry.Topology.ThreeManifold
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace TubeSystem
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type u} [TopologicalSpace M] (T : TubeSystem M)

section Alignment

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] (T : TubeSystem M)

end Alignment

section CutChain

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] (T : TubeSystem M)

structure PuncturedCoreCutChain (c : ConnectedComponents ↥T.core) where
  n : ℕ
  W : ℕ → Set ↥T.puncturedCore
  L : ℕ → Set ↥T.puncturedCore
  R : ℕ → Set ↥T.puncturedCore
  isOpen_L : ∀ k, IsOpen (L k)
  isOpen_R : ∀ k, IsOpen (R k)
  cover : ∀ k, W k ⊆ L k ∪ R k
  next : ∀ k, W (k + 1) = W k ∩ L k ∨ W (k + 1) = W k ∩ R k
  simplyConnected_overlap : ∀ k, SimplyConnectedSpace ↥(W k ∩ (L k ∩ R k))
  pathConnected_left : ∀ k, PathConnectedSpace ↥(W k ∩ L k)
  pathConnected_right : ∀ k, PathConnectedSpace ↥(W k ∩ R k)
  terminal : W n = T.puncturedCoreComponent c

omit [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCoreComponent_of_cutChain
    {c : ConnectedComponents ↥T.core} (d : PuncturedCoreCutChain T c)
    (hbase : SimplyConnectedSpace ↥(d.W 0)) :
    SimplyConnectedSpace ↥(T.puncturedCoreComponent c) := by
  rw [← d.terminal]
  exact DifferentialGeometry.Topology.VanKampen.simplyConnectedSpace_of_twoCover_chain
    d.W d.L d.R d.isOpen_L d.isOpen_R d.cover d.next hbase
    d.simplyConnected_overlap d.pathConnected_left d.pathConnected_right d.n

end CutChain

end TubeSystem

namespace Surgery.SmoothCutCapTransition
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

def HasPuncturedCoreCutChain : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
      ∃ d : E.trace.tubes.PuncturedCoreCutChain (E.childCoreComponent c),
        SimplyConnectedSpace ↥(d.W 0)

theorem componentwisePuncturedCoreOfParent_of_hasPuncturedCoreCutChain
    (h : E.HasPuncturedCoreCutChain) : E.ComponentwisePuncturedCoreOfParent :=
  fun c hparent =>
    (h c hparent).elim fun d hbase =>
      E.trace.tubes.simplyConnectedSpace_puncturedCoreComponent_of_cutChain d hbase

theorem childCoreSimplyConnectedOfParent_of_hasPuncturedCoreCutChain
    (h : E.HasPuncturedCoreCutChain) : E.childCoreSimplyConnectedOfParent :=
  E.childCoreSimplyConnectedOfParent_of_componentwisePuncturedCoreOfParent
    (E.componentwisePuncturedCoreOfParent_of_hasPuncturedCoreCutChain h)

end Surgery.SmoothCutCapTransition

end DifferentialGeometry.Topology.ThreeManifold
