module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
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
public import DifferentialGeometry.Topology.Combinatorics.FiniteReverseChain

@[expose] public section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

structure FiniteAncestorChain (H : EventData.ObservedHistory.{u})
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) where
  component : (j : Fin (H.eventCount + 1)) → ConnectedComponents (H.stage j).Carrier
  terminal_eq : component (Fin.last H.eventCount) = terminal
  parent_eq : ∀ j : Fin H.eventCount,
    component j.castSucc = (H.event j).transition.childParent (component j.succ)

@[ext] theorem FiniteAncestorChain.ext {H : EventData.ObservedHistory.{u}}
    {terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier}
    (A B : FiniteAncestorChain H terminal) (h : A.component = B.component) : A = B := by
  cases A
  cases B
  cases h
  rfl

def ancestorComponent (H : EventData.ObservedHistory.{u})
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    (j : Fin (H.eventCount + 1)) → ConnectedComponents (H.stage j).Carrier :=
  Fin.reverseInduction terminal (fun j c => (H.event j).transition.childParent c)

def finiteAncestorChain (H : EventData.ObservedHistory.{u})
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    FiniteAncestorChain H terminal where
  component := ancestorComponent H terminal
  terminal_eq := by simp [ancestorComponent]
  parent_eq j := by simp [ancestorComponent]

theorem exists_unique_finiteAncestorChain (H : EventData.ObservedHistory.{u})
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    Nonempty (Unique (FiniteAncestorChain H terminal)) := by
  obtain ⟨c, hc, huniq⟩ := DifferentialGeometry.Topology.exists_unique_finite_reverse_chain
    (X := fun j : Fin (H.eventCount + 1) => ConnectedComponents (H.stage j).Carrier)
    (f := fun j : Fin H.eventCount => (H.event j).transition.childParent) terminal
  let canonical : FiniteAncestorChain H terminal := ⟨c, hc.1, hc.2⟩
  refine ⟨{ default := canonical, uniq := ?_ }⟩
  intro chain
  have hchain : chain.component = c :=
    huniq chain.component ⟨chain.terminal_eq, chain.parent_eq⟩
  exact FiniteAncestorChain.ext chain canonical (by simpa [canonical] using hchain)

end DifferentialGeometry.RicciFlow.Surgery.Topology
