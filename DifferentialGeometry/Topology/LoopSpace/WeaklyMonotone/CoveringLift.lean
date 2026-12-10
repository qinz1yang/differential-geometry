module

public import Mathlib.Topology.Covering.Basic
public import DifferentialGeometry.Topology.LoopSpace.WeaklyMonotone.Fibers
public import DifferentialGeometry.Topology.Covering.ConnectedFiberLift

public section

noncomputable section

open DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.LoopSpace.IsWeaklyMonotoneOnce

theorem existsUnique_covering_lift_of_comp
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    {σ : C(loopCircle, loopCircle)} (hσ : IsWeaklyMonotoneOnce σ)
    (p : E → B) (hp : IsCoveringMap p)
    (γ : C(loopCircle, B)) (δ : C(loopCircle, E))
    (hproj : ∀ θ, p (δ θ) = γ (σ θ)) :
    ∃! γLift : C(loopCircle, E),
      (∀ θ, p (γLift θ) = γ θ) ∧ δ = γLift.comp σ :=
  _root_.DifferentialGeometry.Topology.existsUnique_covering_lift_of_connected_fibers
    (σ := σ) (p := p) (γ := γ) (δ := δ)
    (σ.continuous.isClosedMap.isQuotientMap σ.continuous hσ.surjective)
    hσ.isConnected_fiber hp hproj

end DifferentialGeometry.Topology.LoopSpace.IsWeaklyMonotoneOnce
