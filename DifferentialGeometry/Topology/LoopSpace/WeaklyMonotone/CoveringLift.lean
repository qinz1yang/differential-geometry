module

public import Mathlib.Topology.Covering.Basic
public import DifferentialGeometry.Topology.LoopSpace.WeaklyMonotone.Fibers
public import DifferentialGeometry.Topology.Covering.ConnectedFiberLift

@[expose] public section

noncomputable section

open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry

theorem IsWeaklyMonotoneOnce.existsUnique_covering_lift_of_comp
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

end DifferentialGeometry.Geometry
