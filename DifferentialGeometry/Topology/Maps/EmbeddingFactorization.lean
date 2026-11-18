module

public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.Maps.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

theorem exists_lift_of_isEmbedding {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : C(Z, Y)) (he : _root_.Topology.IsEmbedding e) (f : C(X, Y))
    (hf : ∀ x, f x ∈ Set.range e) :
    ∃ ψ : C(X, Z), ∀ x, e (ψ x) = f x := by
  choose ψ hψ using hf
  have hc : Continuous ψ := he.continuous_iff.mpr (by
    have : e ∘ ψ = f := funext hψ
    rw [this]
    exact f.continuous)
  exact ⟨⟨ψ, hc⟩, hψ⟩

end DifferentialGeometry.Topology
