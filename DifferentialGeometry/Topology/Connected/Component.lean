module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Homeomorph.Lemmas
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem Homeomorph.image_connectedComponentIn_eq_of_mem_connectedComponentIn
    {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) {S T : Set X} (hST : h '' S = T)
    {x : X} (hxS : x ∈ S) (hmem : h x ∈ connectedComponentIn T x) :
    h '' connectedComponentIn S x = connectedComponentIn T (h x) := by
  rw [Homeomorph.image_connectedComponentIn h hxS, ← connectedComponentIn_eq hmem, hST]
  exact (connectedComponentIn_eq hmem).symm

theorem exists_component_of_contractibleLoop {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] [CompactSpace X]
    (γ : C(DifferentialGeometry.RicciFlow.Surgery.Topology.Circle, X))
    (hγ : DifferentialGeometry.RicciFlow.Surgery.Topology.IsContractibleLoop γ) :
    ∃ U : TopologicalSpace.Opens X,
      (U : Set X) = connectedComponent (γ 0) ∧ IsClosed (U : Set X) ∧
      IsCompact (U : Set X) ∧ IsConnected (U : Set X) ∧
      (∀ θ, γ θ ∈ (U : Set X)) ∧
      (∀ u : C(closedDisk, X),
        (∀ θ, u (diskBoundary θ) ∈ (U : Set X)) → ∀ z, u z ∈ U) ∧
      ∃ γ₀ : C(DifferentialGeometry.RicciFlow.Surgery.Topology.Circle, U),
        (∀ θ, (γ₀ θ : X) = γ θ) ∧
          DifferentialGeometry.RicciFlow.Surgery.Topology.IsContractibleLoop γ₀ := by
  let U : TopologicalSpace.Opens X :=
    ⟨connectedComponent (γ 0), isOpen_connectedComponent⟩
  have hγnull : ContinuousMap.Nullhomotopic γ := hγ
  refine ⟨U, rfl, isClosed_connectedComponent (x := γ 0), ?_,
    isConnected_connectedComponent, ?_, ?_, ?_⟩
  · exact (isClosed_connectedComponent (x := γ 0)).isCompact
  · intro θ
    exact loop_mem_component γ θ
  · intro u hu z
    change u z ∈ connectedComponent (γ 0)
    have hpre : IsPreconnected (range u) := isPreconnected_range u.continuous
    have hsub : range u ⊆ connectedComponent (u (diskBoundary 0)) :=
      hpre.subset_connectedComponent (mem_range_self _)
    have heq : connectedComponent (u (diskBoundary 0)) = connectedComponent (γ 0) :=
      (connectedComponent_eq (hu 0)).symm
    exact heq ▸ hsub (mem_range_self z)
  · refine ⟨loopInComponent γ, ?_, ?_⟩
    · intro θ
      rfl
    · exact loopInComponent_nullhomotopic γ hγnull

end DifferentialGeometry.Topology
