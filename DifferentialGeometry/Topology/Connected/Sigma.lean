module

public import Mathlib.Topology.Connected.Clopen

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem connectedComponents_mk_sigmaMk_eq_iff {ι : Type*} {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, PreconnectedSpace (M i)]
    {i i' : ι} (y : M i) (y' : M i') :
    ConnectedComponents.mk (Sigma.mk i y) =
      ConnectedComponents.mk (Sigma.mk i' y') ↔ i = i' := by
  constructor
  · intro h
    have hmem : (⟨i', y'⟩ : Σ j, M j) ∈ connectedComponent (⟨i, y⟩ : Σ j, M j) :=
      (ConnectedComponents.coe_eq_coe').mp h.symm
    obtain ⟨z, hz⟩ := isPreconnected_connectedComponent.subset_isClopen
      isClopen_range_sigmaMk ⟨⟨i, y⟩, mem_connectedComponent, ⟨y, rfl⟩⟩ hmem
    exact (Sigma.mk.inj_iff.mp hz).1
  · rintro rfl
    rw [ConnectedComponents.coe_eq_coe']
    exact (isPreconnected_univ.image _
        continuous_sigmaMk.continuousOn).subset_connectedComponent ⟨y', trivial, rfl⟩
      ⟨y, trivial, rfl⟩

end DifferentialGeometry.Topology
