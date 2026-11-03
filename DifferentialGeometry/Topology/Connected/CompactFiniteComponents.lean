module

public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem finite_connectedComponents_meeting_of_isCompact {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {K : Set X} (hK : IsCompact K) :
    {c : ConnectedComponents X | ∃ x ∈ K, ConnectedComponents.mk x = c}.Finite := by
  classical
  let U : ConnectedComponents X → Set X := fun c => ConnectedComponents.mk ⁻¹' {c}
  have hUopen : ∀ c, IsOpen (U c) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hEq : U (ConnectedComponents.mk x) = connectedComponent x := by
      ext y
      exact ConnectedComponents.coe_eq_coe'
    rw [hEq]
    exact isOpen_connectedComponent
  have hcover : K ⊆ ⋃ c, U c := by
    intro x hx
    exact mem_iUnion.mpr ⟨ConnectedComponents.mk x, by simp [U]⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUopen hcover
  have hsub : {c : ConnectedComponents X | ∃ x ∈ K, ConnectedComponents.mk x = c} ⊆
      (t : Set (ConnectedComponents X)) := by
    rintro c ⟨x, hxK, rfl⟩
    obtain ⟨d, hdt, hxd⟩ := Set.mem_iUnion₂.mp (ht hxK)
    have : (ConnectedComponents.mk x) = d := hxd
    simpa [this] using hdt
  exact t.finite_toSet.subset hsub

end DifferentialGeometry.Topology
