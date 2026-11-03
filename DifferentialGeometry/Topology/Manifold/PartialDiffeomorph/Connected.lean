module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology

namespace OpenPartialHomeomorph

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
variable [LocallyConnectedSpace M] [T2Space N]

theorem image_connectedComponent (e : OpenPartialHomeomorph M N) {x : M}
    (hK : IsCompact (connectedComponent x)) (hsrc : connectedComponent x ⊆ e.source) :
    e '' connectedComponent x = connectedComponent (e x) := by
  have hopen : IsOpen (e '' connectedComponent x) :=
    e.isOpen_image_of_subset_source isOpen_connectedComponent hsrc
  have hcont : ContinuousOn (e : M → N) (connectedComponent x) := e.continuousOn.mono hsrc
  have hclosed : IsClosed (e '' connectedComponent x) :=
    (hK.image_of_continuousOn hcont).isClosed
  have hpre : IsPreconnected (e '' connectedComponent x) :=
    isPreconnected_connectedComponent.image _ hcont
  exact subset_antisymm
    (hpre.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩)
    (IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ ⟨x, mem_connectedComponent, rfl⟩)

end OpenPartialHomeomorph
