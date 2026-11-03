module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem isCompact_closure_support {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {support cage : Set X} {f : X → Y} {V : Set Y}
    (hCage : IsCompact cage) (hSupport : support ⊆ cage)
    (hf : ContinuousOn f cage) (hV : IsClosed V)
    (hSV : ∀ x ∈ support, f x ∈ V) :
    IsCompact (closure support) ∧ closure support ⊆ cage ∧
      ∀ x ∈ closure support, f x ∈ V := by
  have hsub : closure support ⊆ cage := closure_minimal hSupport hCage.isClosed
  refine ⟨hCage.of_isClosed_subset isClosed_closure hsub, hsub, ?_⟩
  have hclosed : IsClosed (cage ∩ f ⁻¹' V) :=
    hf.preimage_isClosed_of_isClosed hCage.isClosed hV
  have hsupp : support ⊆ cage ∩ f ⁻¹' V := fun x hx =>
    ⟨hSupport hx, hSV x hx⟩
  intro x hx
  exact (closure_minimal hsupp hclosed hx).2

end DifferentialGeometry.Topology
