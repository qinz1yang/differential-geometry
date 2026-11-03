module

public import DifferentialGeometry.Topology.Quotient.SameFibers

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

theorem exists_homeomorph_quotient_of_isOpenMap_sameFibers {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (r : Setoid X) (π : X → Y)
    (hπ : Continuous π) (hopen : IsOpenMap π) (hsurj : Function.Surjective π)
    (hfib : ∀ x y, π x = π y ↔ r x y) :
    ∃ e : Quotient r ≃ₜ Y, ∀ x, e (Quotient.mk r x) = π x := by
  have hq : _root_.Topology.IsQuotientMap π := hopen.isQuotientMap hπ hsurj
  have hmk : _root_.Topology.IsQuotientMap (Quotient.mk r) :=
    _root_.isQuotientMap_quot_mk
  refine ⟨quotientHomeomorphOfSameFibers hmk hq ?_, ?_⟩
  · intro x y
    rw [Quotient.eq]
    exact (hfib x y).symm
  · intro x
    exact quotientHomeomorphOfSameFibers_apply hmk hq _ x

end DifferentialGeometry.Topology
