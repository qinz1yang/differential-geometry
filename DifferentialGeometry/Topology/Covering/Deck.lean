module

public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.Covering.DeckGroup

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology.Covering

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X}

noncomputable def deckMulEquivFundamentalGroup
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hsurj : Function.Surjective p) (x : X) :
    coveringDeckGroup p ≃* FundamentalGroup X x := by
  classical
  let e : p ⁻¹' {x} := ⟨(hsurj x).choose, (hsurj x).choose_spec⟩
  exact (MulEquiv.inv' (coveringDeckGroup p)).trans
    ((isQuotientCoveringMap_coveringDeckGroup hp hsurj).fundamentalGroupEquiv e).symm

end IsCoveringMap

end DifferentialGeometry.Topology.Covering
