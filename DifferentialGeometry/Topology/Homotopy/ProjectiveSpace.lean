module

public import DifferentialGeometry.Topology.FundamentalGroup.RealProjective

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Algebra.Group

namespace DifferentialGeometry.Topology

theorem finite_fundamentalGroup_realProjectiveThree :
    Finite (FundamentalGroup RealProjectiveThree realProjectiveThreeBasepoint) :=
  Finite.of_equiv TwoElementGroup fundamentalGroupRealProjectiveThreeEquivTwoElement.symm

theorem not_subsingleton_fundamentalGroup_realProjectiveThree :
    ¬ Subsingleton (FundamentalGroup RealProjectiveThree realProjectiveThreeBasepoint) := by
  intro h
  have h' : Subsingleton TwoElementGroup :=
    ⟨fun a b => fundamentalGroupRealProjectiveThreeEquivTwoElement.symm.injective
      (Subsingleton.elim _ _)⟩
  have h2 : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective (Subsingleton.elim _ _)
  exact (by decide : ¬ ((0 : ZMod 2) = 1)) h2

end DifferentialGeometry.Topology
