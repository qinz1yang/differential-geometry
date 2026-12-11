module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ConstantsTable
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeiling

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped NNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def surgeryFirstCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) : ℝ :=
  ConstantsTable.firstTotalCeiling C (RicciFlow.LongTime.strongCore.{u} C.epsilon) (RicciFlow.LongTime.strongWindow.{u} C.epsilon)

def surgerySecondCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) : ℝ :=
  ConstantsTable.secondTotalCeiling C (RicciFlow.LongTime.strongCore.{u} C.epsilon) (RicciFlow.LongTime.strongWindow.{u} C.epsilon)

theorem surgeryFirstCeiling_eq (C : RicciFlow.Surgery.ClosedBirthConstants) :
    surgeryFirstCeiling.{u} C = max (max C.C1s C.Cbirth) (RicciFlow.LongTime.strongC1.{u} C.epsilon C.C1) :=
  rfl

theorem surgerySecondCeiling_eq (C : RicciFlow.Surgery.ClosedBirthConstants) :
    surgerySecondCeiling.{u} C = max (max C.C2s (max C.Cbirth (C.Cgrad : ℝ)))
      (RicciFlow.LongTime.strongC2.{u} C.epsilon C.C2 C.Cgrad) :=
  rfl

theorem strongC1_le (C : RicciFlow.Surgery.ClosedBirthConstants) :
    RicciFlow.LongTime.strongC1.{u} C.epsilon C.C1 ≤ surgeryFirstCeiling.{u} C :=
  ConstantsTable.firstCoreWindowCeiling_le_firstTotalCeiling C _ _

theorem strongC2_le (C : RicciFlow.Surgery.ClosedBirthConstants) :
    RicciFlow.LongTime.strongC2.{u} C.epsilon C.C2 C.Cgrad ≤ surgerySecondCeiling.{u} C :=
  ConstantsTable.secondCoreWindowCeiling_le_secondTotalCeiling C _ _

theorem oldC1_le (C : RicciFlow.Surgery.ClosedBirthConstants) :
    max C.C1s C.Cbirth ≤ surgeryFirstCeiling.{u} C :=
  ConstantsTable.firstZerothOrderCeiling_le_firstTotalCeiling C _ _

theorem oldC2_le (C : RicciFlow.Surgery.ClosedBirthConstants) :
    max C.C2s (max C.Cbirth (C.Cgrad : ℝ)) ≤ surgerySecondCeiling.{u} C :=
  ConstantsTable.secondZerothOrderCeiling_le_secondTotalCeiling C _ _

theorem one_le_first_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) : 1 ≤ surgeryFirstCeiling.{u} C :=
  ConstantsTable.one_le_first_total_ceiling C _ _

theorem one_le_second_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) : 1 ≤ surgerySecondCeiling.{u} C :=
  ConstantsTable.one_le_second_total_ceiling C _ _

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar

end
