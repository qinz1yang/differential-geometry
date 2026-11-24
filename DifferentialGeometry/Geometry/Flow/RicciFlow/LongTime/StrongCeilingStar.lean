module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ConstantsTable
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeiling

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def surgeryFirstCeiling (C : ClosedBirthConstants) : ℝ :=
  firstTotalCeiling C (strongCore.{u} C.epsilon) (strongWindow.{u} C.epsilon)

def surgerySecondCeiling (C : ClosedBirthConstants) : ℝ :=
  secondTotalCeiling C (strongCore.{u} C.epsilon) (strongWindow.{u} C.epsilon)

theorem surgeryFirstCeiling_eq (C : ClosedBirthConstants) :
    surgeryFirstCeiling.{u} C = max (max C.C1s C.Cbirth) (strongC1.{u} C.epsilon C.C1) :=
  rfl

theorem surgerySecondCeiling_eq (C : ClosedBirthConstants) :
    surgerySecondCeiling.{u} C = max (max C.C2s (max C.Cbirth (C.Cgrad : ℝ)))
      (strongC2.{u} C.epsilon C.C2 C.Cgrad) :=
  rfl

theorem strongC1_le (C : ClosedBirthConstants) :
    strongC1.{u} C.epsilon C.C1 ≤ surgeryFirstCeiling.{u} C :=
  firstCoreWindowCeiling_le_firstTotalCeiling C _ _

theorem strongC2_le (C : ClosedBirthConstants) :
    strongC2.{u} C.epsilon C.C2 C.Cgrad ≤ surgerySecondCeiling.{u} C :=
  secondCoreWindowCeiling_le_secondTotalCeiling C _ _

theorem oldC1_le (C : ClosedBirthConstants) :
    max C.C1s C.Cbirth ≤ surgeryFirstCeiling.{u} C :=
  firstZerothOrderCeiling_le_firstTotalCeiling C _ _

theorem oldC2_le (C : ClosedBirthConstants) :
    max C.C2s (max C.Cbirth (C.Cgrad : ℝ)) ≤ surgerySecondCeiling.{u} C :=
  secondZerothOrderCeiling_le_secondTotalCeiling C _ _

theorem one_le_first_ceiling (C : ClosedBirthConstants) : 1 ≤ surgeryFirstCeiling.{u} C :=
  one_le_first_total_ceiling C _ _

theorem one_le_second_ceiling (C : ClosedBirthConstants) : 1 ≤ surgerySecondCeiling.{u} C :=
  one_le_second_total_ceiling C _ _

end DifferentialGeometry.RicciFlow.Surgery

end
