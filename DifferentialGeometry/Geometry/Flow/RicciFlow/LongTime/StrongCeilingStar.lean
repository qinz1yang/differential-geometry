import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ConstantsTable
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeiling

set_option autoImplicit false

noncomputable section

open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def C1ceil (C : ClosedBirthConstants) : ℝ :=
  C1star C (strongCore.{u} C.epsilon) (strongWindow.{u} C.epsilon)

def C2ceil (C : ClosedBirthConstants) : ℝ :=
  C2star C (strongCore.{u} C.epsilon) (strongWindow.{u} C.epsilon)

theorem C1ceil_eq (C : ClosedBirthConstants) :
    C1ceil.{u} C = max (max C.C1s C.Cbirth) (strongC1.{u} C.epsilon C.C1) :=
  rfl

theorem C2ceil_eq (C : ClosedBirthConstants) :
    C2ceil.{u} C = max (max C.C2s (max C.Cbirth (C.Cgrad : ℝ)))
      (strongC2.{u} C.epsilon C.C2 C.Cgrad) :=
  rfl

theorem strongC1_le (C : ClosedBirthConstants) :
    strongC1.{u} C.epsilon C.C1 ≤ C1ceil.{u} C :=
  C1S_le C _ _

theorem strongC2_le (C : ClosedBirthConstants) :
    strongC2.{u} C.epsilon C.C2 C.Cgrad ≤ C2ceil.{u} C :=
  C2S_le C _ _

theorem oldC1_le (C : ClosedBirthConstants) :
    max C.C1s C.Cbirth ≤ C1ceil.{u} C :=
  C1zero_le C _ _

theorem oldC2_le (C : ClosedBirthConstants) :
    max C.C2s (max C.Cbirth (C.Cgrad : ℝ)) ≤ C2ceil.{u} C :=
  C2zero_le C _ _

theorem strongCore_le (C : ClosedBirthConstants) :
    strongCore.{u} C.epsilon ≤ C1ceil.{u} C :=
  core_constant_le_first_total_ceiling C _ _

theorem strongWindow_le (C : ClosedBirthConstants) :
    strongWindow.{u} C.epsilon ≤ C1ceil.{u} C :=
  window_constant_le_first_total_ceiling C _ _

theorem core_constant_le_second_ceiling (C : ClosedBirthConstants) :
    strongCore.{u} C.epsilon ≤ C2ceil.{u} C :=
  core_constant_le_second_total_ceiling C _ _

theorem window_constant_le_second_ceiling (C : ClosedBirthConstants) :
    strongWindow.{u} C.epsilon ≤ C2ceil.{u} C :=
  window_constant_le_second_total_ceiling C _ _

theorem one_le_first_ceiling (C : ClosedBirthConstants) : 1 ≤ C1ceil.{u} C :=
  one_le_first_total_ceiling C _ _

theorem one_le_second_ceiling (C : ClosedBirthConstants) : 1 ≤ C2ceil.{u} C :=
  one_le_second_total_ceiling C _ _

theorem first_ceiling_le_of_component_bounds (C : ClosedBirthConstants) {K : ℝ} (h1 : C.C1s ≤ K)
    (h2 : C.Cbirth ≤ K) (h3 : C.C1 ≤ K) (h4 : strongCore.{u} C.epsilon ≤ K)
    (h5 : strongWindow.{u} C.epsilon ≤ K) : C1ceil.{u} C ≤ K :=
  C1star_le_of_forall C h1 h2 h3 h4 h5

theorem second_ceiling_le_of_component_bounds (C : ClosedBirthConstants) {K : ℝ} (h1 : C.C2s ≤ K)
    (h2 : C.Cbirth ≤ K) (h3 : (C.Cgrad : ℝ) ≤ K) (h4 : C.C2 ≤ K)
    (h5 : strongCore.{u} C.epsilon ≤ K) (h6 : strongWindow.{u} C.epsilon ≤ K) :
    C2ceil.{u} C ≤ K :=
  C2star_le_of_forall C h1 h2 h3 h4 h5 h6

end DifferentialGeometry.RicciFlow.Surgery

end
