import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.ConstantsTableC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongCeilingC11SC

set_option autoImplicit false

noncomputable section

open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def C1ceil_C11SC (C : ClosedBirthConstants) : ℝ :=
  C1star_C12X C (strongCore_C11SC.{u} C.epsilon) (strongWindow_C11SC.{u} C.epsilon)

def C2ceil_C11SC (C : ClosedBirthConstants) : ℝ :=
  C2star_C12X C (strongCore_C11SC.{u} C.epsilon) (strongWindow_C11SC.{u} C.epsilon)

theorem C1ceil_eq_C11SC (C : ClosedBirthConstants) :
    C1ceil_C11SC.{u} C = max (max C.C1s C.Cbirth) (strongC1_C11SC.{u} C.epsilon C.C1) :=
  rfl

theorem C2ceil_eq_C11SC (C : ClosedBirthConstants) :
    C2ceil_C11SC.{u} C = max (max C.C2s (max C.Cbirth (C.Cgrad : ℝ)))
      (strongC2_C11SC.{u} C.epsilon C.C2 C.Cgrad) :=
  rfl

theorem strongC1_le_C1ceil_C11SC (C : ClosedBirthConstants) :
    strongC1_C11SC.{u} C.epsilon C.C1 ≤ C1ceil_C11SC.{u} C :=
  C1S_le_C1star_C12X C _ _

theorem strongC2_le_C2ceil_C11SC (C : ClosedBirthConstants) :
    strongC2_C11SC.{u} C.epsilon C.C2 C.Cgrad ≤ C2ceil_C11SC.{u} C :=
  C2S_le_C2star_C12X C _ _

theorem oldC1_le_C1ceil_C11SC (C : ClosedBirthConstants) :
    max C.C1s C.Cbirth ≤ C1ceil_C11SC.{u} C :=
  C1zero_le_C1star_C12X C _ _

theorem oldC2_le_C2ceil_C11SC (C : ClosedBirthConstants) :
    max C.C2s (max C.Cbirth (C.Cgrad : ℝ)) ≤ C2ceil_C11SC.{u} C :=
  C2zero_le_C2star_C12X C _ _

theorem strongCore_le_C1ceil_C11SC (C : ClosedBirthConstants) :
    strongCore_C11SC.{u} C.epsilon ≤ C1ceil_C11SC.{u} C :=
  Ccore_le_C1star_C12X C _ _

theorem strongWindow_le_C1ceil_C11SC (C : ClosedBirthConstants) :
    strongWindow_C11SC.{u} C.epsilon ≤ C1ceil_C11SC.{u} C :=
  Cu_le_C1star_C12X C _ _

theorem strongCore_le_C2ceil_C11SC (C : ClosedBirthConstants) :
    strongCore_C11SC.{u} C.epsilon ≤ C2ceil_C11SC.{u} C :=
  Ccore_le_C2star_C12X C _ _

theorem strongWindow_le_C2ceil_C11SC (C : ClosedBirthConstants) :
    strongWindow_C11SC.{u} C.epsilon ≤ C2ceil_C11SC.{u} C :=
  Cu_le_C2star_C12X C _ _

theorem one_le_C1ceil_C11SC (C : ClosedBirthConstants) : 1 ≤ C1ceil_C11SC.{u} C :=
  one_le_C1star_C12X C _ _

theorem one_le_C2ceil_C11SC (C : ClosedBirthConstants) : 1 ≤ C2ceil_C11SC.{u} C :=
  one_le_C2star_C12X C _ _

theorem C1ceil_le_of_C11SC (C : ClosedBirthConstants) {K : ℝ} (h1 : C.C1s ≤ K)
    (h2 : C.Cbirth ≤ K) (h3 : C.C1 ≤ K) (h4 : strongCore_C11SC.{u} C.epsilon ≤ K)
    (h5 : strongWindow_C11SC.{u} C.epsilon ≤ K) : C1ceil_C11SC.{u} C ≤ K :=
  C1star_le_of_forall_C12X C h1 h2 h3 h4 h5

theorem C2ceil_le_of_C11SC (C : ClosedBirthConstants) {K : ℝ} (h1 : C.C2s ≤ K)
    (h2 : C.Cbirth ≤ K) (h3 : (C.Cgrad : ℝ) ≤ K) (h4 : C.C2 ≤ K)
    (h5 : strongCore_C11SC.{u} C.epsilon ≤ K) (h6 : strongWindow_C11SC.{u} C.epsilon ≤ K) :
    C2ceil_C11SC.{u} C ≤ K :=
  C2star_le_of_forall_C12X C h1 h2 h3 h4 h5 h6

end DifferentialGeometry.RicciFlow.Surgery

end
