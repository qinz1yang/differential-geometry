module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.HistoryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongNeckFullLeafDefs

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem le_crossingAccuracyThreshold_iff {ε : ℝ} :
    ε ≤ εStrong.{u} ↔ ε ≤ Surgery.Topology.coneAccuracy ∧
      ε ≤ EventData.ObservedHistory.crossingStrongEpsW.{u} ∧ ε ≤ Surgery.Topology.crossingNeckAccuracy.{u} ∧
      ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u} := by
  unfold εStrong
  simp only [le_min_iff]

theorem crossingAccuracyThreshold_le_crossingStrongEpsW :
    εStrong.{u} ≤ EventData.ObservedHistory.crossingStrongEpsW.{u} :=
  ((le_crossingAccuracyThreshold_iff (ε := εStrong.{u})).mp le_rfl).2.1

theorem crossingAccuracyThreshold_le_crossingNeckAccuracy :
    εStrong.{u} ≤ Surgery.Topology.crossingNeckAccuracy.{u} :=
  ((le_crossingAccuracyThreshold_iff (ε := εStrong.{u})).mp le_rfl).2.2.1

theorem crossingAccuracyThreshold_le_crossingWindowNeckAccuracy :
    εStrong.{u} ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u} :=
  ((le_crossingAccuracyThreshold_iff (ε := εStrong.{u})).mp le_rfl).2.2.2

theorem p6_accuracy_hyps_of_strong {ε : ℝ} (h : ε ≤ εStrong.{u}) :
    ε < 1 / 11 ∧ ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u} ∧ ε ≤ Surgery.Topology.crossingNeckAccuracy.{u} ∧
      ε ≤ Surgery.Topology.coneAccuracy :=
  ⟨(h.trans_lt fullNeckAccuracy_lt_one_hundredth).trans (by norm_num),
    h.trans crossingAccuracyThreshold_le_crossingWindowNeckAccuracy,
    h.trans crossingAccuracyThreshold_le_crossingNeckAccuracy, h.trans fullNeckAccuracy_le_coneAccuracy⟩

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ConstantsTable

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem epsilon_le_coneAccuracy_of_strong (C : RicciFlow.Surgery.ClosedBirthConstants)
    (h : C.epsilon ≤ RicciFlow.LongTime.εStrong.{u}) : C.epsilon ≤ coneAccuracy :=
  h.trans RicciFlow.LongTime.fullNeckAccuracy_le_coneAccuracy

theorem epsilon_lt_eleventh (C : RicciFlow.Surgery.ClosedBirthConstants) : C.epsilon < 1 / 11 :=
  C.epsilon_small.trans (by norm_num)

theorem epsilon_p6_hyps_of_strong (C : RicciFlow.Surgery.ClosedBirthConstants)
    (h : C.epsilon ≤ RicciFlow.LongTime.εStrong.{u}) :
    C.epsilon < 1 / 11 ∧ C.epsilon ≤ crossingWindowNeckAccuracy.{u} ∧
      C.epsilon ≤ crossingNeckAccuracy.{u} ∧ C.epsilon ≤ coneAccuracy :=
  RicciFlow.LongTime.p6_accuracy_hyps_of_strong h

def firstCombinedCeiling (C1 Cs Cx : ℝ) : ℝ := max C1 (max Cs Cx)

def secondCombinedCeiling (C2 Cs Cx : ℝ) (Cgrad : ℝ≥0) : ℝ := max C2 (max (max Cs (Cgrad : ℝ)) Cx)

theorem first_comparison_constant_le_first_combined_ceiling (C1 Cs Cx : ℝ) : C1 ≤ firstCombinedCeiling C1 Cs Cx := le_max_left _ _

theorem Cs_le (C1 Cs Cx : ℝ) : Cs ≤ firstCombinedCeiling C1 Cs Cx :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem additional_constant_le_first_combined_ceiling (C1 Cs Cx : ℝ) : Cx ≤ firstCombinedCeiling C1 Cs Cx :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem one_le_first_combined_ceiling {C1 : ℝ} (h : 1 ≤ C1) (Cs Cx : ℝ) : 1 ≤ firstCombinedCeiling C1 Cs Cx :=
  h.trans (first_comparison_constant_le_first_combined_ceiling C1 Cs Cx)

theorem second_comparison_constant_le_second_combined_ceiling (C2 Cs Cx : ℝ) (Cgrad : ℝ≥0) : C2 ≤ secondCombinedCeiling C2 Cs Cx Cgrad :=
  le_max_left _ _

theorem scale_constant_le_second_combined_ceiling (C2 Cs Cx : ℝ) (Cgrad : ℝ≥0) : Cs ≤ secondCombinedCeiling C2 Cs Cx Cgrad :=
  (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem gradient_constant_le_second_combined_ceiling (C2 Cs Cx : ℝ) (Cgrad : ℝ≥0) :
    (Cgrad : ℝ) ≤ secondCombinedCeiling C2 Cs Cx Cgrad :=
  (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem additional_constant_le_second_combined_ceiling (C2 Cs Cx : ℝ) (Cgrad : ℝ≥0) : Cx ≤ secondCombinedCeiling C2 Cs Cx Cgrad :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem one_le_second_combined_ceiling {C2 : ℝ} (h : 1 ≤ C2) (Cs Cx : ℝ) (Cgrad : ℝ≥0) :
    1 ≤ secondCombinedCeiling C2 Cs Cx Cgrad :=
  h.trans (second_comparison_constant_le_second_combined_ceiling C2 Cs Cx Cgrad)

def Ccore (Cs₀ Cx : ℝ) : ℝ := max Cs₀ Cx

def firstCoreWindowCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) : ℝ := max C.C1 (max Ccore Cu)

def secondCoreWindowCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) : ℝ :=
  max C.C2 (max (max Ccore Cu) (C.Cgrad : ℝ))

theorem Cs0_le_Ccore (Cs₀ Cx : ℝ) : Cs₀ ≤ Ccore Cs₀ Cx := le_max_left _ _

theorem Cx_le_Ccore (Cs₀ Cx : ℝ) : Cx ≤ Ccore Cs₀ Cx := le_max_right _ _

theorem one_le_Ccore {Cs₀ : ℝ} (h : 1 ≤ Cs₀) (Cx : ℝ) : 1 ≤ Ccore Cs₀ Cx :=
  h.trans (Cs0_le_Ccore Cs₀ Cx)

theorem C1_le (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    C.C1 ≤ firstCoreWindowCeiling C Ccore Cu :=
  le_max_left _ _

theorem Ccore_le (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    Ccore ≤ firstCoreWindowCeiling C Ccore Cu :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem Cu_le (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    Cu ≤ firstCoreWindowCeiling C Ccore Cu :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem Cs0_le (C : RicciFlow.Surgery.ClosedBirthConstants) (Cs₀ Cx Cu : ℝ) :
    Cs₀ ≤ firstCoreWindowCeiling C (Ccore Cs₀ Cx) Cu :=
  (Cs0_le_Ccore Cs₀ Cx).trans (Ccore_le C _ Cu)

theorem Cx_le (C : RicciFlow.Surgery.ClosedBirthConstants) (Cs₀ Cx Cu : ℝ) :
    Cx ≤ firstCoreWindowCeiling C (Ccore Cs₀ Cx) Cu :=
  (Cx_le_Ccore Cs₀ Cx).trans (Ccore_le C _ Cu)

theorem one_le_first_core_window_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) : 1 ≤ firstCoreWindowCeiling C Ccore Cu :=
  C.C1_ge_one.trans (C1_le C Ccore Cu)

theorem C2_le (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    C.C2 ≤ secondCoreWindowCeiling C Ccore Cu :=
  le_max_left _ _

theorem core_constant_le_second_core_window_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    Ccore ≤ secondCoreWindowCeiling C Ccore Cu :=
  (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem window_constant_le_second_core_window_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    Cu ≤ secondCoreWindowCeiling C Ccore Cu :=
  (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem Cgrad_le (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    (C.Cgrad : ℝ) ≤ secondCoreWindowCeiling C Ccore Cu :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem initial_scale_constant_le_second_core_window_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Cs₀ Cx Cu : ℝ) :
    Cs₀ ≤ secondCoreWindowCeiling C (Ccore Cs₀ Cx) Cu :=
  (Cs0_le_Ccore Cs₀ Cx).trans (core_constant_le_second_core_window_ceiling C _ Cu)

theorem additional_constant_le_second_core_window_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Cs₀ Cx Cu : ℝ) :
    Cx ≤ secondCoreWindowCeiling C (Ccore Cs₀ Cx) Cu :=
  (Cx_le_Ccore Cs₀ Cx).trans (core_constant_le_second_core_window_ceiling C _ Cu)

theorem one_le_second_core_window_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) : 1 ≤ secondCoreWindowCeiling C Ccore Cu :=
  C.C2_ge_one.trans (C2_le C Ccore Cu)

theorem firstCombinedCeiling_le_firstCoreWindowCeiling_of_scale_and_core_bounds (C : RicciFlow.Surgery.ClosedBirthConstants) {Cs Cx Ccore Cu : ℝ}
    (hCs : Cs ≤ max Ccore Cu) (hCx : Cx ≤ Ccore) :
    firstCombinedCeiling C.C1 Cs Cx ≤ firstCoreWindowCeiling C Ccore Cu :=
  max_le (C1_le C Ccore Cu)
    (max_le (hCs.trans (max_le (Ccore_le C Ccore Cu) (Cu_le C Ccore Cu)))
      (hCx.trans (Ccore_le C Ccore Cu)))

theorem secondCombinedCeiling_le_secondCoreWindowCeiling_of_scale_and_core_bounds (C : RicciFlow.Surgery.ClosedBirthConstants) {Cs Cx Ccore Cu : ℝ}
    (hCs : Cs ≤ max Ccore Cu) (hCx : Cx ≤ Ccore) :
    secondCombinedCeiling C.C2 Cs Cx C.Cgrad ≤ secondCoreWindowCeiling C Ccore Cu :=
  max_le (C2_le C Ccore Cu)
    (max_le (max_le (hCs.trans (max_le (core_constant_le_second_core_window_ceiling C Ccore Cu)
      (window_constant_le_second_core_window_ceiling C Ccore Cu))) (Cgrad_le C Ccore Cu))
      (hCx.trans (core_constant_le_second_core_window_ceiling C Ccore Cu)))

def firstZerothOrderCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) : ℝ := max C.C1s C.Cbirth

def secondZerothOrderCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) : ℝ := max C.C2s (max C.Cbirth (C.Cgrad : ℝ))

def firstTotalCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) : ℝ :=
  max (firstZerothOrderCeiling C) (firstCoreWindowCeiling C Ccore Cu)

def secondTotalCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) : ℝ :=
  max (secondZerothOrderCeiling C) (secondCoreWindowCeiling C Ccore Cu)

theorem sharedPair_eq_star (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    (max (firstZerothOrderCeiling C) (firstCoreWindowCeiling C Ccore Cu), max (secondZerothOrderCeiling C) (secondCoreWindowCeiling C Ccore Cu)) =
      (firstTotalCeiling C Ccore Cu, secondTotalCeiling C Ccore Cu) :=
  rfl

theorem firstZerothOrderCeiling_le_firstTotalCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    firstZerothOrderCeiling C ≤ firstTotalCeiling C Ccore Cu :=
  le_max_left _ _

theorem firstCoreWindowCeiling_le_firstTotalCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    firstCoreWindowCeiling C Ccore Cu ≤ firstTotalCeiling C Ccore Cu :=
  le_max_right _ _

theorem C1s_le (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    C.C1s ≤ firstTotalCeiling C Ccore Cu :=
  (le_max_left _ _).trans (firstZerothOrderCeiling_le_firstTotalCeiling C Ccore Cu)

theorem Cbirth_le (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    C.Cbirth ≤ firstTotalCeiling C Ccore Cu :=
  (le_max_right _ _).trans (firstZerothOrderCeiling_le_firstTotalCeiling C Ccore Cu)

theorem first_comparison_constant_le_first_total_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    C.C1 ≤ firstTotalCeiling C Ccore Cu :=
  (C1_le C Ccore Cu).trans (firstCoreWindowCeiling_le_firstTotalCeiling C Ccore Cu)

theorem core_constant_le_first_total_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    Ccore ≤ firstTotalCeiling C Ccore Cu :=
  (Ccore_le C Ccore Cu).trans (firstCoreWindowCeiling_le_firstTotalCeiling C Ccore Cu)

theorem window_constant_le_first_total_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    Cu ≤ firstTotalCeiling C Ccore Cu :=
  (Cu_le C Ccore Cu).trans (firstCoreWindowCeiling_le_firstTotalCeiling C Ccore Cu)

theorem additional_constant_le_first_total_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Cs₀ Cx Cu : ℝ) :
    Cx ≤ firstTotalCeiling C (Ccore Cs₀ Cx) Cu :=
  (Cx_le C Cs₀ Cx Cu).trans (firstCoreWindowCeiling_le_firstTotalCeiling C _ Cu)

theorem one_le_first_total_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    1 ≤ firstTotalCeiling C Ccore Cu :=
  C.C1_ge_one.trans (first_comparison_constant_le_first_total_ceiling C Ccore Cu)

theorem firstTotalCeiling_le_of_forall_constants_le (C : RicciFlow.Surgery.ClosedBirthConstants) {Ccore Cu K : ℝ}
    (h1 : C.C1s ≤ K) (h2 : C.Cbirth ≤ K) (h3 : C.C1 ≤ K) (h4 : Ccore ≤ K) (h5 : Cu ≤ K) :
    firstTotalCeiling C Ccore Cu ≤ K :=
  max_le (max_le h1 h2) (max_le h3 (max_le h4 h5))

theorem firstCombinedCeiling_le_firstTotalCeiling_of_scale_and_core_bounds (C : RicciFlow.Surgery.ClosedBirthConstants) {Cs Cx Ccore Cu : ℝ}
    (hCs : Cs ≤ max Ccore Cu) (hCx : Cx ≤ Ccore) :
    firstCombinedCeiling C.C1 Cs Cx ≤ firstTotalCeiling C Ccore Cu :=
  (firstCombinedCeiling_le_firstCoreWindowCeiling_of_scale_and_core_bounds C hCs hCx).trans (firstCoreWindowCeiling_le_firstTotalCeiling C Ccore Cu)

theorem secondZerothOrderCeiling_le_secondTotalCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    secondZerothOrderCeiling C ≤ secondTotalCeiling C Ccore Cu :=
  le_max_left _ _

theorem secondCoreWindowCeiling_le_secondTotalCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    secondCoreWindowCeiling C Ccore Cu ≤ secondTotalCeiling C Ccore Cu :=
  le_max_right _ _

theorem secondScaleConstant_le_secondTotalCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    C.C2s ≤ secondTotalCeiling C Ccore Cu :=
  (le_max_left _ _).trans (secondZerothOrderCeiling_le_secondTotalCeiling C Ccore Cu)

theorem birth_constant_le_second_total_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    C.Cbirth ≤ secondTotalCeiling C Ccore Cu :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (secondZerothOrderCeiling_le_secondTotalCeiling C Ccore Cu)

theorem gradient_constant_le_second_total_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    (C.Cgrad : ℝ) ≤ secondTotalCeiling C Ccore Cu :=
  (Cgrad_le C Ccore Cu).trans (secondCoreWindowCeiling_le_secondTotalCeiling C Ccore Cu)

theorem second_comparison_constant_le_second_total_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    C.C2 ≤ secondTotalCeiling C Ccore Cu :=
  (C2_le C Ccore Cu).trans (secondCoreWindowCeiling_le_secondTotalCeiling C Ccore Cu)

theorem core_constant_le_second_total_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    Ccore ≤ secondTotalCeiling C Ccore Cu :=
  (core_constant_le_second_core_window_ceiling C Ccore Cu).trans (secondCoreWindowCeiling_le_secondTotalCeiling C Ccore Cu)

theorem window_constant_le_second_total_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    Cu ≤ secondTotalCeiling C Ccore Cu :=
  (window_constant_le_second_core_window_ceiling C Ccore Cu).trans (secondCoreWindowCeiling_le_secondTotalCeiling C Ccore Cu)

theorem additional_constant_le_second_total_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Cs₀ Cx Cu : ℝ) :
    Cx ≤ secondTotalCeiling C (Ccore Cs₀ Cx) Cu :=
  (additional_constant_le_second_core_window_ceiling C Cs₀ Cx Cu).trans (secondCoreWindowCeiling_le_secondTotalCeiling C _ Cu)

theorem one_le_second_total_ceiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu : ℝ) :
    1 ≤ secondTotalCeiling C Ccore Cu :=
  C.C2_ge_one.trans (second_comparison_constant_le_second_total_ceiling C Ccore Cu)

theorem secondTotalCeiling_le_of_forall_constants_le (C : RicciFlow.Surgery.ClosedBirthConstants) {Ccore Cu K : ℝ}
    (h1 : C.C2s ≤ K) (h2 : C.Cbirth ≤ K) (h3 : (C.Cgrad : ℝ) ≤ K) (h4 : C.C2 ≤ K)
    (h5 : Ccore ≤ K) (h6 : Cu ≤ K) : secondTotalCeiling C Ccore Cu ≤ K :=
  max_le (max_le h1 (max_le h2 h3)) (max_le h4 (max_le (max_le h5 h6) h3))

theorem secondCombinedCeiling_le_secondTotalCeiling_of_scale_and_core_bounds (C : RicciFlow.Surgery.ClosedBirthConstants) {Cs Cx Ccore Cu : ℝ}
    (hCs : Cs ≤ max Ccore Cu) (hCx : Cx ≤ Ccore) :
    secondCombinedCeiling C.C2 Cs Cx C.Cgrad ≤ secondTotalCeiling C Ccore Cu :=
  (secondCombinedCeiling_le_secondCoreWindowCeiling_of_scale_and_core_bounds C hCs hCx).trans (secondCoreWindowCeiling_le_secondTotalCeiling C Ccore Cu)

def p6C1 (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) : ℝ :=
  max (firstTotalCeiling C Ccore Cu) Cε

def p6C2 (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) : ℝ :=
  max (secondTotalCeiling C Ccore Cu) Cε

def p6Ctime (C : RicciFlow.Surgery.ClosedBirthConstants) (Cε : ℝ) : ℝ≥0 := max C.Ctime Cε.toNNReal

def p6Constant (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) : ℝ :=
  max (max (firstTotalCeiling C Ccore Cu) (secondTotalCeiling C Ccore Cu)) (max Cε (C.Ctime : ℝ))

theorem firstTotalCeiling_le_augmentedFirstCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) :
    firstTotalCeiling C Ccore Cu ≤ p6C1 C Ccore Cu Cε :=
  le_max_left _ _

theorem epsilon_le_augmentedFirstCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) :
    Cε ≤ p6C1 C Ccore Cu Cε :=
  le_max_right _ _

theorem secondTotalCeiling_le_augmentedSecondCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) :
    secondTotalCeiling C Ccore Cu ≤ p6C2 C Ccore Cu Cε :=
  le_max_left _ _

theorem epsilon_le_augmentedSecondCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) :
    Cε ≤ p6C2 C Ccore Cu Cε :=
  le_max_right _ _

theorem one_le_augmentedSecondCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) :
    1 ≤ p6C2 C Ccore Cu Cε :=
  (one_le_second_total_ceiling C Ccore Cu).trans (secondTotalCeiling_le_augmentedSecondCeiling C Ccore Cu Cε)

theorem timeConstant_le_augmentedTimeCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Cε : ℝ) :
    C.Ctime ≤ p6Ctime C Cε :=
  le_max_left _ _

theorem epsilon_toNNReal_le_augmentedTimeCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Cε : ℝ) :
    Cε.toNNReal ≤ p6Ctime C Cε :=
  le_max_right _ _

theorem p6_accommodate (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) :
    firstTotalCeiling C Ccore Cu ≤ p6C1 C Ccore Cu Cε ∧
      secondTotalCeiling C Ccore Cu ≤ p6C2 C Ccore Cu Cε ∧
      C.Ctime ≤ p6Ctime C Cε ∧ Cε ≤ p6C1 C Ccore Cu Cε ∧
      Cε ≤ p6C2 C Ccore Cu Cε ∧ Cε.toNNReal ≤ p6Ctime C Cε ∧
      1 ≤ p6C1 C Ccore Cu Cε ∧ 1 ≤ p6C2 C Ccore Cu Cε :=
  ⟨firstTotalCeiling_le_augmentedFirstCeiling C Ccore Cu Cε, secondTotalCeiling_le_augmentedSecondCeiling C Ccore Cu Cε,
    timeConstant_le_augmentedTimeCeiling C Cε, epsilon_le_augmentedFirstCeiling C Ccore Cu Cε,
    epsilon_le_augmentedSecondCeiling C Ccore Cu Cε, epsilon_toNNReal_le_augmentedTimeCeiling C Cε,
    (one_le_first_total_ceiling C Ccore Cu).trans (firstTotalCeiling_le_augmentedFirstCeiling C Ccore Cu Cε), one_le_augmentedSecondCeiling C Ccore Cu Cε⟩

theorem firstTotalCeiling_le_augmentedCombinedCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) :
    firstTotalCeiling C Ccore Cu ≤ p6Constant C Ccore Cu Cε :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem secondTotalCeiling_le_augmentedCombinedCeiling (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) :
    secondTotalCeiling C Ccore Cu ≤ p6Constant C Ccore Cu Cε :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem Ceps_le_p6Constant (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) :
    Cε ≤ p6Constant C Ccore Cu Cε :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem Ctime_le_p6Constant (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) :
    (C.Ctime : ℝ) ≤ p6Constant C Ccore Cu Cε :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem one_le_p6Constant (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) :
    1 ≤ p6Constant C Ccore Cu Cε :=
  (one_le_first_total_ceiling C Ccore Cu).trans (firstTotalCeiling_le_augmentedCombinedCeiling C Ccore Cu Cε)

theorem p6Constant_accommodates (C : RicciFlow.Surgery.ClosedBirthConstants) (Ccore Cu Cε : ℝ) :
    Cε ≤ p6Constant C Ccore Cu Cε ∧ Cε ≤ p6Constant C Ccore Cu Cε ∧
      Cε.toNNReal ≤ (p6Constant C Ccore Cu Cε).toNNReal ∧
      firstTotalCeiling C Ccore Cu ≤ p6Constant C Ccore Cu Cε ∧
      secondTotalCeiling C Ccore Cu ≤ p6Constant C Ccore Cu Cε ∧
      C.Ctime ≤ (p6Constant C Ccore Cu Cε).toNNReal :=
  ⟨Ceps_le_p6Constant C Ccore Cu Cε, Ceps_le_p6Constant C Ccore Cu Cε,
    Real.toNNReal_le_toNNReal (Ceps_le_p6Constant C Ccore Cu Cε),
    firstTotalCeiling_le_augmentedCombinedCeiling C Ccore Cu Cε,
    secondTotalCeiling_le_augmentedCombinedCeiling C Ccore Cu Cε, (by simpa using Real.toNNReal_le_toNNReal (Ctime_le_p6Constant C Ccore Cu Cε))⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ConstantsTable

end
