import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualSequenceAndUniformRates
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RetainedEventWindowDriverResidualRates
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def retainedEventWindowDriverResidualUniformTimeBound (ε : ℝ) : ℝ≥0 :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} h.1 h.2)
  else 1

def retainedEventWindowDriverResidualUniformCoefficientBound (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} h.1 h.2))
  else 1

theorem one_le_retainedEventWindowDriverResidualUniformCoefficientBound (ε : ℝ) : 1 ≤ retainedEventWindowDriverResidualUniformCoefficientBound.{u} ε := by
  by_cases h : 0 < ε ∧ ε < 1 / 11
  · unfold retainedEventWindowDriverResidualUniformCoefficientBound
    rw [dite_eq_left h]
    exact (Classical.choose_spec
      (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} h.1 h.2))).2.1
  · unfold retainedEventWindowDriverResidualUniformCoefficientBound
    rw [dite_eq_right h]

def driverResidualUniformTimeBound (ε : ℝ) : ℝ≥0 :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} h.1 h.2)
  else 1

def driverResidualUniformCoefficientBound (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} h.1 h.2))
  else 1

theorem one_le_driverResidualUniformCoefficientBound (ε : ℝ) : 1 ≤ driverResidualUniformCoefficientBound.{u} ε := by
  by_cases h : 0 < ε ∧ ε < 1 / 11
  · unfold driverResidualUniformCoefficientBound
    rw [dite_eq_left h]
    exact (Classical.choose_spec
      (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} h.1 h.2))).2.1
  · unfold driverResidualUniformCoefficientBound
    rw [dite_eq_right h]

def ctSeq (ε : ℝ) : ℝ≥0 :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (RetainedCoreHistory.hnotK_seq_a0.{u} h.1 h.2)
  else 1

def csSeq (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (Classical.choose_spec (RetainedCoreHistory.hnotK_seq_a0.{u} h.1 h.2))
  else 1

theorem one_le_csSeq (ε : ℝ) : 1 ≤ csSeq.{u} ε := by
  by_cases h : 0 < ε ∧ ε < 1 / 11
  · unfold csSeq
    rw [dite_eq_left h]
    exact (Classical.choose_spec
      (Classical.choose_spec (RetainedCoreHistory.hnotK_seq_a0.{u} h.1 h.2))).2.1
  · unfold csSeq
    rw [dite_eq_right h]

def jointDriverResidualUniformCoefficientBound (ε : ℝ) : ℝ := max (max (retainedEventWindowDriverResidualUniformCoefficientBound.{u} ε) (driverResidualUniformCoefficientBound.{u} ε)) (csSeq.{u} ε)

def jointDriverResidualUniformTimeBound (ε : ℝ) : ℝ≥0 := max (max (retainedEventWindowDriverResidualUniformTimeBound.{u} ε) (driverResidualUniformTimeBound.{u} ε)) (ctSeq.{u} ε)

theorem one_le_jointDriverResidualUniformCoefficientBound (ε : ℝ) : 1 ≤ jointDriverResidualUniformCoefficientBound.{u} ε :=
  (one_le_retainedEventWindowDriverResidualUniformCoefficientBound.{u} ε).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem retainedEventWindowDriverResidualUniformCoefficientBound_le_joint_bound (ε : ℝ) : retainedEventWindowDriverResidualUniformCoefficientBound.{u} ε ≤ jointDriverResidualUniformCoefficientBound.{u} ε :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem driverResidualUniformCoefficientBound_le_joint_bound (ε : ℝ) : driverResidualUniformCoefficientBound.{u} ε ≤ jointDriverResidualUniformCoefficientBound.{u} ε :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem sequenceRateDriverResidualUniformCoefficientBound_le_joint_bound (ε : ℝ) : csSeq.{u} ε ≤ jointDriverResidualUniformCoefficientBound.{u} ε := le_max_right _ _

theorem retainedEventWindowDriverResidualUniformTimeBound_le_joint_bound (ε : ℝ) : retainedEventWindowDriverResidualUniformTimeBound.{u} ε ≤ jointDriverResidualUniformTimeBound.{u} ε :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem driverResidualUniformTimeBound_le_joint_bound (ε : ℝ) : driverResidualUniformTimeBound.{u} ε ≤ jointDriverResidualUniformTimeBound.{u} ε :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem sequenceRateDriverResidualUniformTimeBound_le_joint_bound (ε : ℝ) : ctSeq.{u} ε ≤ jointDriverResidualUniformTimeBound.{u} ε := le_max_right _ _

theorem uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate_and_joint_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h1 : jointDriverResidualUniformCoefficientBound.{u} ε ≤ C1) (h2 : jointDriverResidualUniformCoefficientBound.{u} ε ≤ C2) (h3 : jointDriverResidualUniformTimeBound.{u} ε ≤ Ctime)
    (h : DriverResidualEstimateWithRetainedEventWindowWithSequenceRates F q records ε C1 C2 Ctime T₀ Qt) :
    DriverResidualEstimateWithRetainedEventWindowWithUniformRates F q records ε C1 C2 Ctime T₀ Qt := by
  obtain ⟨-, -, hs⟩ := Classical.choose_spec (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε'))
  have k1 : Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε')) ≤ C1 := by
    have e : retainedEventWindowDriverResidualUniformCoefficientBound.{u} ε =
        Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε')) := by
      unfold retainedEventWindowDriverResidualUniformCoefficientBound; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (retainedEventWindowDriverResidualUniformCoefficientBound_le_joint_bound.{u} ε).trans h1
  have k2 : Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε')) ≤ C2 := by
    have e : retainedEventWindowDriverResidualUniformCoefficientBound.{u} ε =
        Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε')) := by
      unfold retainedEventWindowDriverResidualUniformCoefficientBound; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (retainedEventWindowDriverResidualUniformCoefficientBound_le_joint_bound.{u} ε).trans h2
  have k3 : Classical.choose (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε') ≤ Ctime := by
    have e : retainedEventWindowDriverResidualUniformTimeBound.{u} ε = Classical.choose (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε') := by
      unfold retainedEventWindowDriverResidualUniformTimeBound; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (retainedEventWindowDriverResidualUniformTimeBound_le_joint_bound.{u} ε).trans h3
  exact hs k1 k2 k3 h

theorem uniformDriverResidualEstimate_of_sequenceRateEstimate_and_joint_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h1 : jointDriverResidualUniformCoefficientBound.{u} ε ≤ C1) (h2 : jointDriverResidualUniformCoefficientBound.{u} ε ≤ C2) (h3 : jointDriverResidualUniformTimeBound.{u} ε ≤ Ctime)
    (h : DriverResidualEstimateWithSequenceRates F q records ε C1 C2 Ctime T₀ Qt) :
    DriverResidualEstimateWithUniformRates F q records ε C1 C2 Ctime T₀ Qt := by
  obtain ⟨-, -, hs⟩ := Classical.choose_spec (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε'))
  have k1 : Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε')) ≤ C1 := by
    have e : driverResidualUniformCoefficientBound.{u} ε =
        Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε')) := by
      unfold driverResidualUniformCoefficientBound; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (driverResidualUniformCoefficientBound_le_joint_bound.{u} ε).trans h1
  have k2 : Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε')) ≤ C2 := by
    have e : driverResidualUniformCoefficientBound.{u} ε =
        Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε')) := by
      unfold driverResidualUniformCoefficientBound; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (driverResidualUniformCoefficientBound_le_joint_bound.{u} ε).trans h2
  have k3 : Classical.choose (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε') ≤ Ctime := by
    have e : driverResidualUniformTimeBound.{u} ε = Classical.choose (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε') := by
      unfold driverResidualUniformTimeBound; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (driverResidualUniformTimeBound_le_joint_bound.{u} ε).trans h3
  exact hs k1 k2 k3 h

end DifferentialGeometry.RicciFlow.LongTime
