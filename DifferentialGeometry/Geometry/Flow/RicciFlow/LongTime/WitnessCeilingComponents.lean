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

def ctRX (ε : ℝ) : ℝ≥0 :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} h.1 h.2)
  else 1

def csRX (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} h.1 h.2))
  else 1

theorem one_le_csRX (ε : ℝ) : 1 ≤ csRX.{u} ε := by
  by_cases h : 0 < ε ∧ ε < 1 / 11
  · unfold csRX
    rw [dite_eq_left h]
    exact (Classical.choose_spec
      (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} h.1 h.2))).2.1
  · unfold csRX
    rw [dite_eq_right h]

def ctDJ (ε : ℝ) : ℝ≥0 :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} h.1 h.2)
  else 1

def csDJ (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} h.1 h.2))
  else 1

theorem one_le_csDJ (ε : ℝ) : 1 ≤ csDJ.{u} ε := by
  by_cases h : 0 < ε ∧ ε < 1 / 11
  · unfold csDJ
    rw [dite_eq_left h]
    exact (Classical.choose_spec
      (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} h.1 h.2))).2.1
  · unfold csDJ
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

def csHNR (ε : ℝ) : ℝ := max (max (csRX.{u} ε) (csDJ.{u} ε)) (csSeq.{u} ε)

def ctHNR (ε : ℝ) : ℝ≥0 := max (max (ctRX.{u} ε) (ctDJ.{u} ε)) (ctSeq.{u} ε)

theorem one_le_csHNR (ε : ℝ) : 1 ≤ csHNR.{u} ε :=
  (one_le_csRX.{u} ε).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem csRX_le_csHNR (ε : ℝ) : csRX.{u} ε ≤ csHNR.{u} ε :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem csDJ_le_csHNR (ε : ℝ) : csDJ.{u} ε ≤ csHNR.{u} ε :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem csSeq_le_csHNR (ε : ℝ) : csSeq.{u} ε ≤ csHNR.{u} ε := le_max_right _ _

theorem ctRX_le_ctHNR (ε : ℝ) : ctRX.{u} ε ≤ ctHNR.{u} ε :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem ctDJ_le_ctHNR (ε : ℝ) : ctDJ.{u} ε ≤ ctHNR.{u} ε :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem ctSeq_le_ctHNR (ε : ℝ) : ctSeq.{u} ε ≤ ctHNR.{u} ε := le_max_right _ _

theorem drvResE_RX_of_joint_witness_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h1 : csHNR.{u} ε ≤ C1) (h2 : csHNR.{u} ε ≤ C2) (h3 : ctHNR.{u} ε ≤ Ctime)
    (h : DriverResidualEstimateWithRetainedEventWindowWithSequenceRates F q records ε C1 C2 Ctime T₀ Qt) :
    DriverResidualEstimateWithRetainedEventWindowWithUniformRates F q records ε C1 C2 Ctime T₀ Qt := by
  obtain ⟨-, -, hs⟩ := Classical.choose_spec (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε'))
  have k1 : Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε')) ≤ C1 := by
    have e : csRX.{u} ε =
        Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε')) := by
      unfold csRX; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (csRX_le_csHNR.{u} ε).trans h1
  have k2 : Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε')) ≤ C2 := by
    have e : csRX.{u} ε =
        Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε')) := by
      unfold csRX; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (csRX_le_csHNR.{u} ε).trans h2
  have k3 : Classical.choose (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε') ≤ Ctime := by
    have e : ctRX.{u} ε = Classical.choose (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε') := by
      unfold ctRX; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (ctRX_le_ctHNR.{u} ε).trans h3
  exact hs k1 k2 k3 h

theorem drvResE_DJ_of_joint_witness_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h1 : csHNR.{u} ε ≤ C1) (h2 : csHNR.{u} ε ≤ C2) (h3 : ctHNR.{u} ε ≤ Ctime)
    (h : DriverResidualEstimateWithSequenceRates F q records ε C1 C2 Ctime T₀ Qt) :
    DriverResidualEstimateWithUniformRates F q records ε C1 C2 Ctime T₀ Qt := by
  obtain ⟨-, -, hs⟩ := Classical.choose_spec (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε'))
  have k1 : Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε')) ≤ C1 := by
    have e : csDJ.{u} ε =
        Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε')) := by
      unfold csDJ; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (csDJ_le_csHNR.{u} ε).trans h1
  have k2 : Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε')) ≤ C2 := by
    have e : csDJ.{u} ε =
        Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε')) := by
      unfold csDJ; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (csDJ_le_csHNR.{u} ε).trans h2
  have k3 : Classical.choose (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε') ≤ Ctime := by
    have e : ctDJ.{u} ε = Classical.choose (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε') := by
      unfold ctDJ; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (ctDJ_le_ctHNR.{u} ε).trans h3
  exact hs k1 k2 k3 h

end DifferentialGeometry.RicciFlow.LongTime
