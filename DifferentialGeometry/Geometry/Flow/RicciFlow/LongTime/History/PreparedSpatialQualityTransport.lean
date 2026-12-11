module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.WithTop
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.AffineHistoryParabolicBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialQualityTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain

public section

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain
universe u


variable {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
  {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
  (S : PreparedSpatialChain pBase C P g)

theorem history_isPrefixOf_of_le (m n : ℕ) (hmn : m ≤ n) :
    (S.state m).history.toHistory.IsPrefixOf (S.state n).history.toHistory := by
  induction n, hmn using Nat.le_induction with
  | base => exact EventData.ObservedHistory.IsPrefixOf.refl _
  | succ n _ ih => exact ih.trans (S.successor n).initial_prefix.1

private theorem quality_state_records (m n : ℕ) (hmn : m ≤ n)
    (i : Fin (S.state m).history.eventCount) :
    HEq ((S.state n).records (i.castLE (monotone_nat_of_le_succ (fun n => (S.successor n).count_le) hmn))).nominalRadius
      ((S.state m).records i).nominalRadius ∧
    HEq ((S.state n).records (i.castLE (monotone_nat_of_le_succ (fun n => (S.successor n).count_le) hmn))).delta
      ((S.state m).records i).delta ∧
    HEq ((S.state n).records (i.castLE (monotone_nat_of_le_succ (fun n => (S.successor n).count_le) hmn))).order
      ((S.state m).records i).order ∧
    HEq ((S.state n).records (i.castLE (monotone_nat_of_le_succ (fun n => (S.successor n).count_le) hmn))).neck
      ((S.state m).records i).neck ∧
    HEq ((S.state n).records (i.castLE (monotone_nat_of_le_succ (fun n => (S.successor n).count_le) hmn))).static
      ((S.state m).records i).static := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | succ n hmn ih =>
    have hh := (S.successor n).records_preserved (i.castLE (monotone_nat_of_le_succ (fun n => (S.successor n).count_le) hmn))
    exact ⟨hh.1.trans ih.1, hh.2.1.trans ih.2.1, hh.2.2.1.trans ih.2.2.1,
      hh.2.2.2.1.trans ih.2.2.2.1, hh.2.2.2.2.trans ih.2.2.2.2⟩

open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain (activation)
open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain (activation_strictMono)

private theorem quality_radius_lower_on_next_band (m k : ℕ) (hmk : m + 1 ≤ k)
    (t : ℝ) (hleft : Surgery.preparedSpatialHorizon m ≤ t) (hright : t ≤ activation (m + 1)) :
    (S.state (m + 1)).radius ≤ (S.state k).parameters.neckRadius t := by
  induction k, hmk using Nat.le_induction with
  | base =>
    by_cases hlate : activation m < t
    · exact le_of_eq ((S.successor m).radius_after_activation t hlate).symm
    · rw [(S.successor m).radius_before_activation t (le_of_not_gt hlate),
        (S.state m).radius_after t hleft]
      exact (S.successor m).radius_le
  | succ k hmk ih =>
    rw [(S.successor k).radius_before_activation t
      (hright.trans (activation_strictMono.monotone hmk))]
    exact ih

private theorem quality_native_birth_block
    (hoffset : ∀ n, (S.state (n + 1)).offset = (S.state n).history.eventCount)
    (m : ℕ) (i : Fin (S.state (m + 1)).native.eventCount) :
    let s := (S.state (m + 1)).native.time i.succ + (S.state (m + 1)).shift
    s ∈ Ioc (Surgery.preparedSpatialHorizon m) ((3 : ℝ) ^ m) := by
  let L := S.state m
  let R := S.state (m + 1)
  let j := R.affine.eventIndex i
  have ht : R.history.time j.succ = R.native.time i.succ + R.shift := by
    have hh := R.affine.stageIndex_time i.succ
    rw [R.affine.stageIndex_succ] at hh
    exact hh
  change Surgery.preparedSpatialHorizon m < R.native.time i.succ + R.shift ∧
    R.native.time i.succ + R.shift ≤ (3 : ℝ) ^ m
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have hp := (S.successor m).initial_prefix.1
    let a : Icc (0 : ℝ) R.history.horizon :=
      ⟨L.history.horizon, L.history.horizon_nonneg, hp.horizon_le⟩
    have hreach : R.history.time j.succ ≤ (a : ℝ) := by
      rw [ht]
      exact (le_of_not_gt hnot).trans_eq L.horizon_eq.symm
    have hidx := (R.history.toHistory.event_reached_iff a j).mp hreach
    have hcount : (R.history.restrict a).eventCount = L.history.eventCount :=
      hp.presentation.count_eq
    change j.val < (R.history.restrict a).eventCount at hidx
    rw [hcount] at hidx
    change R.offset + i.val < L.history.eventCount at hidx
    have hoff : R.offset = L.history.eventCount := hoffset m
    omega
  · rw [← ht]
    exact (R.history.toHistory.time_le_horizon_at j.succ).trans_eq R.horizon_eq

private theorem quality_observation_record_of_state
    (m n : ℕ) (hmn : m ≤ n)
    (i : Fin (S.state (m + 1)).history.eventCount)
    (htime : (S.state (m + 1)).history.time i.succ ≤ (n : ℝ)) :
    ∃ j : Fin (S.observation n).history.eventCount,
      j.val = i.val ∧
      (S.observation n).history.time j.succ = (S.state (m + 1)).history.time i.succ ∧
      HEq ((S.observation n).records j).nominalRadius ((S.state (m + 1)).records i).nominalRadius ∧
      HEq ((S.observation n).records j).delta ((S.state (m + 1)).records i).delta ∧
      HEq ((S.observation n).records j).order ((S.state (m + 1)).records i).order ∧
      HEq ((S.observation n).records j).neck ((S.state (m + 1)).records i).neck ∧
      HEq ((S.observation n).records j).static ((S.state (m + 1)).records i).static := by
  let H := (S.state (n + 1)).history
  let a := S.observationTime n
  let hn := monotone_nat_of_le_succ (fun n => (S.successor n).count_le)
      (Nat.succ_le_succ hmn)
  let k : Fin H.eventCount := i.castLE hn
  have htimeK : (S.state (m + 1)).history.time i.succ = H.time k.succ :=
    (Surgery.quality_prefix_stage (S.history_isPrefixOf_of_le (m + 1) (n + 1)
      (Nat.succ_le_succ hmn)) hn i.succ).1
  have hreach : k.val < (H.restrict a).eventCount :=
    (H.toHistory.event_reached_iff a k).mp (htimeK.symm.trans_le htime)
  let j : Fin (S.observation n).history.eventCount := ⟨k.val, hreach⟩
  have hrest := H.restrictRecords_preserves a (S.state (n + 1)).records j
  have hfull := S.quality_state_records (m + 1) (n + 1) (Nat.succ_le_succ hmn) i
  refine ⟨j, rfl, ?_, hrest.1.trans hfull.1, hrest.2.1.trans hfull.2.1,
    hrest.2.2.1.trans hfull.2.2.1, hrest.2.2.2.1.trans hfull.2.2.2.1,
    hrest.2.2.2.2.trans hfull.2.2.2.2⟩
  exact htimeK.symm

private theorem quality_nat_le_horizon (m : ℕ) : (m : ℝ) ≤ Surgery.preparedSpatialHorizon m := by
  cases m with
  | zero => simp [Surgery.preparedSpatialHorizon]
  | succ m =>
    have hh : m < (3 : ℕ) ^ m := by exact_mod_cast DifferentialGeometry.Analysis.Calculus.nat_lt_three_pow m
    have hh' := Nat.succ_le_of_lt hh
    change ((m + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ m
    exact_mod_cast hh'


end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain
