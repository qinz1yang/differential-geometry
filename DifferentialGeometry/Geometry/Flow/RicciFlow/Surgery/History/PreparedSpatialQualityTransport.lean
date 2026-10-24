import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.WithTop
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.AffineHistoryParabolicBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialRecentCutoff
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStatePort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryExtension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryIdentities
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPartition
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPresentation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem quality_prefix_stage
    {H K : ObservedHistory.{u}} (hp : H.IsPrefixOf K)
    (hn : H.eventCount ≤ K.eventCount) (j : Fin (H.eventCount + 1)) :
    H.time j = K.time (j.castLE (Nat.succ_le_succ hn)) ∧
    H.stage j = K.stage (j.castLE (Nat.succ_le_succ hn)) ∧
    (∀ t ∈ H.stageDomain j, t ∈ K.stageDomain (j.castLE (Nat.succ_le_succ hn))) ∧
    ∀ t ∈ H.stageDomain j,
      HEq (H.stageMetric j t) (K.stageMetric (j.castLE (Nat.succ_le_succ hn)) t) := by
  let a : Icc (0 : ℝ) K.horizon := ⟨H.horizon, H.horizon_nonneg, hp.horizon_le⟩
  let R := hp.presentation.symm
  let k : Fin ((K.restrict a).eventCount + 1) :=
    Fin.cast (congrArg (· + 1) R.count_eq) j
  have ht : H.time j = K.time (j.castLE (Nat.succ_le_succ hn)) := R.time_eq j
  have hstage : H.stage j = K.stage (j.castLE (Nat.succ_le_succ hn)) := R.stage_eq j
  have hdom (t : ℝ) (ht : t ∈ H.stageDomain j) : t ∈ (K.restrict a).stageDomain k := by
    rw [← R.stageDomain_eq j]
    exact ht
  refine ⟨ht, hstage, ?_, ?_⟩
  · intro t ht
    exact K.restrict_stageDomain_subset a k (hdom t ht)
  · intro t ht
    exact (R.metric_heq j t ht).trans (K.restrict_stageMetric a k t (hdom t ht))

private theorem quality_prefix_count
    {H K : ObservedHistory.{u}} (hp : H.IsPrefixOf K) : H.eventCount ≤ K.eventCount := by
  rw [← hp.presentation.count_eq]
  exact Nat.le_of_lt_succ
    (K.activeStage ⟨H.horizon, H.horizon_nonneg, hp.horizon_le⟩).isLt

private theorem quality_common_prefix_open_stage
    {H J K : ObservedHistory.{u}} (hH : H.IsPrefixOf K) (hJ : J.IsPrefixOf K)
    (j : Fin (H.eventCount + 1)) (s : ℝ)
    (hs : s ∈ Ioo (H.time j) (H.stageEndTime j)) (hsJ : s < J.horizon) :
    ∃ k : Fin (J.eventCount + 1), k.val = j.val ∧ H.stage j = J.stage k ∧
      s ∈ Ioo (J.time k) (J.stageEndTime k) ∧
      ∀ᶠ t in 𝓝 s, HEq (H.stageMetric j t) (J.stageMetric k t) := by
  have hs0 : 0 ≤ s := (H.time_nonneg j).trans hs.1.le
  have hsH : s ≤ H.horizon := hs.2.le.trans (H.stageEndTime_le_horizon j)
  let tH : Icc (0 : ℝ) H.horizon := ⟨s, hs0, hsH⟩
  let tJ : Icc (0 : ℝ) J.horizon := ⟨s, hs0, hsJ.le⟩
  let tK : Icc (0 : ℝ) K.horizon := ⟨s, hs0, hsH.trans hH.horizon_le⟩
  let k := J.activeStage tJ
  let hn := quality_prefix_count hH
  let hm := quality_prefix_count hJ
  have hHD := quality_prefix_stage hH hn j
  have hJD := quality_prefix_stage hJ hm k
  have hHactive : K.activeStage tK = j.castLE (Nat.succ_le_succ hn) :=
    (K.mem_stageDomain_iff tK _).mp
      (hHD.2.2.1 s (H.mem_stageDomain_of_mem_Ioo hs))
  have hJactive : K.activeStage tK = k.castLE (Nat.succ_le_succ hm) :=
    (K.mem_stageDomain_iff tK _).mp (hJD.2.2.1 s (J.activeStage_mem tJ))
  have hindex : j.castLE (Nat.succ_le_succ hn) = k.castLE (Nat.succ_le_succ hm) :=
    hHactive.symm.trans hJactive
  have hkval : k.val = j.val := (congrArg Fin.val hindex).symm
  have htime : H.time j = J.time k :=
    hHD.1.trans ((congrArg K.time hindex).trans hJD.1.symm)
  have hstage : H.stage j = J.stage k :=
    hHD.2.1.trans ((congrArg K.stage hindex).trans hJD.2.1.symm)
  have hsk : s ∈ Ioo (J.time k) (J.stageEndTime k) := by
    refine ⟨by rw [← htime]; exact hs.1, ?_⟩
    have hd := J.activeStage_mem tJ
    change s ∈ J.stageDomain k at hd
    clear_value k
    cases k using Fin.lastCases with
    | last => simpa only [J.stageEndTime_last] using hsJ
    | cast i =>
      simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc, mem_Ico] at hd
      simpa only [J.stageEndTime_castSucc] using hd.2
  refine ⟨k, hkval, hstage, hsk, ?_⟩
  filter_upwards [Ioo_mem_nhds hs.1 hs.2, Ioo_mem_nhds hsk.1 hsk.2] with t htH htJ
  have hmetricH := hHD.2.2.2 t (H.mem_stageDomain_of_mem_Ioo htH)
  have hmetricJ := hJD.2.2.2 t (J.mem_stageDomain_of_mem_Ioo htJ)
  rw [hindex] at hmetricH
  exact hmetricH.trans hmetricJ.symm

namespace PreparedSpatialChain
variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}
  (S : PreparedSpatialChain pBase C P g)

private theorem quality_nat_le_horizon (m : ℕ) : (m : ℝ) ≤ preparedSpatialHorizon m := by
  cases m with
  | zero => simp [preparedSpatialHorizon]
  | succ m =>
    have hh : m < (3 : ℕ) ^ m := by exact_mod_cast nat_lt_three_pow m
    have hh' := Nat.succ_le_of_lt hh
    change ((m + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ m
    exact_mod_cast hh'

open DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain (activation)
open DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain (activation_strictMono)

end PreparedSpatialChain
end DifferentialGeometry.RicciFlow.Surgery
