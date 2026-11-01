import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialQualityTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStepDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialQualityTransport
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStatePort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStepRetention
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffParameterGluing
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryExtension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPartition
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AccuracyDecay

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

open private quality_common_prefix_open_stage from DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialQualityTransport DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialQualityTransport
open DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain (history_isPrefixOf_of_le)
open DifferentialGeometry.RicciFlow.Surgery (quality_prefix_stage)
open private overlapCastPoint overlapCastPoint_heq from DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport
open DifferentialGeometry.RicciFlow.Surgery (metricScalarAt_eq_of_heq)

namespace PreparedSpatialChain
variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

private theorem state_neckRadius_compat
    (S : PreparedSpatialChain pBase C P g)
    (m n : ℕ) (hmn : m ≤ n) (t : ℝ) (ht : t ≤ preparedSpatialHorizon m) :
    (S.state n).parameters.neckRadius t = (S.state m).parameters.neckRadius t := by
  have hElt : ∀ k : ℕ, preparedSpatialHorizon k < preparedSpatialHorizon (k + 1) := by
    intro k
    cases k with
    | zero => norm_num [preparedSpatialHorizon]
    | succ k =>
      change (3 : ℝ) ^ k < (3 : ℝ) ^ (k + 1)
      exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self k)
  have hEge : ∀ k : ℕ, (k : ℝ) ≤ preparedSpatialHorizon (k + 1) := by
    intro k
    simpa only [preparedSpatialHorizon] using (nat_lt_three_pow k).le
  have hpast : ∀ k : ℕ, ∀ u : ℝ, u ≤ preparedSpatialHorizon k →
      ((S.state (k + 1)).parameters.delta u = (S.state k).parameters.delta u ∧
      (S.state (k + 1)).parameters.neckRadius u = (S.state k).parameters.neckRadius u ∧
      (S.state (k + 1)).parameters.protectedRadius u =
        (S.state k).parameters.protectedRadius u) :=
    fun k u hu => (S.successor k).parameters_past u hu
  exact (DifferentialGeometry.RicciFlow.LongTime.chain_compat preparedSpatialHorizon
    hElt (fun k => (S.state k).parameters) hpast m n hmn t ht).2.1

private theorem diagonal_neckRadius_eq_state
    {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g) (n : ℕ) (s : ℝ)
    (hs : s ≤ preparedSpatialHorizon n) :
    (CutoffParameters.diagonal (fun k => (S.observation k).parameters)).neckRadius s =
      (S.state n).parameters.neckRadius s := by
  change (S.state (Nat.ceil s + 1)).parameters.neckRadius s =
    (S.state n).parameters.neckRadius s
  have hceil : s ≤ preparedSpatialHorizon (Nat.ceil s + 1) :=
    (Nat.le_ceil s).trans (nat_lt_three_pow (Nat.ceil s)).le
  exact (state_neckRadius_compat S (Nat.ceil s + 1) (max n (Nat.ceil s + 1))
    (le_max_right _ _) s hceil).symm.trans
      (state_neckRadius_compat S n (max n (Nat.ceil s + 1)) (le_max_left _ _) s hs)

theorem exists_geometric_open_band (s : ℝ) (hs : 0 ≤ s) :
    ∃ m : ℕ, preparedSpatialHorizon m ≤ s ∧ s < (3 : ℝ) ^ m := by
  classical
  have hex : ∃ m : ℕ, s < (3 : ℝ) ^ m :=
    ⟨Nat.ceil s, (Nat.le_ceil s).trans_lt (nat_lt_three_pow (Nat.ceil s))⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℕ, s < (3 : ℝ) ^ m ∧
      ∀ k : ℕ, k < m → ¬ s < (3 : ℝ) ^ k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  refine ⟨m, ?_, hm⟩
  cases m with
  | zero => exact hs
  | succ k => exact le_of_not_gt (hmin k (Nat.lt_succ_self k))

end PreparedSpatialChain

theorem PreparedSpatialChain.scalar_time_derivative_at_diagonal_threshold
    {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower)
    (q : CutoffParameters) (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hdiagonal : ∀ v : ℝ, 0 ≤ v → q.neckRadius v =
      (CutoffParameters.diagonal (fun m => (S.observation m).parameters)).neckRadius v) :
    ∀ (n : ℕ) (v : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (z : ((F.tower.history n).toHistory.stageAt v).Carrier),
      (F.tower.history n).time ((F.tower.history n).toHistory.activeStage v) < (v : ℝ) →
      (v : ℝ) < (F.tower.history n).toHistory.horizon →
      (q.neckRadius v ^ 2)⁻¹ < metricScalarAt
        ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage v) v) z →
      |derivWithin (fun t => metricScalarAt
        ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage v) t) z) (Iic (v : ℝ)) v| ≤
        C.Ctime * metricScalarAt ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage v) v) z ^ 2 := by
  rw [hTower]
  intro n v y hage htop hscalar
  let H := (S.observation n).history.toHistory
  let j := H.activeStage v
  have hv : (v : ℝ) ∈ Ioo (H.time j) (H.stageEndTime j) := by
    refine ⟨hage, ?_⟩
    have hd := H.activeStage_mem v
    change (v : ℝ) ∈ H.stageDomain j at hd
    cases hj : j using Fin.lastCases with
    | last =>
      simp only [H.stageEndTime_last]
      exact htop
    | cast i =>
      rw [hj] at hd
      simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc, Set.mem_Ico] at hd
      simpa only [hj, H.stageEndTime_castSucc] using hd.2
  obtain ⟨m, hlow, hupp⟩ := PreparedSpatialChain.exists_geometric_open_band (v : ℝ) v.2.1
  let L := S.state m
  let J := (S.state (m + 1)).history.toHistory
  let K := (S.state (max (n + 1) (m + 1))).history.toHistory
  have hHK : H.IsPrefixOf K :=
    ((S.state (n + 1)).initial.restrict_isPrefixOf (S.observationTime n)).1.trans
      (Surgery.PreparedSpatialChain.history_isPrefixOf_of_le S (n + 1) (max (n + 1) (m + 1))
        (le_max_left _ _))
  have hJK : J.IsPrefixOf K :=
    Surgery.PreparedSpatialChain.history_isPrefixOf_of_le S (m + 1) (max (n + 1) (m + 1))
      (le_max_right _ _)
  have hvJ : (v : ℝ) < J.horizon := by
    change (v : ℝ) < (S.state (m + 1)).history.horizon
    rw [(S.state (m + 1)).horizon_eq]
    exact hupp
  obtain ⟨k, _, hstage, hvk, hmetric⟩ :=
    quality_common_prefix_open_stage hHK hJK j v hv hvJ
  let vJ : Icc (0 : ℝ) J.horizon := ⟨v, v.2.1, hvJ.le⟩
  have hkactive : J.activeStage vJ = k :=
    (J.mem_stageDomain_iff vJ k).mp (J.mem_stageDomain_of_mem_Ioo hvk)
  let lastL : Fin (J.eventCount + 1) :=
    (Fin.last L.history.eventCount).castLE (Nat.succ_le_succ (S.successor m).count_le)
  have hprefix := quality_prefix_stage (S.successor m).initial_prefix.1
    (S.successor m).count_le (Fin.last L.history.eventCount)
  have hlastTime : J.time lastL ≤ (v : ℝ) := by
    calc J.time lastL = L.history.time (Fin.last L.history.eventCount) := hprefix.1.symm
      _ ≤ L.history.horizon := L.history.time_le_horizon
      _ = preparedSpatialHorizon m := L.horizon_eq
      _ ≤ (v : ℝ) := hlow
  have hlastle : lastL ≤ k := by
    rw [← hkactive]
    exact J.le_activeStage vJ lastL hlastTime
  have hcount : L.history.eventCount ≤ k.val := hlastle
  have hk : L.offset ≤ k.val := by
    have hcountL := L.affine.count_eq
    omega
  have hE0 : 0 ≤ preparedSpatialHorizon m := by
    rw [← L.horizon_eq]
    exact L.history.horizon_nonneg
  have hqE : q.neckRadius (preparedSpatialHorizon m) = L.radius := by
    rw [hdiagonal _ hE0,
      PreparedSpatialChain.diagonal_neckRadius_eq_state S m _ le_rfl]
    exact L.radius_after _ le_rfl
  have hRad : q.neckRadius v ≤ L.radius :=
    (hanti hE0 v.2.1 hlow).trans_eq hqE
  have hqpos : 0 < q.neckRadius v := q.neckRadius_pos v v.2.1
  have hsq : q.neckRadius v ^ 2 ≤ L.radius ^ 2 :=
    pow_le_pow_left₀ hqpos.le hRad 2
  have hthreshold : (L.radius ^ 2)⁻¹ ≤ (q.neckRadius v ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hqpos) hsq
  let z := overlapCastPoint hstage y
  have hpoint : HEq y z := (overlapCastPoint_heq hstage y).symm
  let f : ℝ → ℝ := fun t => metricScalarAt (H.stageMetric j t) y
  let fJ : ℝ → ℝ := fun t => metricScalarAt (J.stageMetric k t) z
  have hGerm : f =ᶠ[𝓝 (v : ℝ)] fJ := by
    filter_upwards [hmetric] with t ht
    exact metricScalarAt_eq_of_heq hstage ht hpoint
  have hscalarJ : (L.radius ^ 2)⁻¹ < fJ v := by
    rw [← hGerm.eq_of_nhds]
    exact hthreshold.trans_lt hscalar
  have hbound := (W m).derivative_bound_on_old_native_tail
    (S.successor m) (hshift m) (hoffset m) k hk z v hvk hscalarJ
  change |derivWithin f (Iic (v : ℝ)) v| ≤ C.Ctime * f v ^ 2
  rw [hGerm.derivWithin_eq_of_nhds, hGerm.eq_of_nhds]
  exact hbound

end DifferentialGeometry.RicciFlow.Surgery
