module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.OwnThresholdDerivatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.DiagonalDerivativePort
import all DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.OwnThresholdDerivatives
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialQualityTransport
import all DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.StepDerivative
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal Topology Pointwise

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery (quality_common_prefix_open_stage)
open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain (history_isPrefixOf_of_le)
open DifferentialGeometry.RicciFlow.Surgery (quality_prefix_stage)
open DifferentialGeometry.RicciFlow.Surgery (overlapCastPoint overlapCastPoint_heq)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (metricScalarAt_eq_of_heq)
open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial (derivative_bound_of_translated_germ)
open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial (own_threshold_native_tail_stageMetric)

theorem qcan_le_threshold {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {E B : ℝ}
    (L : History.PreparedSpatialState pBase C P g E B) :
    L.prepared.qcan ≤ L.prepared.Qall ∧ L.prepared.Qall ≤ (L.radius ^ 2)⁻¹ := by
  refine ⟨?_, L.threshold_le⟩
  apply le_trans ((le_max_left L.prepared.qcan L.prepared.qs).trans
    ((le_max_right 1 (max L.prepared.qcan L.prepared.qs)).trans L.prepared.Qbirth_ge))
  rw [L.prepared.Qall_eq]
  exact le_max_left _ _

theorem History.PreparedSpatial.PreparedSpatialStepRetention.time_derivative_on_old_native_tail_at_qcan
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {E B Bnext activation eta d εcut Dcut : ℝ} {mcut : ℕ}
    {L : PreparedSpatialState pBase C P g E B}
    {R : PreparedSpatialState pBase C P g B Bnext}
    (W : PreparedSpatialStepRetention L R d eta εcut Dcut mcut)
    (hLR : PreparedSpatialSuccessor L R activation eta d)
    (hshift : R.shift = L.history.time (Fin.last L.history.eventCount))
    (hoffset : R.offset = L.history.eventCount)
    (j : Fin (R.history.eventCount + 1)) (hj : L.offset ≤ j.val)
    (y : (R.history.stage j).Carrier)
    (s : ℝ) (hs : s ∈ Ico (R.history.time j) (R.history.toHistory.stageEndTime j))
    (hscalar : L.prepared.qcan < metricScalarAt (R.history.toHistory.stageMetric j s) y)
    (hstrict : R.history.time j < s) :
    |derivWithin (fun v => metricScalarAt (R.history.toHistory.stageMetric j v) y)
        (Iic s) s| ≤ C.Ctime * metricScalarAt (R.history.toHistory.stageMetric j s) y ^ 2 := by
  obtain ⟨k, hStage, hTime, hEnd, hMetric⟩ :=
    own_threshold_native_tail_stageMetric W hLR hshift hoffset j hj
  let z := overlapCastPoint hStage y
  have hPoint : HEq y z := (overlapCastPoint_heq hStage y).symm
  have hTimeK : s - L.shift ∈ Ico (W.oldNative.time k)
      (W.oldNative.toHistory.stageEndTime k) := by
    rw [hTime, hEnd] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hScalar := metricScalarAt_eq_of_heq hStage (hMetric s hs) hPoint
  have hScalarK : L.prepared.qcan <
      metricScalarAt (W.oldNative.toHistory.stageMetric k (s - L.shift)) z := by
    rw [← hScalar]
    exact hscalar
  have hBoth := W.oldNative_estimates.time_derivative_gradient_on_stage
    L.prepared.qcan_pos k (s - L.shift) hTimeK z hScalarK
  have hGerm : (fun v => metricScalarAt (R.history.toHistory.stageMetric j v) y) =ᶠ[𝓝 s]
      (fun v => metricScalarAt (W.oldNative.toHistory.stageMetric k (v - L.shift)) z) := by
    filter_upwards [Ioo_mem_nhds hstrict hs.2] with v hv
    exact metricScalarAt_eq_of_heq hStage (hMetric v ⟨hv.1.le, hv.2⟩) hPoint
  apply derivative_bound_of_translated_germ
    (g := fun w => metricScalarAt (W.oldNative.toHistory.stageMetric k w) z)
    (c := L.shift) hGerm
  apply hBoth.1
  rw [hTime] at hstrict
  linarith

theorem History.PreparedSpatialChain.scalar_time_derivative_at_native_threshold
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, PreparedSpatial.PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower)
    (Q : ℝ → ℝ)
    (hQ : ∀ v : ℝ, 0 ≤ v → ∃ m : ℕ, Surgery.preparedSpatialHorizon m ≤ v ∧ v < (3 : ℝ) ^ m ∧
      (S.state m).prepared.qcan ≤ Q v) :
    ∀ (n : ℕ) (v : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (z : ((F.tower.history n).toHistory.stageAt v).Carrier),
      (F.tower.history n).time ((F.tower.history n).toHistory.activeStage v) < (v : ℝ) →
      (v : ℝ) < (F.tower.history n).toHistory.horizon →
      Q v < metricScalarAt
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
      simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc, Set.mem_Ico] at hd
      simpa only [hj, H.stageEndTime_castSucc] using hd.2
  obtain ⟨m, hlow, hupp, hQm⟩ := hQ (v : ℝ) v.2.1
  let L := S.state m
  let J := (S.state (m + 1)).history.toHistory
  let K := (S.state (max (n + 1) (m + 1))).history.toHistory
  have hHK : H.IsPrefixOf K :=
    ((S.state (n + 1)).initial.restrict_isPrefixOf (S.observationTime n)).1.trans
      (History.PreparedSpatialChain.history_isPrefixOf_of_le S (n + 1) (max (n + 1) (m + 1))
        (le_max_left _ _))
  have hJK : J.IsPrefixOf K :=
    History.PreparedSpatialChain.history_isPrefixOf_of_le S (m + 1) (max (n + 1) (m + 1))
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
      _ = Surgery.preparedSpatialHorizon m := L.horizon_eq
      _ ≤ (v : ℝ) := hlow
  have hlastle : lastL ≤ k := by
    rw [← hkactive]
    exact J.le_activeStage vJ lastL hlastTime
  have hcount : L.history.eventCount ≤ k.val := hlastle
  have hk : L.offset ≤ k.val := by
    have hcountL := L.affine.count_eq
    omega
  let z := overlapCastPoint hstage y
  have hpoint : HEq y z := (overlapCastPoint_heq hstage y).symm
  let f : ℝ → ℝ := fun t => metricScalarAt (H.stageMetric j t) y
  let fJ : ℝ → ℝ := fun t => metricScalarAt (J.stageMetric k t) z
  have hGerm : f =ᶠ[𝓝 (v : ℝ)] fJ := by
    filter_upwards [hmetric] with t ht
    exact metricScalarAt_eq_of_heq hstage ht hpoint
  have hscalarJ : L.prepared.qcan < fJ v := by
    rw [← hGerm.eq_of_nhds]
    exact hQm.trans_lt hscalar
  have hbound := (W m).time_derivative_on_old_native_tail_at_qcan
    (S.successor m) (hshift m) (hoffset m) k hk z v ⟨hvk.1.le, hvk.2⟩ hscalarJ hvk.1
  change |derivWithin f (Iic (v : ℝ)) v| ≤ C.Ctime * f v ^ 2
  rw [hGerm.derivWithin_eq_of_nhds, hGerm.eq_of_nhds]
  exact hbound

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery

def TimeDerivativeSupplyAt {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (Q : ℝ → ℝ) (Ctime : ℝ≥0) : Prop :=
  (∀ n (j : Fin (F.tower.history n).eventCount)
      (y : ((F.tower.history n).stage j.castSucc).Carrier) (t : ℝ),
      t ∈ Ioo ((F.tower.history n).time j.castSucc) ((F.tower.history n).time j.succ) →
      Q t < ((F.tower.history n).toHistory.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => ((F.tower.history n).toHistory.event j).incoming.flow.scalar v y)
          (Iic t) t| ≤
        Ctime * ((F.tower.history n).toHistory.event j).incoming.flow.scalar t y ^ 2) ∧
  (∀ n (h : (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) <
        (F.tower.history n).horizon)
      (y : ((F.tower.history n).stage (Fin.last (F.tower.history n).eventCount)).Carrier)
      (t : ℝ),
      t ∈ Ioo ((F.tower.history n).time (Fin.last (F.tower.history n).eventCount))
        (F.tower.history n).horizon →
      Q t < ((F.tower.history n).finalSlab h).flow.scalar t y →
      |derivWithin (fun v => ((F.tower.history n).finalSlab h).flow.scalar v y) (Iic t) t| ≤
        Ctime * ((F.tower.history n).finalSlab h).flow.scalar t y ^ 2)

theorem timeDerivativeSupply_of_supplyAt {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {Q ρ : ℝ → ℝ} {Ctime : ℝ≥0}
    (h : TimeDerivativeSupplyAt F Q Ctime) (hle : ∀ t, Q t ≤ (ρ t ^ 2)⁻¹) :
    TimeDerivativeSupply F ρ Ctime :=
  ⟨fun n j y t ht hR => h.1 n j y t ht ((hle t).trans_lt hR),
    fun n hh y t ht hR => h.2 n hh y t ht ((hle t).trans_lt hR)⟩

theorem eventSlabsDerivative_of_supplyAt {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {Q : ℝ → ℝ} {Ctime : ℝ≥0}
    (h : TimeDerivativeSupplyAt F Q Ctime) (n : ℕ) (c : ℝ) (hc : ∀ t, Q t ≤ c)
    (k : Fin ((F.tower.history n).eventCount + 1)) :
    (F.tower.history n).EventSlabsDerivative Ctime c k :=
  fun j _ y t ht hR => h.1 n j y t ht ((hc t).trans_lt hR)

theorem timeDerivativeSupplyAt_of_diagonal {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (Q : ℝ → ℝ) (Ctime : ℝ≥0)
    (hdiag : ∀ (n : ℕ) (v : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (z : ((F.tower.history n).toHistory.stageAt v).Carrier),
      (F.tower.history n).time ((F.tower.history n).toHistory.activeStage v) < (v : ℝ) →
      (v : ℝ) < (F.tower.history n).toHistory.horizon →
      Q v < metricScalarAt ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage v) v) z →
      |derivWithin (fun t => metricScalarAt ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage v) t) z) (Iic (v : ℝ)) v| ≤
        Ctime * metricScalarAt ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage v) v) z ^ 2) :
    TimeDerivativeSupplyAt F Q Ctime := by
  constructor
  · intro n j y t ht hR
    let H : EventData.ObservedHistory.{u} := (F.tower.history n).toHistory
    have ht' : t ∈ Ioo (H.time j.castSucc) (H.time j.succ) := ht
    have hlt : t < H.horizon := ht'.2.trans_le (H.time_le_horizon_at _)
    let v : Icc (0 : ℝ) H.horizon :=
      ⟨t, (H.time_nonneg _).trans ht'.1.le, hlt.le⟩
    have hact : H.activeStage v = j.castSucc :=
      (H.mem_stageDomain_iff v j.castSucc).mp
        (H.mem_stageDomain_of_mem_Ioo (by simpa only [H.stageEndTime_castSucc] using ht'))
    have key : ∀ k (_ : H.activeStage v = k) (z : (H.stage k).Carrier), H.time k < (v : ℝ) →
        Q v < metricScalarAt (H.stageMetric k v) z →
        |derivWithin (fun s => metricScalarAt (H.stageMetric k s) z) (Iic (v : ℝ)) v| ≤
          Ctime * metricScalarAt (H.stageMetric k v) z ^ 2 := by
      intro k hk
      subst hk
      exact fun z h1 h2 => hdiag n v z h1 hlt h2
    have hmain := key j.castSucc hact y ht'.1
    simp only [EventData.ObservedHistory.stageMetric_castSucc_apply] at hmain
    exact hmain hR
  · intro n h y t ht hR
    let H : EventData.ObservedHistory.{u} := (F.tower.history n).toHistory
    have ht' : t ∈ Ioo (H.time (Fin.last H.eventCount)) H.horizon := ht
    let v : Icc (0 : ℝ) H.horizon :=
      ⟨t, (H.time_nonneg _).trans ht'.1.le, ht'.2.le⟩
    have hact : H.activeStage v = Fin.last H.eventCount :=
      (H.mem_stageDomain_iff v (Fin.last H.eventCount)).mp
        (H.mem_stageDomain_of_mem_Ioo (by simpa only [H.stageEndTime_last] using ht'))
    have key : ∀ k (_ : H.activeStage v = k) (z : (H.stage k).Carrier), H.time k < (v : ℝ) →
        Q v < metricScalarAt (H.stageMetric k v) z →
        |derivWithin (fun s => metricScalarAt (H.stageMetric k s) z) (Iic (v : ℝ)) v| ≤
          Ctime * metricScalarAt (H.stageMetric k v) z ^ 2 := by
      intro k hk
      subst hk
      exact fun z h1 h2 => hdiag n v z h1 ht'.2 h2
    have h' : H.time (Fin.last H.eventCount) < H.horizon := h
    have hmain := key (Fin.last H.eventCount) hact y ht'.1
    simp only [EventData.ObservedHistory.stageMetric_last_of_lt (h := h')] at hmain
    exact hmain hR

theorem timeDerivativeSupply_of_astra_threshold {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : History.PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, History.PreparedSpatial.PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower) (Q : ℝ → ℝ)
    (hQ : ∀ v : ℝ, 0 ≤ v → ∃ m : ℕ, preparedSpatialHorizon m ≤ v ∧ v < (3 : ℝ) ^ m ∧
      (S.state m).prepared.qcan ≤ Q v) :
    TimeDerivativeSupplyAt F Q C.Ctime :=
  timeDerivativeSupplyAt_of_diagonal F Q C.Ctime
    (History.PreparedSpatialChain.scalar_time_derivative_at_native_threshold S εcut Dcut mcut W
      hshift hoffset F hTower Q hQ)

theorem timeDerivativeSupply_of_astra_const_threshold {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : History.PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, History.PreparedSpatial.PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower) (c : ℝ)
    (hc : ∀ m, (S.state m).prepared.qcan ≤ c) :
    TimeDerivativeSupplyAt F (fun _ => c) C.Ctime :=
  timeDerivativeSupply_of_astra_threshold S εcut Dcut mcut W hshift hoffset F hTower
    (fun _ => c) fun v hv => by
      obtain ⟨m, h1, h2⟩ := History.PreparedSpatialChain.exists_geometric_open_band v hv
      exact ⟨m, h1, h2, hc m⟩

end DifferentialGeometry.RicciFlow.LongTime
