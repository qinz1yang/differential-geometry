module

public import DifferentialGeometry.Analysis.SpecialFunctions.Pow.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VolumeBridgeLateHist
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Metric.PullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionCompatibleFlows
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ReducedAction
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Topology.LocallyConstant.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.SmoothExtension
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Metric.Noncollapsing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionBackwardStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryHorizonExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryExtendAt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VolumeBridgeMain

public section

section VolumeBridgeEarly

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem flowVolume_le_of_anti {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)) {c a t T : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hat : a ≤ t) (htT : t ≤ T)
    (hanti : AntitoneOn (fun t => flowVolume S t * (t + c) ^ (-(3 / 2 : ℝ))) D.carrier)
    (haD : a ∈ D.carrier) (htD : t ∈ D.carrier) :
    flowVolume S t ≤ flowVolume S a * ((T + c) ^ (3 / 2 : ℝ) / c ^ (3 / 2 : ℝ)) := by
  have h := hanti haD htD hat
  have hp1 : 0 < t + c := by linarith
  have hp2 : 0 < a + c := by linarith
  simp only [Real.rpow_neg hp1.le, Real.rpow_neg hp2.le] at h
  have hd : flowVolume S t / (t + c) ^ (3 / 2 : ℝ) ≤ flowVolume S a / (a + c) ^ (3 / 2 : ℝ) := by
    simpa [div_eq_mul_inv] using h
  exact DifferentialGeometry.Analysis.vol_le_of_normalized hc ha hat htT ENNReal.toReal_nonneg ENNReal.toReal_nonneg hd

theorem history_slice_bound (H : EventData.ObservedHistory.{u}) {c : ℝ} (hc : 0 < c)
    (hlt : H.time (Fin.last H.eventCount) < H.horizon)
    (hRev : ∀ i : Fin H.eventCount, ∀ t ∈ Ioo (H.time i.castSucc) (H.time i.succ), ∀ x,
      -(3 / (2 * (t + c))) ≤ metricScalarAt ((H.event i).incoming.flow.metric t) x)
    (hRfin : ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) H.horizon, ∀ x,
      -(3 / (2 * (t + c))) ≤ metricScalarAt ((H.finalSlab hlt).flow.metric t) x)
    (t : ℝ) (j : Fin (H.eventCount + 1)) (hj : H.time j ≤ t) (hth : t ≤ H.horizon)
    (hnext : ∀ i : Fin H.eventCount, j = i.castSucc → t < H.time i.succ) :
    (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage j).Carrier (H.stageMetric j t) univ).toReal ≤
      (∑ k : Fin (H.eventCount + 1),
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage k).Carrier (H.initialMetric k) univ).toReal) *
        ((H.horizon + c) ^ (3 / 2 : ℝ) / c ^ (3 / 2 : ℝ)) := by
  have hnn : ∀ k : Fin (H.eventCount + 1),
      0 ≤ (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage k).Carrier (H.initialMetric k) univ).toReal :=
    fun k => ENNReal.toReal_nonneg
  have hsum : ∀ k : Fin (H.eventCount + 1),
      (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage k).Carrier (H.initialMetric k) univ).toReal ≤
      ∑ k : Fin (H.eventCount + 1),
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage k).Carrier (H.initialMetric k) univ).toReal :=
    fun k => Finset.single_le_sum (f := fun k => (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage k).Carrier
      (H.initialMetric k) univ).toReal) (fun k _ => hnn k) (Finset.mem_univ k)
  have hK : 0 ≤ (H.horizon + c) ^ (3 / 2 : ℝ) / c ^ (3 / 2 : ℝ) := by
    have : 0 ≤ H.horizon := H.horizon_nonneg
    positivity
  have hfin_nn : ∀ {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (m : Q.Metric),
      0 ≤ (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier m univ).toReal := fun _ => ENNReal.toReal_nonneg
  refine Fin.lastCases ?_ ?_ j hj hnext
  · intro hj hnext
    rw [EventData.ObservedHistory.stageMetric_last_of_lt (H := H) (h := hlt) t]
    have ha := H.time_nonneg (Fin.last H.eventCount)
    have hanti := flowVolume_normalized_antitone (H.finalSlab hlt).flow (H.finalSlab hlt).equation
      (c := c) (convex_Icc _ _) (by
        change interior (Icc _ _) ⊆ Ioo _ _
        rw [interior_Icc])
      (fun s hs => by have := hs.1; linarith)
      (fun s hs x => by rw [solution_scalar_eq]; exact hRfin s hs x)
    have h := flowVolume_le_of_anti (H.finalSlab hlt).flow hc ha hj hth hanti
      (show H.time (Fin.last H.eventCount) ∈ Icc _ _ from ⟨le_rfl, hlt.le⟩)
      (show t ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon from ⟨hj, hth⟩)
    have hi := H.final_initial hlt
    change (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel _ ((H.finalSlab hlt).flow.metric t) univ).toReal ≤ _ at h
    change _ ≤ (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel _ ((H.finalSlab hlt).flow.metric (H.time (Fin.last H.eventCount))) univ).toReal * _ at h
    rw [hi] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hsum _) hK)
  · intro i hj hnext
    have hti := hnext i rfl
    rw [EventData.ObservedHistory.stageMetric_castSucc]
    have ha := H.time_nonneg i.castSucc
    have hanti := flowVolume_normalized_antitone (H.event i).incoming.flow (H.event i).incoming.equation
      (c := c) (convex_Ico _ _) (by
        change interior (Ico _ _) ⊆ Ioo _ _
        rw [interior_Ico])
      (fun s hs => by have := hs.1; linarith)
      (fun s hs x => by rw [solution_scalar_eq]; exact hRev i s hs x)
    have h := flowVolume_le_of_anti (H.event i).incoming.flow hc ha hj hth hanti
      (show H.time i.castSucc ∈ Ico _ _ from ⟨le_rfl, (H.event i).incoming.lt⟩)
      (show t ∈ Ico (H.time i.castSucc) (H.time i.succ) from ⟨hj, hti⟩)
    have hi := H.event_initial i
    change (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel _ ((H.event i).incoming.flow.metric t) univ).toReal ≤ _ at h
    change _ ≤ (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel _ ((H.event i).incoming.flow.metric (H.time i.castSucc)) univ).toReal * _ at h
    rw [hi] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hsum _) hK)

end DifferentialGeometry.RicciFlow.LongTime
end

end VolumeBridgeEarly


set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime
open scoped ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem vol_transport {A B : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : A = B) {m1 : A.Metric}
    {m2 : B.Metric} (hm : HEq m1 m2) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel A.Carrier m1 univ =
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel B.Carrier m2 univ := by
  subst h
  cases eq_of_heq hm
  rfl

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem slice_vol_eq (O : ObservationTower P g) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((O.observe a ha).stage (Fin.last (O.observe a ha).eventCount)).Carrier
      ((O.observe a ha).stageMetric (Fin.last (O.observe a ha).eventCount) a) univ).toReal =
    (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      ((O.observe b hb).stage ((O.observe b hb).activeStage ⟨a, ha, hab⟩)).Carrier
      ((O.observe b hb).stageMetric ((O.observe b hb).activeStage ⟨a, ha, hab⟩) a) univ).toReal := by
  let t' : Icc (0 : ℝ) a := ⟨a, ha, le_rfl⟩
  have hst := O.observe_slice_stage a b ha hb hab t'
  have hme := O.observe_slice_metric a b ha hb hab t'
  have hact : (O.observe a ha).activeStage t' = Fin.last (O.observe a ha).eventCount :=
    (O.observe a ha).activeStage_at_horizon
  have hst' : (O.observe a ha).stage (Fin.last (O.observe a ha).eventCount) =
      (O.observe b hb).stage ((O.observe b hb).activeStage ⟨a, ha, hab⟩) := by
    rw [← hact]
    exact hst
  have hme' : HEq ((O.observe a ha).stageMetric (Fin.last (O.observe a ha).eventCount) a)
      ((O.observe b hb).stageMetric ((O.observe b hb).activeStage ⟨a, ha, hab⟩) a) := by
    rw [← hact]
    exact hme
  rw [vol_transport hst' hme']

theorem normalized_volume_bounded_of_lateEventBound {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ)
    (hBLate : ∃ T : ℝ, ∀ n (i : Fin (F.tower.history n).eventCount),
      T ≤ (F.tower.history n).toHistory.time i.succ →
      ∃ K : Set ((F.tower.history n).toHistory.event i).incoming.terminalRegularOpen, IsCompact K ∧
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((F.tower.history n).toHistory.stage i.succ).Carrier
            ((F.tower.history n).toHistory.event i).outputMetric univ ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            ((F.tower.history n).toHistory.event i).incoming.terminalRegularOpen
            ((F.tower.history n).toHistory.event i).terminal.metric K) :
    ∃ V : ℝ, 0 < V ∧ ∀ s : RegularSlice F.observation, 1 ≤ s.time →
      normalizedTotalVolume s ≤ ENNReal.ofReal V := by
  obtain ⟨T, hT⟩ := hBLate
  let c : ℝ := Hp.scalarShift
  have hc : 0 < c := Hp.scalarShift_pos
  obtain ⟨B1, hB1pos, hB1gt, -, hpre, -⟩ := F.regular_prefix (max T 1)
  have hB1T : T < B1 := lt_of_le_of_lt (le_max_left _ _) hB1gt
  let HS := F.observation.observe B1 hB1pos.le
  have hltS : HS.time (Fin.last HS.eventCount) < HS.horizon := hpre
  obtain ⟨hRevS, hRfinS⟩ := observed_history_scalar_lower Hp B1 hB1pos.le
  let S : ℝ := ∑ k : Fin (HS.eventCount + 1),
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (HS.stage k).Carrier (HS.initialMetric k) univ).toReal
  let K : ℝ := (HS.horizon + c) ^ (3 / 2 : ℝ) / c ^ (3 / 2 : ℝ)
  let M1 : ℝ := S * K
  let W0 : ℝ := (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (HS.stage (Fin.last HS.eventCount)).Carrier
      (HS.stageMetric (Fin.last HS.eventCount) B1) univ).toReal
  have hS : 0 ≤ S := by
    dsimp only [S]
    exact Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact div_nonneg (Real.rpow_nonneg (add_nonneg HS.horizon_nonneg hc.le) _) (Real.rpow_nonneg hc.le _)
  have hM1nn : 0 ≤ M1 := by
    dsimp only [M1]
    exact mul_nonneg hS hK
  have hW0nn : 0 ≤ W0 := ENNReal.toReal_nonneg
  let D : ℝ := W0 / (B1 + c) ^ (3 / 2 : ℝ) * (1 + c) ^ (3 / 2 : ℝ)
  have hDnn : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg (div_nonneg hW0nn
      (Real.rpow_nonneg (add_nonneg hB1pos.le hc.le) _))
      (Real.rpow_nonneg (add_nonneg zero_le_one hc.le) _)
  refine ⟨M1 + D + 1, by linarith only [hM1nn, hDnn], ?_⟩
  intro s hs
  have ht : 0 < s.time := s.positive
  have hp : ∀ x : ℝ, 0 ≤ x → x ^ (3 / 2 : ℝ) = (Real.sqrt x) ^ 3 := by
    intro x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hfin : sliceTotalVolume s ≠ ⊤ := by
    unfold sliceTotalVolume
    exact (riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := s.stage.Carrier) _).measure_univ_lt_top.ne
  have hsq : (Real.sqrt s.time⁻¹) ^ 3 ≤ 1 := by
    apply pow_le_one₀ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_one]
    exact inv_le_one_of_one_le₀ hs
  rw [normalizedTotalVolume_eq]
  have hle_of : ∀ {B : ℝ}, (sliceTotalVolume s).toReal ≤ B →
      sliceTotalVolume s ≤ ENNReal.ofReal B := by
    intro B hB
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hB
  have finish : ∀ {B : ℝ}, sliceTotalVolume s ≤ ENNReal.ofReal B →
      (Real.sqrt s.time⁻¹) ^ 3 * B ≤ M1 + D + 1 →
      ENNReal.ofReal (Real.sqrt s.time⁻¹) ^ 3 * sliceTotalVolume s ≤ ENNReal.ofReal (M1 + D + 1) := by
    intro B hB hreal
    calc
      ENNReal.ofReal (Real.sqrt s.time⁻¹) ^ 3 * sliceTotalVolume s
          ≤ ENNReal.ofReal (Real.sqrt s.time⁻¹) ^ 3 * ENNReal.ofReal B := mul_le_mul' le_rfl hB
      _ = ENNReal.ofReal ((Real.sqrt s.time⁻¹) ^ 3 * B) := by
          rw [ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) _), ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
      _ ≤ ENNReal.ofReal (M1 + D + 1) := ENNReal.ofReal_le_ofReal hreal
  by_cases hcase : s.time ≤ B1
  · have hbound : (sliceTotalVolume s).toReal ≤ M1 := by
      have h1 := slice_vol_eq F.observation s.time B1 ht.le hB1pos.le hcase
      have h2 := history_slice_bound HS hc hltS hRevS (hRfinS hltS) s.time
        (HS.activeStage ⟨s.time, ht.le, hcase⟩) (HS.activeStage_time_le _) hcase
        (fun i hi => by
          have := HS.activeStage_before_next ⟨s.time, ht.le, hcase⟩
          have hv : (HS.activeStage ⟨s.time, ht.le, hcase⟩).val < HS.eventCount := by
            rw [hi]; exact i.isLt
          have h3 := this hv
          have : (⟨(HS.activeStage ⟨s.time, ht.le, hcase⟩).val + 1, Nat.succ_lt_succ hv⟩ : Fin (HS.eventCount + 1)) = i.succ := by
            apply Fin.ext
            exact congrArg (fun j : Fin (HS.eventCount + 1) => j.val + 1) hi
          rw [this] at h3
          exact h3)
      rw [← h1] at h2
      exact h2
    have hle : sliceTotalVolume s ≤ ENNReal.ofReal M1 := hle_of hbound
    have hreal : (Real.sqrt s.time⁻¹) ^ 3 * M1 ≤ M1 + D + 1 := by
      have h1 : (Real.sqrt s.time⁻¹) ^ 3 * M1 ≤ 1 * M1 := mul_le_mul_of_nonneg_right hsq hM1nn
      linarith only [h1, hDnn]
    exact finish hle hreal
  · let n := Nat.ceil s.time
    let H := (F.tower.history n).toHistory
    have hHhorizon : H.horizon = (n : ℝ) := F.observation.horizon_eq n
    let Ht : Icc (0 : ℝ) H.horizon :=
      ⟨s.time, ht.le, by rw [hHhorizon]; exact Nat.le_ceil _⟩
    let k : Fin (H.eventCount + 1) := H.activeStage Ht
    have hk_le : s.history.eventCount ≤ H.eventCount := by
      change k.val ≤ H.eventCount
      exact Nat.le_of_lt_succ k.isLt
    let cast : Fin s.history.eventCount → Fin H.eventCount := Fin.castLE hk_le
    have hTn := hT n
    have hlt : s.history.time (Fin.last s.history.eventCount) < s.history.horizon := s.preceding
    obtain ⟨hRev, hRfin⟩ := observed_history_scalar_lower Hp s.time ht.le
    have hBs : B1 < s.time := not_le.mp hcase
    have hchain := history_late_chain s.history hc hlt hRev (hRfin hlt) B1 hBs
      (s.history.activeStage ⟨B1, hB1pos.le, hBs.le⟩)
      (s.history.activeStage_time_le _)
      (fun k hk => s.history.le_activeStage _ k hk)
      (fun i hi => hTn (cast i) (le_of_lt (hB1T.trans hi)))
    have h1 := slice_vol_eq F.observation B1 s.time hB1pos.le ht.le hBs.le
    have hmet : s.metric = (s.history.finalSlab hlt).flow.metric s.time :=
      EventData.ObservedHistory.stageMetric_last_of_lt (H := s.history) (h := hlt) s.time
    have hvolS : (sliceTotalVolume s).toReal =
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (s.history.stage (Fin.last s.history.eventCount)).Carrier
          ((s.history.finalSlab hlt).flow.metric s.history.horizon) univ).toReal := by
      unfold sliceTotalVolume
      rw [hmet]
      rfl
    rw [← hvolS, ← h1] at hchain
    have hpt : 0 < (s.time + c) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (add_pos ht hc) _
    have hb1 : (sliceTotalVolume s).toReal ≤ W0 / (B1 + c) ^ (3 / 2 : ℝ) * (s.time + c) ^ (3 / 2 : ℝ) := by
      have := (div_le_iff₀ hpt).mp hchain
      exact this
    have hreal : (Real.sqrt s.time⁻¹) ^ 3 * (W0 / (B1 + c) ^ (3 / 2 : ℝ) * (s.time + c) ^ (3 / 2 : ℝ)) ≤ D := by
      dsimp only [D]
      rw [hp (s.time + c) (add_nonneg ht.le hc.le),
        hp (1 + c) (add_nonneg zero_le_one hc.le)]
      have h1 : (Real.sqrt s.time⁻¹) ^ 3 * (Real.sqrt (s.time + c)) ^ 3 ≤ (Real.sqrt (1 + c)) ^ 3 := by
        rw [← mul_pow, ← Real.sqrt_mul (inv_pos.mpr ht).le]
        apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
        apply Real.sqrt_le_sqrt
        rw [inv_mul_le_iff₀ ht]
        nlinarith only [mul_le_mul_of_nonneg_left hs hc.le]
      have h0 : 0 ≤ W0 / (B1 + c) ^ (3 / 2 : ℝ) := div_nonneg hW0nn
        (Real.rpow_nonneg (add_nonneg hB1pos.le hc.le) _)
      calc _ = W0 / (B1 + c) ^ (3 / 2 : ℝ) * ((Real.sqrt s.time⁻¹) ^ 3 * (Real.sqrt (s.time + c)) ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 h0
    have hle : sliceTotalVolume s ≤ ENNReal.ofReal (W0 / (B1 + c) ^ (3 / 2 : ℝ) * (s.time + c) ^ (3 / 2 : ℝ)) := hle_of hb1
    exact finish hle (by linarith only [hreal, hM1nn])

end DifferentialGeometry.RicciFlow.LongTime
