module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VolumeBridgeEvent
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
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility

public section

section

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem event_step_gen {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s) {c : ℝ} (hc : 0 < c)
    (a' : ℝ) (haa : a ≤ a') (has' : a' < s) (ha : 0 ≤ a)
    (hR : ∀ t ∈ Ioo a s, ∀ x, -(3 / (2 * (t + c))) ≤
      metricScalarAt (E.incoming.flow.metric t) x)
    (hB : ∃ K : Set E.incoming.terminalRegularOpen, IsCompact K ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen E.terminal.metric K) :
    (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ).toReal / (s + c) ^ (3 / 2 : ℝ) ≤
      (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (E.incoming.flow.metric a') univ).toReal /
        (a' + c) ^ (3 / 2 : ℝ) := by
  obtain ⟨K, hK, hKle⟩ := hB
  let S := E.incoming.flow
  have hanti := flowVolume_normalized_antitone S E.incoming.equation (c := c)
    (by exact convex_Ico a s) (by
      change interior (Ico a s) ⊆ Ioo a s
      rw [interior_Ico])
    (fun t ht => by have := ht.1; linarith)
    (fun t ht x => by rw [solution_scalar_eq]; exact hR t ht x)
  have has : a' < s := has'
  have hapos : 0 < a' + c := add_pos_of_nonneg_of_pos (ha.trans haa) hc
  have hspos : 0 < s + c := add_pos_of_nonneg_of_pos ((ha.trans haa).trans has.le) hc
  set B : ℝ := flowVolume S a' * (a' + c) ^ (-(3 / 2 : ℝ)) * (s + c) ^ (3 / 2 : ℝ) with hBdef
  have hVa : 0 ≤ flowVolume S a' := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B :=
    mul_nonneg (mul_nonneg hVa (Real.rpow_nonneg hapos.le _))
      (Real.rpow_nonneg hspos.le _)
  have hbound : ∀ t ∈ Ioo a' s, riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (E.incoming.flow.metric t) univ ≤
      ENNReal.ofReal B := by
    intro t ht
    have hcar : t ∈ Ico a s := ⟨haa.trans ht.1.le, ht.2⟩
    have h1 := hanti (show a' ∈ Ico a s from ⟨haa, has⟩) hcar ht.1.le
    have htpos : 0 < t + c :=
      add_pos_of_nonneg_of_pos ((ha.trans haa).trans ht.1.le) hc
    have h2 : flowVolume S t ≤ B := by
      have h3 : flowVolume S t = flowVolume S t * (t + c) ^ (-(3 / 2 : ℝ)) * (t + c) ^ (3 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add htpos]; simp
      rw [h3]
      have h4 : (t + c) ^ (3 / 2 : ℝ) ≤ (s + c) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow htpos.le (add_le_add ht.2.le (le_refl c)) (by norm_num)
      calc _ ≤ flowVolume S a' * (a' + c) ^ (-(3 / 2 : ℝ)) * (t + c) ^ (3 / 2 : ℝ) := by
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg htpos.le _)
        _ ≤ B :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hVa (Real.rpow_nonneg hapos.le _))
    have hfin : riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (E.incoming.flow.metric t) univ ≠ ⊤ :=
      (riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) _).measure_univ_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal h2
  have hLK := E.terminal.volume_compact_le_of_eventually_volume_le hK
    (V := ENNReal.ofReal B) (by
      filter_upwards [Ioo_mem_nhdsLT has] with t ht
      exact hbound t ht)
  have hout := hKle.trans hLK
  have hfin2 : riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ ≠ ⊤ :=
    (riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := Q.Carrier) _).measure_univ_lt_top.ne
  have hout' := (ENNReal.toReal_le_toReal hfin2 ENNReal.ofReal_ne_top).mpr hout
  rw [ENNReal.toReal_ofReal hB0] at hout'
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hspos _)]
  have hrw : (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (E.incoming.flow.metric a') univ).toReal /
      (a' + c) ^ (3 / 2 : ℝ) * (s + c) ^ (3 / 2 : ℝ) = B := by
    rw [hBdef, Real.rpow_neg hapos.le]
    rfl
  rw [hrw]
  exact hout'

theorem closed_slab_step_gen {a b : ℝ} (G : P.ClosedSlab a b) {c : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (a' : ℝ) (haa : a ≤ a') (hab' : a' < b)
    (hR : ∀ t ∈ Ioo a b, ∀ x, -(3 / (2 * (t + c))) ≤ metricScalarAt (G.flow.metric t) x) :
    (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (G.flow.metric b) univ).toReal / (b + c) ^ (3 / 2 : ℝ) ≤
      (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (G.flow.metric a') univ).toReal /
        (a' + c) ^ (3 / 2 : ℝ) := by
  have hanti := flowVolume_normalized_antitone G.flow G.equation (c := c)
    (by exact convex_Icc a b) (by
      change interior (Icc a b) ⊆ Ioo a b
      rw [interior_Icc])
    (fun t ht => by have := ht.1; linarith)
    (fun t ht x => by rw [solution_scalar_eq]; exact hR t ht x)
  have h := hanti (show a' ∈ Icc a b from ⟨haa, hab'.le⟩) (show b ∈ Icc a b from ⟨G.lt.le, le_rfl⟩) hab'.le
  have hbp : 0 < b + c := by linarith [G.lt]
  have hap : 0 < a' + c := by linarith
  simp only [flowVolume, Real.rpow_neg hbp.le, Real.rpow_neg hap.le] at h
  simpa [div_eq_mul_inv] using h

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem history_late_chain (H : EventData.ObservedHistory.{u}) {c : ℝ} (hc : 0 < c)
    (hlt : H.time (Fin.last H.eventCount) < H.horizon)
    (hRev : ∀ i : Fin H.eventCount, ∀ t ∈ Ioo (H.time i.castSucc) (H.time i.succ), ∀ x,
      -(3 / (2 * (t + c))) ≤ metricScalarAt ((H.event i).incoming.flow.metric t) x)
    (hRfin : ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) H.horizon, ∀ x,
      -(3 / (2 * (t + c))) ≤ metricScalarAt ((H.finalSlab hlt).flow.metric t) x)
    (T0 : ℝ) (hT0 : T0 < H.horizon) (k0 : Fin (H.eventCount + 1)) (hk0 : H.time k0 ≤ T0)
    (hmax : ∀ k, H.time k ≤ T0 → k ≤ k0)
    (hB : ∀ i : Fin H.eventCount, T0 < H.time i.succ →
      ∃ K : Set (H.event i).incoming.terminalRegularOpen, IsCompact K ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
          (H.event i).terminal.metric K) :
    (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage (Fin.last H.eventCount)).Carrier
        ((H.finalSlab hlt).flow.metric H.horizon) univ).toReal / (H.horizon + c) ^ (3 / 2 : ℝ) ≤
      (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage k0).Carrier (H.stageMetric k0 T0) univ).toReal /
        (T0 + c) ^ (3 / 2 : ℝ) := by
  have hT0nn : 0 ≤ T0 := (H.time_nonneg k0).trans hk0
  have hnext : ∀ i : Fin H.eventCount, k0 = i.castSucc → T0 < H.time i.succ := by
    intro i hi
    by_contra hn
    have : i.succ ≤ k0 := hmax _ (not_lt.mp hn)
    rw [hi] at this
    exact absurd this (by simp [Fin.le_def])
  by_cases hl : k0 = Fin.last H.eventCount
  · subst hl
    have h := closed_slab_step_gen (H.finalSlab hlt) hc (H.time_nonneg _) T0 hk0 hT0
      (hRfin)
    rw [EventData.ObservedHistory.stageMetric_last_of_lt (H := H) (h := hlt) T0]
    exact h
  · have hstep0 : ∀ i : Fin H.eventCount, k0 = i.castSucc →
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.initialMetric i.succ) univ).toReal /
            (H.time i.succ + c) ^ (3 / 2 : ℝ) ≤
          (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.castSucc).Carrier (H.stageMetric i.castSucc T0) univ).toReal /
            (T0 + c) ^ (3 / 2 : ℝ) := by
      intro i hi
      subst hi
      have hnx := hnext i rfl
      have h := event_step_gen (H.event i) hc T0 hk0 hnx (H.time_nonneg _) (hRev i) (hB i hnx)
      rw [H.event_output i, EventData.ObservedHistory.stageMetric_castSucc] at *
      exact h
    let Vb : ℝ := (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage k0).Carrier (H.stageMetric k0 T0) univ).toReal /
        (T0 + c) ^ (3 / 2 : ℝ)
    let u : Fin (H.eventCount + 1) → ℝ := fun j =>
      if j ≤ k0 then Vb else
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage j).Carrier (H.initialMetric j) univ).toReal /
          (H.time j + c) ^ (3 / 2 : ℝ)
    have hu : Antitone u := by
      rw [Fin.antitone_iff_succ_le]
      intro i
      by_cases h1 : i.succ ≤ k0
      · have h2 : i.castSucc ≤ k0 := le_trans (Fin.castSucc_le_succ i) h1
        simp [u, h1, h2]
      · by_cases h2 : i.castSucc ≤ k0
        · have hk : k0 = i.castSucc := by
            apply le_antisymm _ h2
            rw [Fin.le_def] at h1 ⊢
            simp only [Fin.val_succ, Fin.val_castSucc] at h1 ⊢
            omega
          have h := hstep0 i hk
          simp only [u, h1, h2, ite_true, ite_false]
          subst hk
          exact h
        · have h3 : T0 < H.time i.castSucc := by
            by_contra hn
            exact h2 (hmax _ (not_lt.mp hn))
          have hnx : T0 < H.time i.succ := h3.trans (H.time_strictMono (Fin.castSucc_lt_succ))
          have h := event_step (H.event i) hc (H.time_nonneg _) (hRev i) (hB i hnx)
          rw [H.event_output i, H.event_initial i] at h
          simp only [u, h1, h2, ite_false]
          exact h
    have h0 : u (Fin.last H.eventCount) ≤ u 0 := hu (Fin.zero_le _)
    have hz : u 0 = Vb := by simp [u]
    have hfin := closed_slab_step (H.finalSlab hlt) hc (H.time_nonneg _) hRfin
    rw [H.final_initial hlt] at hfin
    have hlast : ¬ Fin.last H.eventCount ≤ k0 := fun h => hl (le_antisymm (Fin.le_last _) h)
    have hul : u (Fin.last H.eventCount) =
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage (Fin.last H.eventCount)).Carrier
          (H.initialMetric (Fin.last H.eventCount)) univ).toReal /
          (H.time (Fin.last H.eventCount) + c) ^ (3 / 2 : ℝ) := by simp [u, hlast]
    rw [hz, hul] at h0
    exact hfin.trans h0

end DifferentialGeometry.RicciFlow.LongTime
