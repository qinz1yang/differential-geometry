module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ReducedVolumeTruncation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctionExistenceReduction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Curvature
open scoped Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem scalar_ge_of_initial_scalar_ge_on_slab
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval} {a s c : ℝ} (hc : 0 < c)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier))
    (hS : IsSolutionOn (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) S D)
    (hcarrier : Ico a s ⊆ D.carrier) (hregD : Ioo a s ⊆ D.regular)
    (hinit : ∀ x : P.Carrier, -3 / (2 * c) ≤ metricScalarAt (S.metric a) x)
    {t : ℝ} (ht : t ∈ Ico a s) (x : P.Carrier) :
    -3 / (2 * c) ≤ metricScalarAt (S.metric t) x := by
  have hfr : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by
    simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hb := DifferentialGeometry.RicciFlow.scalar_ge_of_initial_scalar_ge_on_Ico
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) (D := D.timeShift a)
    (S := S.timeShift a) (isSolutionOn_timeShift hS a) (T := s - a) (c := c) hc
    (by
      intro u hu
      exact hcarrier ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (by
      intro u hu
      exact hregD ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (fun y => by
      change -((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) / (2 * c)) ≤
        metricScalarAt (S.metric (0 + a)) y
      rw [zero_add]
      have h := hinit y
      rw [neg_div] at h
      simpa only [hfr] using h)
    (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x
  change -((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) / (2 * (t - a + c))) ≤
    metricScalarAt (S.metric (t - a + a)) x at hb
  rw [sub_add_cancel] at hb
  have hd : -(3 / (2 * c)) ≤ -(3 / (2 * (t - a + c))) := by
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [ht.1])
  rw [hfr] at hb
  rw [neg_div]
  linarith

theorem scalar_ge_of_initial_scalar_ge_on_closed_slab
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval} {a s c : ℝ} (has : a < s) (hc : 0 < c)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier))
    (hS : IsSolutionOn (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) S D)
    (hcarrier : Icc a s ⊆ D.carrier) (hregD : Ioo a s ⊆ D.regular)
    (hinit : ∀ x : P.Carrier, -3 / (2 * c) ≤ metricScalarAt (S.metric a) x)
    {t : ℝ} (ht : t ∈ Icc a s) (x : P.Carrier) :
    -3 / (2 * c) ≤ metricScalarAt (S.metric t) x := by
  have hfr : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by
    simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hb := DifferentialGeometry.RicciFlow.scalar_ge_of_initial_scalar_ge
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) (D := D.timeShift a)
    (S := S.timeShift a) (isSolutionOn_timeShift hS a)
    (T := s - a) (c := c) (by linarith) hc
    (by
      intro u hu
      exact hcarrier ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (by
      intro u hu
      exact hregD ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (fun y => by
      change -((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) / (2 * c)) ≤
        metricScalarAt (S.metric (0 + a)) y
      rw [zero_add]
      have h := hinit y
      rw [neg_div] at h
      simpa only [hfr] using h)
    (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x
  change -((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) / (2 * (t - a + c))) ≤
    metricScalarAt (S.metric (t - a + a)) x at hb
  rw [sub_add_cancel] at hb
  have hd : -(3 / (2 * c)) ≤ -(3 / (2 * (t - a + c))) := by
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [ht.1])
  rw [hfr] at hb
  rw [neg_div]
  linarith

namespace ObservedHistory

variable (H : EventData.ObservedHistory.{u})

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_stageMetric_scalar_ge :
    ∃ b : ℝ, 0 < b ∧ ∀ (j : Fin (H.eventCount + 1)), ∀ t ∈ H.stageDomain j,
      ∀ x : (H.stage j).Carrier, -b ≤ metricScalarAt (H.stageMetric j t) x := by
  have hc : ∀ i : Fin (H.eventCount + 1), ∃ c : ℝ, 0 < c ∧
      ∀ y : (H.stage i).Carrier, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric i) y := by
    intro i
    by_cases hne : Nonempty (H.stage i).Carrier
    · exact exists_initialScalarBarrier_of_compact (H.initialMetric i)
    · exact ⟨1, one_pos, fun y => (hne ⟨y⟩).elim⟩
  choose c hcpos hcinit using hc
  have hstage : ∀ (j : Fin (H.eventCount + 1)), ∀ t ∈ H.stageDomain j,
      ∀ x : (H.stage j).Carrier, -3 / (2 * c j) ≤ metricScalarAt (H.stageMetric j t) x := by
    intro j t ht x
    cases j using Fin.lastCases with
    | last =>
      simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last] at ht
      by_cases hfin : H.time (Fin.last H.eventCount) < H.horizon
      · have hmetric : H.stageMetric (Fin.last H.eventCount) t =
            (H.finalSlab hfin).flow.metric t := by
          simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_left hfin]
        rw [hmetric]
        exact scalar_ge_of_initial_scalar_ge_on_closed_slab hfin (hcpos _)
          (H.finalSlab hfin).flow (H.finalSlab hfin).equation (fun _ hu => hu) (fun _ hu => hu)
          (fun z => by rw [H.final_initial hfin]; exact hcinit _ z) ht x
      · have ht' : t = H.time (Fin.last H.eventCount) :=
          le_antisymm (ht.2.trans (le_of_not_gt hfin)) ht.1
        have hmetric : H.stageMetric (Fin.last H.eventCount) t =
            H.initialMetric (Fin.last H.eventCount) := by
          simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_right hfin]
        rw [hmetric]
        exact hcinit _ x
    | cast i =>
      simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] at ht
      have hmetric : H.stageMetric i.castSucc t = (H.event i).incoming.flow.metric t := by
        simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]
      rw [hmetric]
      exact scalar_ge_of_initial_scalar_ge_on_slab (hcpos _) (H.event i).incoming.flow
        (H.event i).incoming.equation (fun _ hu => hu) (fun _ hu => hu)
        (fun z => by rw [H.event_initial i]; exact hcinit _ z) ht x
  have hterm : ∀ i : Fin (H.eventCount + 1), 0 ≤ 3 / (2 * c i) := fun i =>
    (div_pos (by norm_num) (by linarith [hcpos i])).le
  have hsum : 0 ≤ ∑ i, 3 / (2 * c i) := Finset.sum_nonneg fun i _ => hterm i
  refine ⟨1 + ∑ i, 3 / (2 * c i), by linarith, fun j t ht x => ?_⟩
  have hle : 3 / (2 * c j) ≤ 1 + ∑ i, 3 / (2 * c i) := by
    have := Finset.single_le_sum (f := fun i => 3 / (2 * c i)) (fun i _ => hterm i)
      (Finset.mem_univ j)
    linarith
  have h := hstage j t ht x
  rw [neg_div] at h
  linarith

end ObservedHistory

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

theorem exists_stageMetric_scalar_lower_bound :
    ∃ b : ℝ, 0 < b ∧ ∀ (j : Fin (H.eventCount + 1)), ∀ t ∈ H.toHistory.stageDomain j,
      ∀ x : (H.stage j).Carrier, -b ≤ metricScalarAt (H.toHistory.stageMetric j t) x :=
  H.toHistory.exists_stageMetric_scalar_ge

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier :=
  borel P.Carrier

theorem exists_reducedVolume_eq_lintegral :
    ∃ b : ℝ, ∀ B₀ : ℝ, b ≤ B₀ → ∀ (k : Fin (H.eventCount + 1)) (p : (H.stage k).Carrier) (T v : ℝ)
      (hle : H.toHistory.activeStage (projIcc 0 H.horizon H.horizon_nonneg (T - v ^ 2)) ≤ k),
      H.reducedVolume k p T v =
        ∫⁻ q in H.toHistory.regularMinimizerEndpoints _ k hle T B₀ v p,
          H.toHistory.regularizedDensity _ k hle T B₀ v p q
          ∂riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (H.stage (H.toHistory.activeStage
              (projIcc 0 H.horizon H.horizon_nonneg (T - v ^ 2)))).Carrier
            (H.toHistory.stageMetric _ (T - v ^ 2)) := by
  obtain ⟨b, -, hfloor⟩ := H.exists_stageMetric_scalar_lower_bound
  exact ⟨b, fun _ hB₀ k p T v hle =>
    reducedVolume_eq_lintegral_of_scalar_lower_bound_le H hfloor k p T v hB₀ hle⟩

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
