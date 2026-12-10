module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeRecord

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.phiAlmostNonnegative_rescale {Phi : ℝ → ℝ}
    (hphi : ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
        [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X],
        ∀ (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X))
          (W : Set ℝ) (a : ℝ → ℝ),
          (∀ t ∈ W, 1 ≤ a t) →
          (∀ t ∈ W, ∀ x : X, Surgery.Topology.InFixedHamiltonIveyRegion (S.metric t) (a t) x) →
          Perelman.PhiAlmostNonnegative S W Phi)
    (H : EventData.ObservedHistory.{u}) {c : ℝ} (hc : 0 < c) {pF : Surgery.Topology.CutoffParameters}
    (recordsF : ∀ i, Surgery.Topology.GeometricCutoffRecord H i pF) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    {T₀ : ℝ} (hT₀ : 1 ≤ T₀) (i : Fin H.eventCount) :
    Perelman.PhiAlmostNonnegative ((H.rescale c hc).event i).incoming.flow
      (Ico ((H.rescale c hc).time i.castSucc) ((H.rescale c hc).time i.succ) ∩ Ici T₀) Phi := by
  have hhistory := H.fixedHamiltonIveyRegion_and_scalar_lower recordsF ha₀
    (fun x => (hHI x).1) (fun x => (hHI x).2)
  have hstart : H.time i.castSucc ∈ H.stageDomain i.castSucc := by
    simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
      (show H.time i.castSucc ∈ Ico (H.time i.castSucc) (H.time i.succ) from
        ⟨le_rfl, H.time_strictMono i.castSucc_lt_succ⟩)
  have hinit := H.event_initial i
  have hstage (x : (H.stage i.castSucc).Carrier) :
      Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric i.castSucc) (a₀ + H.time i.castSucc) x ∧
        -3 / (a₀ + H.time i.castSucc) ≤ metricScalarAt (H.initialMetric i.castSucc) x := by
    simpa only [H.stageMetric_initial] using hhistory.1 i.castSucc (H.time i.castSucc) hstart x
  have hA : 0 < a₀ + H.time i.castSucc := by linarith [H.time_nonneg i.castSucc]
  have hfuture := (H.event i).incoming.fixedHamiltonIveyRegion_and_scalar_lower hA
    (fun x => by rw [hinit]; exact (hstage x).1)
    (fun x => by
      change -3 / (a₀ + H.time i.castSucc) ≤
        metricScalarAt ((H.event i).incoming.flow.metric (H.time i.castSucc)) x
      rw [hinit]
      exact (hstage x).2)
  refine hphi _ ((H.event i).incoming.rescale c hc).flow _ (fun t => a₀ / c + t) ?_ ?_
  · intro t ht
    have h1 : T₀ ≤ t := ht.2
    have h2 : 0 < a₀ / c := div_pos ha₀ hc
    linarith
  · intro t ht x
    rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.rescale_metric,
      Local.inFixedHamiltonIveyRegion_scaleMetric_inv_iff hc]
    have hlo : H.time i.castSucc / c ≤ t := ht.1.1
    have hhi : t < H.time i.succ / c := ht.1.2
    rw [div_le_iff₀ hc] at hlo
    rw [lt_div_iff₀ hc] at hhi
    have hct : c * t ∈ Ico (H.time i.castSucc) (H.time i.succ) := ⟨by linarith, by linarith⟩
    have h := (hfuture (c * t) hct x).1
    have heq : a₀ + H.time i.castSucc + c * t - H.time i.castSucc = c * (a₀ / c + t) := by
      field_simp
      ring
    rw [← heq]
    exact h

theorem exists_admissible_pinching_function_rescale :
    ∃ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      ∀ (K : Surgery.Topology.RetainedCoreHistory.{u}) (c : ℝ) (hc : 0 < c) (pF : Surgery.Topology.CutoffParameters),
        (∀ i, Surgery.Topology.GeometricCutoffRecord K.toHistory i pF) →
      ∀ (a₀ : ℝ), 0 < a₀ →
        (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (K.initialMetric 0) a₀ x ∧
          -3 / a₀ ≤ metricScalarAt (K.initialMetric 0) x) →
      ∀ (T₀ : ℝ), 1 ≤ T₀ → ∀ i : Fin K.eventCount,
        Perelman.PhiAlmostNonnegative ((K.rescale c hc).toHistory.event i).incoming.flow
          (Ico ((K.rescale c hc).time i.castSucc) ((K.rescale c hc).time i.succ) ∩
            Ici T₀) Phi := by
  obtain ⟨Phi, hPhi, hphi⟩ :=
    Surgery.Topology.exists_admissiblePinchingFunction_phiAlmostNonnegative_of_fixedHamiltonIveyRegion.{u}
      (a₀ := 1) one_pos
  exact ⟨Phi, hPhi, fun K c hc _ recordsF a₀ ha₀ hHI _ hT₀ i =>
    K.toHistory.phiAlmostNonnegative_rescale hphi hc recordsF ha₀ hHI hT₀ i⟩

end DifferentialGeometry.RicciFlow.LongTime

section

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_rescaled_history_extension_pinching :
    ∃ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      ∀ (K : Surgery.Topology.RetainedCoreHistory.{u}) (c : ℝ) (hc : 0 < c) (pF : Surgery.Topology.CutoffParameters),
        (∀ i, Surgery.Topology.GeometricCutoffRecord K.toHistory i pF) →
      ∀ (a₀ : ℝ), 0 < a₀ →
        (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (K.initialMetric 0) a₀ x ∧
          -3 / a₀ ≤ metricScalarAt (K.initialMetric 0) x) →
      (∀ (T₀ : ℝ), 1 ≤ T₀ → ∀ i : Fin K.eventCount,
        Perelman.PhiAlmostNonnegative ((K.rescale c hc).toHistory.event i).incoming.flow
          (Ico ((K.rescale c hc).time i.castSucc) ((K.rescale c hc).time i.succ) ∩
            Ici T₀) Phi) ∧
      ∀ {s : ℝ} (G : (K.stage (Fin.last K.eventCount)).IncomingSlab
        (K.time (Fin.last K.eventCount)) s),
        G.flow.metric (K.time (Fin.last K.eventCount)) =
          K.initialMetric (Fin.last K.eventCount) →
      ∀ (T₀ : ℝ), 1 ≤ T₀ →
        Perelman.PhiAlmostNonnegative (G.rescale c hc).flow
          (Ico (K.time (Fin.last K.eventCount) / c) (s / c) ∩ Ici T₀) Phi := by
  obtain ⟨Phi, hPhi, hphi⟩ :=
    Surgery.Topology.exists_admissiblePinchingFunction_phiAlmostNonnegative_of_fixedHamiltonIveyRegion.{u}
      (a₀ := 1) one_pos
  refine ⟨Phi, hPhi, ?_⟩
  intro K c hc pF records a₀ ha₀ hHI
  constructor
  · intro T₀ hT₀ i
    exact K.toHistory.phiAlmostNonnegative_rescale hphi hc records ha₀ hHI hT₀ i
  · intro s G hinit T₀ hT₀
    have hhistory := K.toHistory.fixedHamiltonIveyRegion_and_scalar_lower records ha₀
      (fun x => (hHI x).1) (fun x => (hHI x).2)
    have hstart : K.time (Fin.last K.eventCount) ∈
        K.toHistory.stageDomain (Fin.last K.eventCount) := by
      simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last] using
        (show K.time (Fin.last K.eventCount) ∈
          Icc (K.time (Fin.last K.eventCount)) K.horizon from ⟨le_rfl, K.time_le_horizon⟩)
    have hstage (x : (K.stage (Fin.last K.eventCount)).Carrier) :
        Surgery.Topology.InFixedHamiltonIveyRegion (K.initialMetric (Fin.last K.eventCount))
          (a₀ + K.time (Fin.last K.eventCount)) x ∧
        -3 / (a₀ + K.time (Fin.last K.eventCount)) ≤
          metricScalarAt (K.initialMetric (Fin.last K.eventCount)) x := by
      simpa only [K.toHistory.stageMetric_initial] using
        hhistory.1 (Fin.last K.eventCount) (K.time (Fin.last K.eventCount)) hstart x
    have hage : 0 < a₀ + K.time (Fin.last K.eventCount) := by
      linarith [K.toHistory.time_nonneg (Fin.last K.eventCount)]
    have hfuture := G.fixedHamiltonIveyRegion_and_scalar_lower hage
      (fun x => by rw [hinit]; exact (hstage x).1)
      (fun x => by
        change -3 / (a₀ + K.time (Fin.last K.eventCount)) ≤
          metricScalarAt (G.flow.metric (K.time (Fin.last K.eventCount))) x
        rw [hinit]
        exact (hstage x).2)
    refine hphi _ (G.rescale c hc).flow _ (fun t => a₀ / c + t) ?_ ?_
    · intro t ht
      have hlo : T₀ ≤ t := ht.2
      have hpos : 0 < a₀ / c := div_pos ha₀ hc
      linarith
    · intro t ht x
      rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.rescale_metric,
        Local.inFixedHamiltonIveyRegion_scaleMetric_inv_iff hc]
      have hlo : K.time (Fin.last K.eventCount) / c ≤ t := ht.1.1
      have hhi : t < s / c := ht.1.2
      rw [div_le_iff₀ hc] at hlo
      rw [lt_div_iff₀ hc] at hhi
      have hct : c * t ∈ Ico (K.time (Fin.last K.eventCount)) s :=
        ⟨by linarith, by linarith⟩
      have h := (hfuture (c * t) hct x).1
      have heq : a₀ + K.time (Fin.last K.eventCount) + c * t -
          K.time (Fin.last K.eventCount) = c * (a₀ / c + t) := by
        field_simp
        ring
      rw [← heq]
      exact h

end DifferentialGeometry.RicciFlow.LongTime

end

end
