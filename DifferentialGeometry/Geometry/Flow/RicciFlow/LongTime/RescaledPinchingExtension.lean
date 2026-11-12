module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PinchingRescale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_rescaled_history_extension_pinching :
    ∃ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      ∀ (K : RetainedCoreHistory.{u}) (c : ℝ) (hc : 0 < c) (pF : CutoffParameters),
        (∀ i, GeometricCutoffRecord K.toHistory i pF) →
      ∀ (a₀ : ℝ), 0 < a₀ →
        (∀ x, InFixedHamiltonIveyRegion (K.initialMetric 0) a₀ x ∧
          -3 / a₀ ≤ metricScalarAt (K.initialMetric 0) x) →
      (∀ (T₀ : ℝ), 1 ≤ T₀ → ∀ i : Fin K.eventCount,
        Perelman.PhiAlmostNonnegative ((K.rescale c hc).toHistory.event i).incoming.flow
          (Ico ((K.rescale c hc).time i.castSucc) ((K.rescale c hc).time i.succ) ∩
            Ici T₀) Phi) ∧
      ∀ {s : ℝ} (G : (K.stage (Fin.last K.eventCount)).IncomingSlab
        (K.time (Fin.last K.eventCount)) s),
        G.flow.base.metric (K.time (Fin.last K.eventCount)) =
          K.initialMetric (Fin.last K.eventCount) →
      ∀ (T₀ : ℝ), 1 ≤ T₀ →
        Perelman.PhiAlmostNonnegative (G.rescale c hc).flow
          (Ico (K.time (Fin.last K.eventCount) / c) (s / c) ∩ Ici T₀) Phi := by
  obtain ⟨Phi, hPhi, hphi⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_of_fixedHamiltonIveyRegion.{u}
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
      simpa only [ObservedHistory.stageDomain, Fin.lastCases_last] using
        (show K.time (Fin.last K.eventCount) ∈
          Icc (K.time (Fin.last K.eventCount)) K.horizon from ⟨le_rfl, K.time_le_horizon⟩)
    have hstage (x : (K.stage (Fin.last K.eventCount)).Carrier) :
        InFixedHamiltonIveyRegion (K.initialMetric (Fin.last K.eventCount))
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
          metricScalarAt (G.flow.base.metric (K.time (Fin.last K.eventCount))) x
        rw [hinit]
        exact (hstage x).2)
    refine hphi _ _ (G.rescale c hc).flow _ (fun t => a₀ / c + t) ?_ ?_
    · intro t ht
      have hlo : T₀ ≤ t := ht.2
      have hpos : 0 < a₀ / c := div_pos ha₀ hc
      linarith
    · intro t ht x
      rw [OrientedThreeStage.IncomingSlab.rescale_metric,
        inFixedHamiltonIveyRegion_scaleMetric_inv_iff hc]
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

end DifferentialGeometry.RicciFlow.Surgery.Topology
