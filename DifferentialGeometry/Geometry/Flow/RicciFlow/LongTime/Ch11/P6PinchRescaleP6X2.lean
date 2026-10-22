import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.AdapterAgeRecord_P6M
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.HistoryRescale_P6N
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem ObservedHistory.phiAlmostNonnegative_rescale_P6X2 {Phi : ℝ → ℝ}
    (hphi : ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X],
        ∀ (D : RealTimeInterval) (S : SolutionOn (I := ThreeModel) (M := X) D)
          (W : Set ℝ) (a : ℝ → ℝ),
          (∀ t ∈ W, 1 ≤ a t) →
          (∀ t ∈ W, ∀ x : X, InFixedHamiltonIveyRegion (S.base.metric t) (a t) x) →
          Perelman.PhiAlmostNonnegative S W Phi)
    (H : ObservedHistory.{u}) {c : ℝ} (hc : 0 < c) {pF : CutoffParameters}
    (recordsF : ∀ i, GeometricCutoffRecord H i pF) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    {T₀ : ℝ} (hT₀ : 1 ≤ T₀) (i : Fin H.eventCount) :
    Perelman.PhiAlmostNonnegative ((H.rescale c hc).event i).incoming.flow
      (Ico ((H.rescale c hc).time i.castSucc) ((H.rescale c hc).time i.succ) ∩ Ici T₀) Phi := by
  have hhistory := H.fixedHamiltonIveyRegion_and_scalar_lower recordsF ha₀
    (fun x => (hHI x).1) (fun x => (hHI x).2)
  have hstart : H.time i.castSucc ∈ H.stageDomain i.castSucc := by
    simpa only [ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
      (show H.time i.castSucc ∈ Ico (H.time i.castSucc) (H.time i.succ) from
        ⟨le_rfl, H.time_strictMono i.castSucc_lt_succ⟩)
  have hinit := H.event_initial i
  have hstage (x : (H.stage i.castSucc).Carrier) :
      InFixedHamiltonIveyRegion (H.initialMetric i.castSucc) (a₀ + H.time i.castSucc) x ∧
        -3 / (a₀ + H.time i.castSucc) ≤ metricScalarAt (H.initialMetric i.castSucc) x := by
    simpa only [H.stageMetric_initial] using hhistory.1 i.castSucc (H.time i.castSucc) hstart x
  have hA : 0 < a₀ + H.time i.castSucc := by linarith [H.time_nonneg i.castSucc]
  have hfuture := (H.event i).incoming.fixedHamiltonIveyRegion_and_scalar_lower hA
    (fun x => by rw [hinit]; exact (hstage x).1)
    (fun x => by
      change -3 / (a₀ + H.time i.castSucc) ≤
        metricScalarAt ((H.event i).incoming.flow.base.metric (H.time i.castSucc)) x
      rw [hinit]
      exact (hstage x).2)
  refine hphi _ _ ((H.event i).incoming.rescale c hc).flow _ (fun t => a₀ / c + t) ?_ ?_
  · intro t ht
    have h1 : T₀ ≤ t := ht.2
    have h2 : 0 < a₀ / c := div_pos ha₀ hc
    linarith
  · intro t ht x
    rw [OrientedThreeStage.IncomingSlab.rescale_metric,
      inFixedHamiltonIveyRegion_scaleMetric_inv_iff_P6M hc]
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

theorem hpinchK0_rescale_P6X2 :
    ∃ Phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction Phi ∧
      ∀ (K : RetainedCoreHistory.{u}) (c : ℝ) (hc : 0 < c) (pF : CutoffParameters),
        (∀ i, GeometricCutoffRecord K.toHistory i pF) →
      ∀ (a₀ : ℝ), 0 < a₀ →
        (∀ x, InFixedHamiltonIveyRegion (K.initialMetric 0) a₀ x ∧
          -3 / a₀ ≤ metricScalarAt (K.initialMetric 0) x) →
      ∀ (T₀ : ℝ), 1 ≤ T₀ → ∀ i : Fin K.eventCount,
        Perelman.PhiAlmostNonnegative ((K.rescale_P6N c hc).toHistory.event i).incoming.flow
          (Ico ((K.rescale_P6N c hc).time i.castSucc) ((K.rescale_P6N c hc).time i.succ) ∩
            Ici T₀) Phi := by
  obtain ⟨Phi, hPhi, hphi⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_of_fixedHamiltonIveyRegion.{u}
      (a₀ := 1) one_pos
  exact ⟨Phi, hPhi, fun K c hc _ recordsF a₀ ha₀ hHI _ hT₀ i =>
    K.toHistory.phiAlmostNonnegative_rescale_P6X2 hphi hc recordsF ha₀ hHI hT₀ i⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
