import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HamiltonIveyRescaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalTimeControlPointSelection
import DifferentialGeometry.Geometry.Neck.PinchingDatum
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BackwardTraceChainCaptureLateRecords

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open ObservedHistory

theorem exists_admissiblePinchingFunction_of_hamiltonIvey {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hinit : ∀ n, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x,
      InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hrecT : ∀ n, ∃ pF : CutoffParameters,
      Nonempty (∀ i, GeometricCutoffRecord (F.tower.history n).toHistory i pF)) :
    ∃ phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction phi ∧
      (∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (k : ℕ)
        (i' : Fin ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory.eventCount),
        Perelman.PhiAlmostNonnegative
          (((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory.event i').incoming.flow
          (Ico (((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory.time i'.castSucc)
            (((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory.time i'.succ) ∩
            Ici (1 / 2)) phi) ∧
      (∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
        (s : ℕ → ℝ) (G : ∀ k, (((F.tower.history (ind k)).rescale (c k) (hc k)).stage
          (Fin.last ((F.tower.history (ind k)).rescale (c k) (hc k)).eventCount)).IncomingSlab
          (((F.tower.history (ind k)).rescale (c k) (hc k)).time
            (Fin.last ((F.tower.history (ind k)).rescale (c k) (hc k)).eventCount)) (s k)),
        (∀ k, (G k).flow.base.metric (((F.tower.history (ind k)).rescale (c k) (hc k)).time
            (Fin.last ((F.tower.history (ind k)).rescale (c k) (hc k)).eventCount)) =
          ((F.tower.history (ind k)).rescale (c k) (hc k)).initialMetric
            (Fin.last ((F.tower.history (ind k)).rescale (c k) (hc k)).eventCount)) →
        ∀ k, Perelman.PhiAlmostNonnegative (G k).flow
          (Ico (((F.tower.history (ind k)).rescale (c k) (hc k)).time
            (Fin.last ((F.tower.history (ind k)).rescale (c k) (hc k)).eventCount)) (s k) ∩
            Ici (1 / 2)) phi) := by
  obtain ⟨Phi, hPhi, hP⟩ := hpinch_rescaled_late.{u} (T₁ := 1 / 2) (by norm_num)
  choose a₀ ha₀ hHI using hinit
  choose pF hpF using hrecT
  have recordsF : ∀ n i, GeometricCutoffRecord (F.tower.history n).toHistory i (pF n) :=
    fun n => (hpF n).some
  have hK := fun (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) =>
    hP (fun k => F.tower.history (ind k)) c hc (fun k => pF (ind k)) (fun k => recordsF (ind k))
      (fun k => a₀ (ind k)) (fun k => ha₀ (ind k)) (fun k => hHI (ind k)) (fun _ => 1 / 2)
      (fun _ => le_rfl)
  exact ⟨Phi, hPhi, fun ind c hc k i' => (hK ind c hc).1 k i',
    fun ind c hc s G hG k => (hK ind c hc).2 s G hG k⟩

theorem exists_admissiblePinchingFunction_with_eventual_slab_control_of_hamiltonIvey {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hinit : ∀ n, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x,
      InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hrecT : ∀ n, ∃ pF : CutoffParameters,
      Nonempty (∀ i, GeometricCutoffRecord (F.tower.history n).toHistory i pF)) :
    ∃ phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction phi ∧
      (∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) →
              4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
        ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
        ∀ᶠ k in atTop, ∀ i' : Fin (Kh k).eventCount,
          Perelman.PhiAlmostNonnegative ((Kh k).event i').incoming.flow
            (Ico ((Kh k).time i'.castSucc) ((Kh k).time i'.succ) ∩ Ici (1 / 2)) phi) ∧
      (∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
        (s : ℕ → ℝ) (G : ∀ k, (((F.tower.history (ind k)).rescale (c k) (hc k)).stage
          (Fin.last ((F.tower.history (ind k)).rescale (c k) (hc k)).eventCount)).IncomingSlab
          (((F.tower.history (ind k)).rescale (c k) (hc k)).time
            (Fin.last ((F.tower.history (ind k)).rescale (c k) (hc k)).eventCount)) (s k)),
        (∀ k, (G k).flow.base.metric (((F.tower.history (ind k)).rescale (c k) (hc k)).time
            (Fin.last ((F.tower.history (ind k)).rescale (c k) (hc k)).eventCount)) =
          ((F.tower.history (ind k)).rescale (c k) (hc k)).initialMetric
            (Fin.last ((F.tower.history (ind k)).rescale (c k) (hc k)).eventCount)) →
        ∀ k, Perelman.PhiAlmostNonnegative (G k).flow
          (Ico (((F.tower.history (ind k)).rescale (c k) (hc k)).time
            (Fin.last ((F.tower.history (ind k)).rescale (c k) (hc k)).eventCount)) (s k) ∩
            Ici (1 / 2)) phi) := by
  obtain ⟨Phi, hPhi, hev, hfin⟩ := exists_admissiblePinchingFunction_of_hamiltonIvey F hinit hrecT
  refine ⟨Phi, hPhi, ?_, hfin⟩
  intro ind c hc
  intros
  exact Eventually.of_forall fun k i' => hev ind c hc k i'

theorem hpinch_slot_threshold {Kh : ObservedHistory.{u}} {phi : ℝ → ℝ}
    (h : ∀ i' : Fin Kh.eventCount, Perelman.PhiAlmostNonnegative (Kh.event i').incoming.flow
      (Ico (Kh.time i'.castSucc) (Kh.time i'.succ) ∩ Ici (1 / 2)) phi) (T₀ : ℝ) :
    ∀ i' : Fin Kh.eventCount, Perelman.PhiAlmostNonnegative (Kh.event i').incoming.flow
      (Ico (Kh.time i'.castSucc) (Kh.time i'.succ) ∩ Ici (max T₀ (1 / 2))) phi :=
  fun i' => _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.phiAlmostNonnegative_mono (h i')
    (inter_subset_inter_right _ (Ici_subset_Ici.mpr (le_max_right T₀ (1 / 2))))

end DifferentialGeometry.RicciFlow.Surgery.Topology
