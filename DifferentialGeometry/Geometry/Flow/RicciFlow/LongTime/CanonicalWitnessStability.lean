module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DecoupledPrecision

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)

namespace ObservedHistory

universe u

theorem activeStage_le_castSucc_of_lt (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    {a : Icc (0 : ℝ) H.horizon} (ha : (a : ℝ) < H.time i.succ) :
    H.activeStage a ≤ i.castSucc := by
  have h1 : H.time (H.activeStage a) < H.time i.succ := (H.activeStage_time_le a).trans_lt ha
  exact Fin.le_castSucc_iff.mpr (H.time_strictMono.lt_iff_lt.mp h1)

theorem footprint_of_tracedRegion (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    {y : (H.stageAt (H.stageTime i.succ)).Carrier} {ρ τ K : ℝ}
    (h : H.isTracedRegion (H.stageTime i.succ) y ρ τ K) :
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage (H.stageTime i.succ))
        (H.stageTime i.succ)) y ρ,
      ∃ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier),
        HEq x q ∧ (H.event i).RegularCrossing p' q ∧
        ∃ hp : p' ∈ (H.event i).incoming.terminalRegularOpen,
          normSq0S (H.event i).terminal.metric ⟨p', hp⟩ 4
            (metricRm04At (H.event i).terminal.metric ⟨p', hp⟩) ≤ K ^ 2 := by
  obtain ⟨-, hτ, a, hat, ha, htr⟩ := h
  intro x hx
  obtain ⟨A, hA⟩ := htr x hx
  have hlt : (a : ℝ) < H.time i.succ := by
    have : ((H.stageTime i.succ : Icc (0 : ℝ) H.horizon) : ℝ) = H.time i.succ := rfl
    rw [ha, this]
    linarith
  have hf : H.activeStage a ≤ i.castSucc := activeStage_le_castSucc_of_lt H i hlt
  have hj : H.activeStage (H.stageTime i.succ) = i.succ := H.activeStage_stageTime i.succ
  have hl : i.succ ≤ H.activeStage (H.stageTime i.succ) := hj.symm.le
  have key : ∀ (k : Fin (H.eventCount + 1)) (hk : k = i.succ) (h1 : H.activeStage a ≤ k)
      (h2 : k ≤ H.activeStage (H.stageTime i.succ)),
      HEq (A.point k h1 h2) (A.point i.succ (hf.trans Fin.castSucc_lt_succ.le) hl) := by
    intro k hk h1 h2
    subst hk
    rfl
  refine ⟨A.point i.castSucc hf (Fin.castSucc_lt_succ.le.trans hl),
    A.point i.succ (hf.trans Fin.castSucc_lt_succ.le) hl, ?_, A.crossing i hf hl,
    (A.crossing i hf hl).mem_terminalRegularRegion (H.event i), hA.2 i hf hl⟩
  exact (heq_of_eq A.endpoint_eq.symm).trans (key _ hj _ le_rfl)

theorem witnessStability :
    ∃ epsW : ℝ, 0 < epsW ∧ ∀ ηout : ℝ, 0 < ηout → ηout < 1 / 11 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {εsel C1' C2' : ℝ} {Ctime' : ℝ≥0}, ηout ≤ εsel → εsel < 1 / 11 →
      C ≤ C1' → C ≤ C2' → C.toNNReal ≤ Ctime' → ∀ εin : ℝ, 0 < εin → εin ≤ epsW →
      ∀ (H : ℕ → ObservedHistory.{u}) (j : ∀ n, Fin ((H n).eventCount + 1))
      (y : ∀ n, ((H n).stageAt ((H n).stageTime (j n))).Carrier) (R : ℕ → ℝ) (_hR : ∀ n, 0 < R n),
      (∀ n, metricScalarAt ((H n).stageMetric ((H n).activeStage ((H n).stageTime (j n)))
          ((H n).stageTime (j n))) (y n) = R n) →
      Tendsto R atTop atTop →
      (∀ A T : ℝ, 0 < A → 0 < T → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        (H n).isTracedRegion ((H n).stageTime (j n)) (y n) (A / Real.sqrt (R n)) (T / R n)
          (K * R n)) →
      ∀ {r₀ w : ℝ}, 0 < r₀ → 0 < w →
      (∀ᶠ n in atTop,
        ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
          Integral.Measure.riemannianVolumeMeasure ThreeModel
            ((H n).stageAt ((H n).stageTime (j n))).Carrier
            ((H n).stageMetric ((H n).activeStage ((H n).stageTime (j n))) ((H n).stageTime (j n)))
            (riemannianBallOf ((H n).stageMetric ((H n).activeStage ((H n).stageTime (j n)))
              ((H n).stageTime (j n))) (y n)
              (r₀ / Real.sqrt (R n)))) →
      ∀ {κ : ℝ}, 0 < κ → ∀ ρnc : ℕ → ℝ,
      Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage ((H n).stageTime (j n)))
            ((H n).stageTime (j n))) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ (H n).stageTime (j n)),
          (H n).time (j n) - T / R n ≤ v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v)
          ((H n).activeStage ((H n).stageTime (j n)))
          ((H n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (H n).isParabolicallyRmControlledBall v
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            Geometry.Collapse.ballVolume ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'') →
      ∀ {Phi : ℝ → ℝ}, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage ((H n).stageTime (j n)))
            ((H n).stageTime (j n))) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ (H n).stageTime (j n)),
          (H n).time (j n) - T / R n ≤ v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v)
          ((H n).activeStage ((H n).stageTime (j n)))
          ((H n).activeStage_mono hvt) x,
          curvatureOperatorLowerBoundAt ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
            (metricAlgebraicCurvatureTensorAt ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)))
            (Phi (metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))))) →
      ∀ {C1s C2s Cs Cq : ℝ} {Ctime : ℝ≥0} {qs qcan : ℕ → ℝ},
      (∀ n, qs n ≤ Cs * R n) → (∀ n, qcan n ≤ Cq * R n) →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage ((H n).stageTime (j n)))
            ((H n).stageTime (j n))) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ (H n).stageTime (j n)),
          (H n).time (j n) - T / R n ≤ v →
        (v : ℝ) < (H n).time (j n) → (H n).time ((H n).activeStage v) < v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v)
          ((H n).activeStage ((H n).stageTime (j n)))
          ((H n).activeStage_mono hvt) x,
          qs n < metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) →
          ∃ Wt : SpatialCanonicalWitness ((H n).stageMetric ((H n).activeStage v) v) εin C1s C2s
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)),
            Wt.capTubeHasNeckChart εin) →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage ((H n).stageTime (j n)))
            ((H n).stageTime (j n))) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ (H n).stageTime (j n)),
          (H n).time (j n) - T / R n ≤ v →
        (v : ℝ) < (H n).time (j n) → (H n).time ((H n).activeStage v) < v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v)
          ((H n).activeStage ((H n).stageTime (j n)))
          ((H n).activeStage_mono hvt) x,
          qcan n < metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) →
          |derivWithin (fun v' => metricScalarAt ((H n).stageMetric ((H n).activeStage v) v')
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)))
            (Iic (v : ℝ)) v| ≤
            Ctime * metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) ^ 2) →
      (∀ n, ¬ (H n).HasSpatialCanonicalTimeControl εsel C1' C2' Ctime'
        ((H n).stageTime (j n)) (y n)) →
      False := by
  obtain ⟨epsW, hepsW, hB⟩ := false_of_rerun_decoupled.{u}
  refine ⟨epsW, hepsW, fun ηout h1 h2 => ?_⟩
  obtain ⟨C, hC, hB⟩ := hB ηout h1 h2
  exact ⟨C, hC, fun hηs hss hC1 hC2 hCt εin hεin hεW H j y R hR =>
    hB hηs hss hC1 hC2 hCt εin hεin hεW H (fun n => (H n).stageTime (j n)) y R hR⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
