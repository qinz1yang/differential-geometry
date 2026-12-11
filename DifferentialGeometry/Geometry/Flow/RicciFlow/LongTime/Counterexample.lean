module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DepthExtensionCenterFamily
public import DifferentialGeometry.Analysis.Calculus.DiagonalSelection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularCrossingScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CenterHistoryDistance
public import DifferentialGeometry.Topology.Sequences.UniformEventually
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DecoupledAncientWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialCanonicalConstants

public section

section


set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.false_of_rerun_decoupled :
    ∃ epsW : ℝ, 0 < epsW ∧ ∀ ηout : ℝ, 0 < ηout → ηout < 1 / 11 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {εsel C1' C2' : ℝ} {Ctime' : ℝ≥0}, ηout ≤ εsel → εsel < 1 / 11 →
      C ≤ C1' → C ≤ C2' → C.toNNReal ≤ Ctime' → ∀ εin : ℝ, 0 < εin → εin ≤ epsW →
      ∀ (H : ℕ → EventData.ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
      (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (_hR : ∀ n, 0 < R n),
      (∀ n, metricScalarAt ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) = R n) →
      Tendsto R atTop atTop →
      (∀ A T : ℝ, 0 < A → 0 < T → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        (H n).isTracedRegion (t n) (y n) (A / Real.sqrt (R n)) (T / R n) (K * R n)) →
      ∀ {r₀ w : ℝ}, 0 < r₀ → 0 < w →
      (∀ᶠ n in atTop,
        ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stageAt (t n)).Carrier
            ((H n).stageMetric ((H n).activeStage (t n)) (t n))
            (riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
              (r₀ / Real.sqrt (R n)))) →
      ∀ {κ : ℝ}, 0 < κ → ∀ ρnc : ℕ → ℝ,
      Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (H n).isParabolicallyRmControlledBall v
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'') →
      ∀ {Phi : ℝ → ℝ}, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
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
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
        (v : ℝ) < t n → (H n).time ((H n).activeStage v) < v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
          qs n < metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) →
          ∃ Wt : SpatialCanonicalWitness ((H n).stageMetric ((H n).activeStage v) v) εin C1s C2s
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)),
            Wt.capTubeHasNeckChart εin) →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
        (v : ℝ) < t n → (H n).time ((H n).activeStage v) < v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
          qcan n < metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) →
          |derivWithin (fun v' => metricScalarAt ((H n).stageMetric ((H n).activeStage v) v')
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)))
            (Iic (v : ℝ)) v| ≤
            Ctime * metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) ^ 2) →
      (∀ n, ¬ (H n).HasSpatialCanonicalTimeControl εsel C1' C2' Ctime' (t n) (y n)) →
      False := by
  obtain ⟨epsW, hepsW, hB⟩ := EventData.ObservedHistory.ancientWitness_decoupled.{u}
  refine ⟨epsW, hepsW, fun ηout hηout hsmall => ?_⟩
  obtain ⟨C, hC, hB'⟩ := hB ηout hηout hsmall
  refine ⟨C, hC, fun {εsel C1' C2' Ctime'} hηs hss hC1 hC2 hCt εin hεin hεW => ?_⟩
  intro H t y R hR hscal hRlim htraced r₀ w hr₀ hw hseed κ hκ ρnc hradii hkappa Phi hPhi hpinch
    C1s C2s Cs Cq Ctime qs qcan hqs hqcan hwit hderiv hsel
  obtain ⟨-, ψ, hψ, hev⟩ := hB' εin hεin hεW H t y R hR hscal hRlim htraced hr₀ hw hseed hκ ρnc
    hradii hkappa hPhi hpinch hqs hqcan hwit hderiv
  exact EventData.ObservedHistory.false_of_not_good_of_eventually_good_decoupled hηs hss hC1 hC2 hCt H t y hsel
    ⟨ψ, hψ, hev⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime

end
end

section


set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.footprint_of_tracedRegion (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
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
  have hf : H.activeStage a ≤ i.castSucc := H.activeStage_le_castSucc i a hlt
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

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.witnessStability :
    ∃ epsW : ℝ, 0 < epsW ∧ ∀ ηout : ℝ, 0 < ηout → ηout < 1 / 11 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {εsel C1' C2' : ℝ} {Ctime' : ℝ≥0}, ηout ≤ εsel → εsel < 1 / 11 →
      C ≤ C1' → C ≤ C2' → C.toNNReal ≤ Ctime' → ∀ εin : ℝ, 0 < εin → εin ≤ epsW →
      ∀ (H : ℕ → EventData.ObservedHistory.{u}) (j : ∀ n, Fin ((H n).eventCount + 1))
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
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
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
        ∀ tr : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage v)
          ((H n).activeStage ((H n).stageTime (j n)))
          ((H n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (H n).isParabolicallyRmControlledBall v
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'') →
      ∀ {Phi : ℝ → ℝ}, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage ((H n).stageTime (j n)))
            ((H n).stageTime (j n))) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ (H n).stageTime (j n)),
          (H n).time (j n) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage v)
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
        ∀ tr : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage v)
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
        ∀ tr : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage v)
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
  obtain ⟨epsW, hepsW, hB⟩ := EventData.ObservedHistory.false_of_rerun_decoupled.{u}
  refine ⟨epsW, hepsW, fun ηout h1 h2 => ?_⟩
  obtain ⟨C, hC, hB⟩ := hB ηout h1 h2
  exact ⟨C, hC, fun hηs hss hC1 hC2 hCt εin hεin hεW H j y R hR =>
    hB hηs hss hC1 hC2 hCt εin hεin hεW H (fun n => (H n).stageTime (j n)) y R hR⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime

end
end



set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem eventually_centerScalar_gt_of_regularCrossing (H : EventData.ObservedHistory.{u})
    (i : Fin H.eventCount) {p' : (H.stage i.castSucc).Carrier} {q : (H.stage i.succ).Carrier}
    (hcross : (H.event i).RegularCrossing p' q) {C : ℝ}
    (hC : C < metricScalarAt (H.event i).outputMetric q) :
    ∀ᶠ t in 𝓝[<] H.time i.succ, ∀ (tt : Icc (0 : ℝ) H.horizon), (tt : ℝ) = t →
      ∀ y' : (H.stageAt tt).Carrier, HEq y' p' →
        C < metricScalarAt (H.stageMetric (H.activeStage tt) tt) y' := by
  have hp : p' ∈ (H.event i).incoming.terminalRegularOpen :=
    hcross.mem_terminalRegularRegion (H.event i)
  have h := (H.event i).terminal.tendsto_metricScalarAt ⟨p', hp⟩
  rw [EventData.MetricCutCapEvent.RegularCrossing.scalar_eq (H.event i) (p := ⟨p', hp⟩) hcross] at h
  have hev := h.eventually (lt_mem_nhds hC)
  have hIoo : Ioo (H.time i.castSucc) (H.time i.succ) ∈ 𝓝[<] H.time i.succ :=
    Ioo_mem_nhdsLT (H.time_strictMono i.castSucc_lt_succ)
  filter_upwards [hev, hIoo] with t ht hts
  intro tt htt y' hy'
  have hact : H.activeStage tt = i.castSucc :=
    (H.mem_stageDomain_iff tt i.castSucc).mp (by
      simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
        (show (tt : ℝ) ∈ Ico (H.time i.castSucc) (H.time i.succ) from
          ⟨htt ▸ hts.1.le, htt ▸ hts.2⟩))
  rw [H.scalar_stage_castSucc_of_heq i hact.symm tt p' y' hy', htt]
  exact ht

theorem false_of_depthExtendable_of_bad {Hs : ℕ → EventData.ObservedHistory.{u}}
    {ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier}
    {R : ℕ → ℝ} {σ : ℕ → ℕ} {T r : ℝ} (hσ : StrictMono σ) (hr : 0 < r) (hR : ∀ n, 0 < R n)
    (hDE : EventData.ObservedHistory.DepthExtendable Hs ts ys R σ T)
    (hbad : ∀ n, ¬ (Hs n).isTracedRegion (ts n) (ys n) (r / Real.sqrt (R n)) (T / R n)
      ((n : ℝ) * R n)) : False := by
  obtain ⟨K₀, hK₀, hev⟩ := hDE r hr
  exact Filter.false_of_eventually_mono_of_not_le_mul
    (P := fun n K => (Hs n).isTracedRegion (ts n) (ys n)
      (r / Real.sqrt (R n)) (T / R n) K)
    (fun n {K K'} hK hKK' hP => hP.mono_bound hK hKK') hR hσ
    ⟨K₀, hK₀, hev⟩ hbad

theorem false_of_forall_not_isTracedRegion :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
      {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {pF : Surgery.Topology.CutoffParameters}
      (records : ∀ n (e : Fin (F.tower.history n).eventCount),
        Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory e pF),
      (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
      pF.modelAccuracy ≤ ε₀ → 2 ≤ pF.modelOrder →
      DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < pF.modelRadius →
      (
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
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
        ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ k in atTop,
          ∀ (e : Fin (Kh k).eventCount) b, (σ k : ℝ) - T / R k < (Kh k).time e.succ →
            2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R k) <
              (((records (ind k) e).rescale (c k) (hc k)).static b).neck.scale) →
      ∀ (T r : ℝ), 0 < T → 0 < r →
      (∀ m : ℕ, ¬ (
        ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
          let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
            ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
          ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
            (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
          ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
            (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
            (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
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
          ∀ᶠ k in atTop, ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
            (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
            ((Kh k).event (i k)).RegularCrossing p' q →
            ∀ᶠ t in 𝓝[<] (Kh k).time (i k).succ,
              ∀ (tt : Icc (0 : ℝ) (Kh k).horizon), (tt : ℝ) = t →
              ∀ y' : ((Kh k).stageAt tt).Carrier, HEq y' p' →
                (Kh k).isTracedRegion tt y' (r / Real.sqrt (R k)) (T / R k) ((m : ℝ) * R k))) →
      (
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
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
        ∀ (pm : ∀ k, ((Kh k).stage (i k).castSucc).Carrier)
          (t : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y' : ∀ k, ((Kh k).stageAt (t k)).Carrier)
          (hat : ∀ k, aSeed k ≤ t k) (hts : ∀ k, t k ≤ σ k),
          (∀ k, HEq (y' k) (pm k)) →
          (∀ k, ∃ wp : ((Kh k).stage (i k).succ).Carrier, HEq (y k) wp ∧
            ((Kh k).event (i k)).RegularCrossing (pm k) wp) →
          (∀ k, (Kh k).time (i k).castSucc < (t k : ℝ) ∧ (t k : ℝ) < (Kh k).time (i k).succ) →
          (∀ k, (σ k : ℝ) - t k ≤ 1 / R k) →
          (∀ k, metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k)) (y' k) <
            2 * R k) →
          (∀ k, R k / 2 <
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k)) (y' k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvt : v ≤ t k),
            (t k : ℝ) - (L k - 2) ^ 2 / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvt.trans ((hts k).trans (hsT k))))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k))
                    ((seedTrace k).point ((Kh k).activeStage (t k))
                      ((Kh k).activeStage_mono (hat k))
                      ((Kh k).activeStage_mono ((hts k).trans (hsT k)))) (y' k) +
                  ENNReal.ofReal ((L k - 2) / Real.sqrt (R k)) →
              4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ k, ¬ (Kh k).isTracedRegion (t k) (y' k) (r / Real.sqrt (R k)) (T / R k)
            ((k : ℝ) * R k)) →
          False) →
      False := by
  obtain ⟨ε₀, hε₀, hE1⟩ := exists_R4_center_family.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F ε C1 C2 Ctime pF records hcanF hacc hord hrad hsepWK T r hT hr hneg hcont
  have h0 := hneg
  simp only [not_forall, Filter.not_eventually, exists_prop] at h0
  choose ind c hc Tn pT hTc aSeed haT hclock hone hsm seedTrace σ y R hsT has L hRdef hRpos hRr
    hL hsel hgood haS hTnS hroom hradii i hi hbad using h0
  have hsep1 : ∀ m, ∀ᶠ k in atTop, ∀ b, 2 * max (3 / ((1 : ℝ) / 100) ^ 2) (1 * R m k) <
      (((records (ind m k) (i m k)).rescale (c m k) (hc m k)).static b).neck.scale := by
    intro m
    filter_upwards [hsepWK (ind m) (c m) (hc m) (Tn m) (pT m) (hTc m) (aSeed m) (haT m)
      (hclock m) (hone m) (hsm m) (seedTrace m) (σ m) (y m) (R m) (hsT m) (has m) (L m)
      (hRdef m) (hRpos m) (hRr m) (hL m) (hsel m) (hgood m) (haS m) (hTnS m) (hroom m)
      (hradii m) (i m) (hi m) 1 one_pos 1 zero_le_one] with k hk b
    refine hk (i m k) b ?_
    rw [← hi m k]
    exact sub_lt_self _ (one_div_pos.mpr (hRpos m k))
  obtain ⟨κ, hκ⟩ := DifferentialGeometry.Analysis.Calculus.exists_diag_pick hbad
    (E := fun m T k => (aSeed m k : ℝ) ≤ σ m k - T / R m k ∧
      (Tn m k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ m k : ℝ) - T / R m k)
    (Fd := fun m T k => T + 1 ≤ L m k ∧
      T ≤ R m k * ((σ m k : ℝ) - ((Tn m k : ℝ) - 1 ^ (2 : ℕ) / 2)) ∧
      T ≤ 1 / 200 * Real.sqrt (R m k) ∧
      ∀ b, 2 * max (3 / ((1 : ℝ) / 100) ^ 2) (1 * R m k) <
        (((records (ind m k) (i m k)).rescale (c m k) (hc m k)).static b).neck.scale)
    (fun m T hT => (haS m T hT).and (hTnS m T hT))
    (fun m T => ((hL m).eventually_ge_atTop (T + 1)).and (((hroom m).eventually_ge_atTop T).and
      (((hradii m).eventually_ge_atTop T).and (hsep1 m))))
  have hmk : ∀ m : ℕ, (m : ℝ) ≤ (κ m : ℝ) := fun m => Nat.cast_le.mpr (hκ m).2.2.2
  have hRpos' : ∀ m, 0 < R m (κ m) := fun m => hRpos m (κ m)
  have hTc' : ∀ m : ℕ, (m : ℝ) + 1 ≤ c m (κ m) * (Tn m (κ m) : ℝ) := fun m =>
    le_trans (add_le_add (hmk m) (le_refl (1 : ℝ))) (hTc m (κ m))
  have hRr' : ∀ m : ℕ, (m : ℝ) + 1 ≤ R m (κ m) := fun m =>
    le_trans (add_le_add (hmk m) (le_refl (1 : ℝ))) (hRr m (κ m))
  have hL' : Tendsto (fun m => L m (κ m)) atTop atTop :=
    DifferentialGeometry.Analysis.Calculus.tendsto_of_diag fun m =>
      (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)).trans (hκ m).2.2.1.1
  have hroom' : Tendsto (fun m => R m (κ m) * ((σ m (κ m) : ℝ) -
      ((Tn m (κ m) : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop :=
    DifferentialGeometry.Analysis.Calculus.tendsto_of_diag
      (L := fun m k => R m k * ((σ m k : ℝ) - ((Tn m k : ℝ) - 1 ^ (2 : ℕ) / 2)))
      fun m => (hκ m).2.2.1.2.1
  have hradii' : Tendsto (fun m => 1 / 200 * Real.sqrt (R m (κ m))) atTop atTop :=
    DifferentialGeometry.Analysis.Calculus.tendsto_of_diag (L := fun m k => 1 / 200 * Real.sqrt (R m k))
      fun m => (hκ m).2.2.1.2.2.1
  have haS' : ∀ T : ℝ, 0 < T → ∀ᶠ m in atTop,
      (aSeed m (κ m) : ℝ) ≤ σ m (κ m) - T / R m (κ m) :=
    DifferentialGeometry.Analysis.Calculus.eventually_of_diag
      (E := fun m T k => (aSeed m k : ℝ) ≤ σ m k - T / R m k)
      (fun m T T' k hTT' h =>
        le_trans h (sub_le_sub_left (div_le_div_of_nonneg_right hTT' (hRpos m k).le) _))
      fun m => (hκ m).2.1.1
  have hTnS' : ∀ T : ℝ, 0 < T → ∀ᶠ m in atTop,
      (Tn m (κ m) : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ m (κ m) : ℝ) - T / R m (κ m) :=
    DifferentialGeometry.Analysis.Calculus.eventually_of_diag
      (E := fun m T k => (Tn m k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ m k : ℝ) - T / R m k)
      (fun m T T' k hTT' h =>
        le_trans h (sub_le_sub_left (div_le_div_of_nonneg_right hTT' (hRpos m k).le) _))
      fun m => (hκ m).2.1.2
  let K : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun m =>
    (F.tower.history (ind m (κ m))).rescale (c m (κ m)) (hc m (κ m))
  have hasl : ∀ m, (aSeed m (κ m) : ℝ) < σ m (κ m) := fun m => by
    have h1 := (hκ m).2.1.1
    have h2 : 0 < ((m : ℝ) + 1) / R m (κ m) :=
      div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one) (hRpos m (κ m))
    exact h1.trans_lt (sub_lt_self _ h2)
  have hf : ∀ m, (K m).toHistory.activeStage (aSeed m (κ m)) ≤ (i m (κ m)).castSucc := fun m =>
    EventData.ObservedHistory.activeStage_le_castSucc (K m).toHistory (i m (κ m)) (aSeed m (κ m))
      ((hasl m).trans_eq (hi m (κ m)))
  have hl : ∀ m, (i m (κ m)).succ ≤ (K m).toHistory.activeStage (Tn m (κ m)) := fun m =>
    (EventData.ObservedHistory.activeStage_eq_succ_of_time (K m).toHistory (i m (κ m)) (σ m (κ m)) (hi m (κ m))).symm.le.trans
      ((K m).toHistory.activeStage_mono (hsT m (κ m)))
  obtain ⟨pm, t, y', hat, hts, hB, hy', hclose, hgood'⟩ := hE1 (eps := ε) (C1' := C1)
    (C2' := C2) (Ctime' := Ctime) K (fun m => i m (κ m))
    (q := fun m => pF.rescale (c m (κ m)) (hc m (κ m)))
    (fun m => (records (ind m (κ m)) (i m (κ m))).rescale (c m (κ m)) (hc m (κ m)))
    (fun m => Tn m (κ m)) (fun m => aSeed m (κ m)) (fun m => σ m (κ m))
    (fun m => haT m (κ m)) (fun m => hsT m (κ m)) (fun m => has m (κ m))
    (fun m => pT m (κ m)) (fun m => seedTrace m (κ m)) (fun m => y m (κ m))
    (fun m => R m (κ m)) (fun m => L m (κ m)) hRpos'
    (fun m => by
      simpa only [zero_add, one_add_one_eq_two] using
        (add_le_add (add_le_add (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
          (le_refl (1 : ℝ))) (le_refl (1 : ℝ))).trans
          (hκ m).2.2.1.1)
    hasl (fun m => hi m (κ m)) hf hl
    (fun m => ((records (ind m (κ m)) (i m (κ m))).rescale (c m (κ m))
      (hc m (κ m))).old_eq_retained)
    (fun m b => ((records (ind m (κ m)) (i m (κ m))).static b).hasCanonicalWindow_rescale
      (hcanF _ _ b) _ _)
    (fun _ => hacc) (fun _ => hord) (fun _ => hrad)
    (fun m b => by
      refine scalar_lt_half_scale_of_sep_seed ((hκ m).2.2.1.2.2.2 b) ?_
      have h1 := EventData.ObservedHistory.seed_scalar_le_of_smallParabolic (K m).toHistory (haT m (κ m))
        (hsm m (κ m)) (hclock m (κ m)) (seedTrace m (κ m)) (σ m (κ m)) (has m (κ m))
        (hsT m (κ m)) (i m (κ m)).succ
        (EventData.ObservedHistory.activeStage_eq_succ_of_time (K m).toHistory (i m (κ m)) (σ m (κ m)) (hi m (κ m)))
        ((hf m).trans (Fin.castSucc_lt_succ (i := i m (κ m))).le) (hl m)
      rw [hi m (κ m), EventData.ObservedHistory.stageMetric_succ_time] at h1
      exact h1.trans (by norm_num))
    (fun m wp hwp b => by
      refine scalar_lt_half_scale_of_sep ((hκ m).2.2.1.2.2.2 b) ?_
      have h := EventData.ObservedHistory.scalar_eq_of_heq (K m).toHistory (i m (κ m))
        (hi m (κ m)) hwp
      rw [← hRdef m (κ m)] at h
      exact h.symm.le.trans_eq (one_mul _).symm)
    (fun m => hgood m (κ m))
    (fun m pm' t' =>
      (∃ wp : ((K m).toHistory.stage (i m (κ m)).succ).Carrier, HEq (y m (κ m)) wp ∧
        ((K m).toHistory.event (i m (κ m))).RegularCrossing pm' wp) ∧
      ((K m).time (i m (κ m)).castSucc < t' ∧ t' < (K m).time (i m (κ m)).succ) ∧
      (∀ (tt : Icc (0 : ℝ) (K m).toHistory.horizon), (tt : ℝ) = t' →
        ∀ yy : ((K m).toHistory.stageAt tt).Carrier, HEq yy pm' →
          metricScalarAt ((K m).toHistory.stageMetric ((K m).toHistory.activeStage tt) tt) yy <
            2 * R m (κ m)) ∧
      (∀ (tt : Icc (0 : ℝ) (K m).toHistory.horizon), (tt : ℝ) = t' →
        ∀ yy : ((K m).toHistory.stageAt tt).Carrier, HEq yy pm' →
          R m (κ m) / 2 <
            metricScalarAt ((K m).toHistory.stageMetric ((K m).toHistory.activeStage tt) tt) yy) ∧
      ∃ tt : Icc (0 : ℝ) (K m).toHistory.horizon, (tt : ℝ) = t' ∧
        ∃ yy : ((K m).toHistory.stageAt tt).Carrier, HEq yy pm' ∧
          ¬ (K m).toHistory.isTracedRegion tt yy (r / Real.sqrt (R m (κ m)))
            (T / R m (κ m)) ((m : ℝ) * R m (κ m)))
    (fun m => by
      obtain ⟨p', q, hq, hcr, hfr⟩ := (hκ m).1
      refine ⟨p', q, hq, hcr, ?_⟩
      have hRoutput := EventData.ObservedHistory.scalar_eq_of_heq (K m).toHistory (i m (κ m))
        (hi m (κ m)) hq
      rw [← hRdef m (κ m)] at hRoutput
      have hR2 : metricScalarAt ((K m).toHistory.event (i m (κ m))).outputMetric q <
          2 * R m (κ m) := by
        rw [← hRoutput]
        exact (lt_add_of_pos_right _ (hRpos m (κ m))).trans_eq (two_mul _).symm
      have hcmp := EventData.ObservedHistory.eventually_centerScalar_lt_of_regularCrossing
        (K m).toHistory (i m (κ m)) hcr hR2
      have hR3 : R m (κ m) / 2 <
          metricScalarAt ((K m).toHistory.event (i m (κ m))).outputMetric q := by
        rw [← hRoutput]
        exact half_lt_self (hRpos m (κ m))
      have hcmpL := eventually_centerScalar_gt_of_regularCrossing
        (K m).toHistory (i m (κ m)) hcr hR3
      have hslab : ∀ᶠ t' in 𝓝[<] (K m).time (i m (κ m)).succ,
          t' ∈ Ioo ((K m).time (i m (κ m)).castSucc) ((K m).time (i m (κ m)).succ) :=
        Ioo_mem_nhdsLT ((K m).time_strictMono (Fin.castSucc_lt_succ (i := i m (κ m))))
      exact (hfr.and_eventually (hcmp.and (hcmpL.and hslab))).mono fun t' h =>
        ⟨⟨q, hq, hcr⟩, h.2.2.2, h.2.1, h.2.2.1, h.1⟩)
  have hcross := fun k => (hB k).1
  have hslab := fun k => (hB k).2.1
  have hcmp := fun k => (hB k).2.2.1 (t k) rfl (y' k) (hy' k)
  have hcmpL := fun k => (hB k).2.2.2.1 (t k) rfl (y' k) (hy' k)
  have hbadTR : ∀ k, ¬ (K k).toHistory.isTracedRegion (t k) (y' k) (r / Real.sqrt (R k (κ k)))
      (T / R k (κ k)) ((k : ℝ) * R k (κ k)) := by
    intro k
    obtain ⟨tt, htt, yy, hyy, hn⟩ := (hB k).2.2.2.2
    obtain rfl : tt = t k := Subtype.ext htt
    obtain rfl : yy = y' k := eq_of_heq (hyy.trans (hy' k).symm)
    exact hn
  exact hcont (fun m => ind m (κ m)) (fun m => c m (κ m)) (fun m => hc m (κ m))
    (fun m => Tn m (κ m)) (fun m => pT m (κ m)) hTc' (fun m => aSeed m (κ m))
    (fun m => haT m (κ m)) (fun m => hclock m (κ m)) (fun m => hone m (κ m))
    (fun m => hsm m (κ m)) (fun m => seedTrace m (κ m)) (fun m => σ m (κ m))
    (fun m => y m (κ m)) (fun m => R m (κ m)) (fun m => hsT m (κ m)) (fun m => has m (κ m))
    (fun m => L m (κ m)) (fun m => hRdef m (κ m)) hRpos' hRr' hL' (fun m => hsel m (κ m))
    (fun m => hgood m (κ m)) haS' hTnS' hroom' hradii' (fun m => i m (κ m))
    (fun m => hi m (κ m)) pm t y' hat hts hy' hcross hslab hclose hcmp hcmpL hgood' hbadTR

end DifferentialGeometry.RicciFlow.LongTime
