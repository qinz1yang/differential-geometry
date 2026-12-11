module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TracedRegionAncientLimitScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitSurvivorCanonicalWitnessLocalFlow
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedLimitOrientation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitSurvivorCanonicalWitness
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitCanonicalWitness
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.Topology.Manifold

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (IsAncientKappaSolution PointedFlowScalarAtBase)
open DifferentialGeometry.Geometry.Neck (ancientTimeInterval)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (CanonicalWitness)
open DifferentialGeometry.RicciFlow.Surgery.Topology (eventually_exists_canonicalWitness_survivor_of_normalized_local_flow_limit exists_spatialCanonicalWitness_of_canonicalWitness_restrictOpen isAncientKappaSolution_flowOfMetric_of_curvatureOperator_nonnegative)
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.Topology.ThreeManifold.CapCore (ThreeSpaceModel)




open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (mem_Icc_of_mem_window riemannianBallOf_scaleMetric_eq)

open DifferentialGeometry.RicciFlow.Surgery.Topology (scalar_derivative_bounds_of_local_canonicalWitness)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private local instance {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [SigmaCompactSpace M] (U : Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen Background.ThreeModel U.isOpen)

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem ancientWitness_decoupled :
    ∃ epsW : ℝ, 0 < epsW ∧ ∀ ηout : ℝ, 0 < ηout → ηout < 1 / 11 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ εin : ℝ, 0 < εin → εin ≤ epsW →
      ∀ (H : ℕ → ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
      (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n),
      (∀ n, metricScalarAt ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) = R n) →
      Tendsto R atTop atTop →
      (∀ A T : ℝ, 0 < A → 0 < T → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        (H n).isTracedRegion (t n) (y n) (A / Real.sqrt (R n)) (T / R n) (K * R n)) →
      ∀ {r₀ w : ℝ}, 0 < r₀ → 0 < w →
      (∀ᶠ n in atTop,
        ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure Background.ThreeModel ((H n).stageAt (t n)).Carrier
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
    let X : PointedRiemannianSeq.{u, 0, 0} Background.ThreeModel :=
      { obj := fun n =>
          { M := ((H n).stageAt (t n)).Carrier
            basepoint := y n
            metric := scaleMetric (R n) (hR n)
              ((H n).stageMetric ((H n).activeStage (t n)) (t n)) } }
    (∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} Background.ThreeModel)
        (_ : Convergence.PointedRiemannianConvergenceMaps X P f)
        (G : ℝ → SmoothRiemannianMetric Background.ThreeModel P.M)
        (hG : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := Background.ThreeModel) (M := P.M)) ancientTimeInterval),
        IsAncientKappaSolution (κ / 250 / 30 ^ 3) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric ancientTimeInterval P G hG) ∧
        PointedFlowScalarAtBase (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric ancientTimeInterval P G hG) 1) ∧
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ i in atTop,
      (H (ψ i)).HasSpatialCanonicalTimeControl ηout C C C.toNNReal (t (ψ i)) (y (ψ i)) := by
  obtain ⟨epsW, hepsW, hB13⟩ :=
    exists_bounded_ancient_pointed_flow_limit_of_spatially_canonical_before_local.{u}
  refine ⟨epsW, hepsW, fun ηout hηout hsmall => ?_⟩
  obtain ⟨C, hC, hB8⟩ :=
    eventually_exists_canonicalWitness_survivor_of_normalized_local_flow_limit.{u} hηout hsmall
  refine ⟨C, hC, fun εin hεin hεW => ?_⟩
  intro H t y R hR hscal hRlim htraced r₀ w hr₀ hw hseed κ hκ ρnc hradii hkappa Phi hPhi hpinch
    C1s C2s Cs Cq Ctime qs qcan hqs hqcan hwit hderiv X
  obtain ⟨W, h, hblock, -, -, -, f, hf, P, F, -, hPc, hconn, hballF, V, N, hV, hVF, φ, hφ, hφF, G,
    hG0, hG, ψ, hψ, hconv, hκG, CB, hCB⟩ :=
    hB13 H t y R hR hRlim htraced hr₀ hw hseed hκ ρnc hradii hkappa hPhi hpinch hεin hεW hqs hqcan
      hwit hderiv
  have hθ (k : ℕ) : 0 < 2 * ((k + 2 : ℕ) : ℝ) := by positivity
  have hbaseX : ∀ n, metricScalarAt (X.obj n).metric (X.obj n).basepoint = 1 := by
    intro n
    change metricScalarAt (scaleMetric (R n) (hR n)
      ((H n).stageMetric ((H n).activeStage (t n)) (t n))) (y n) = 1
    rw [metricScalarAt_scaleMetric, hscal n, inv_mul_cancel₀ (hR n).ne']
  have hend : ∀ k : ℕ, ∀ᶠ n in atTop,
      (W k n : Set (X.obj n).M) =
        riemannianBallOf (X.obj n).metric (X.obj n).basepoint ((k + 3 : ℕ) : ℝ) ∧
      h k n 0 = (X.obj n).metric.restrictOpen (W k n) := by
    intro k
    filter_upwards [hblock k] with n hn
    refine ⟨hn.1, ?_⟩
    have hdom0 : (t n : ℝ) + 0 / R n ∈ (H n).stageDomain ((H n).activeStage (t n)) := by
      simpa only [zero_div, add_zero] using (H n).activeStage_mem (t n)
    have hm := hn.2.2.1 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg _), le_rfl⟩ hdom0
    rw [zero_div, add_zero] at hm
    rw [hm]
    apply DifferentialGeometry.SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  obtain ⟨hcone, hcomplete⟩ := ancient_pointed_flow_limit_curvatureOperator_nonnegative_and_complete
    hf hPc hconn hV hG0 hG hψ hconv hRlim hPhi (by
      intro k
      filter_upwards [hblock k, hpinch ((k + 3 : ℕ) : ℝ) (2 * ((k + 2 : ℕ) : ℝ))
        (by positivity) (hθ k)] with n hn hpn q hq x
      obtain ⟨hWset, -, -, ⟨a, hat, ha, fs, hfs, -, hcs, hls, hp⟩, -⟩ := hn
      have hqθ : q ∈ Icc (-(2 * ((k + 2 : ℕ) : ℝ))) 0 :=
        ⟨by have := hq.1; push_cast at this ⊢; linarith only [this], hq.2⟩
      have hv := ObservedHistory.mem_Icc_of_mem_window (hR n) ha hqθ
      let v : Icc (0 : ℝ) (H n).horizon :=
        ⟨(t n : ℝ) + q / R n, a.2.1.trans hv.1, hv.2.trans (t n).2.2⟩
      have hav : a ≤ v := hv.1
      have hvt : v ≤ t n := hv.2
      let j : (H n).StageInterval ((H n).activeStage a) ((H n).activeStage (t n)) :=
        ⟨(H n).activeStage v, (H n).activeStage_mono hav, (H n).activeStage_mono hvt⟩
      have hq' := hp q hqθ j ((H n).activeStage_mem v)
      let tr0 : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage a) ((H n).activeStage (t n))
          ((H n).activeStage_mono hat) x.val :=
        { point := fun i hi hl => fs ⟨i, hi, hl⟩ x
          endpoint_eq := hls x
          crossing := fun i hi hl => hcs i hi hl x }
      let tr := tr0.restrictFirst ((H n).activeStage_mono hav) ((H n).activeStage_mono hvt)
      have hxW : (x : ((H n).stageAt (t n)).Carrier) ∈
          riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n)) := by
        have hx := x.property
        change (x : (X.obj n).M) ∈ (W k n : Set (X.obj n).M) at hx
        rw [hWset] at hx
        change (x : ((H n).stageAt (t n)).Carrier) ∈
          riemannianBallOf (scaleMetric (R n) (hR n)
            ((H n).stageMetric ((H n).activeStage (t n)) (t n))) (y n) ((k + 3 : ℕ) : ℝ) at hx
        rwa [ObservedHistory.riemannianBallOf_scaleMetric_eq] at hx
      have hav' : (t n : ℝ) - 2 * ((k + 2 : ℕ) : ℝ) / R n ≤ v := by rw [← ha]; exact hav
      have hpt := hpn x hxW v hvt hav' tr
      have hpull := (curvatureOperatorLowerBoundAt_localPullMetric_iff _ (fs j) (hfs j) x _).mpr
        hpt
      rw [hq', curvatureOperatorLowerBoundAt_scaleMetric_iff, metricScalarAt_scaleMetric,
        metricScalarAt_localPull]
      unfold DifferentialGeometry.Analysis.rescalePinchingFunction
      simp only [mul_inv_cancel_left₀ (hR n).ne']
      exact hpull)
  have hbaseP := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.metricScalarAt_basepoint_eq_of_local_flow_limit hf F hV hφF hG0 hψ hconv
    (by
      intro k
      filter_upwards [hend k] with n hn z
      rw [hn.2, RicciRestriction.metricScalarAt_restrictOpen]) hbaseX
  obtain ⟨o⟩ := haveI := hconn
    nonempty_tangentOrientationSection_of_pointedConvergence F
      (fun n => ((H n).stageAt (t n)).orientation) hV hVF
  obtain ⟨hanc, hbase⟩ := isAncientKappaSolution_flowOfMetric_of_curvatureOperator_nonnegative
    P hG hG0 hconn hcomplete hcone hCB (div_pos hκ (by norm_num)) hκG hbaseP
  obtain ⟨k, hk, hK⟩ := hB8 X hbaseX W h
    (fun k => (hblock k).mono fun n hn => hn.2.1) hend
    f hf P F hPc hballF V N hV hVF φ hφ hφF G hG hG0 ψ hψ hconv _ hanc hbase o
  refine ⟨⟨f, hf, P, F, G, hG, hanc, hbase⟩, f ∘ ψ, hf.comp hψ, ?_⟩
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  filter_upwards [hK, hfψ.eventually (hblock k)] with i hKi hn
  obtain ⟨hy, K, hKc⟩ := hKi
  have hdom0 : (t (f (ψ i)) : ℝ) + 0 / R (f (ψ i)) ∈
      (H (f (ψ i))).stageDomain ((H (f (ψ i))).activeStage (t (f (ψ i)))) := by
    simpa only [zero_div, add_zero] using (H (f (ψ i))).activeStage_mem (t (f (ψ i)))
  have hh0 := hn.2.2.1 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg _), le_rfl⟩ hdom0
  rw [zero_div, add_zero] at hh0
  have hball : riemannianClosedBallOf
      (scaleMetric (R (f (ψ i))) (hR (f (ψ i)))
        ((H (f (ψ i))).stageMetric ((H (f (ψ i))).activeStage (t (f (ψ i)))) (t (f (ψ i)))))
      (y (f (ψ i))) (2 * C + 1) ⊆
        (W k (f (ψ i)) : Set ((H (f (ψ i))).stageAt (t (f (ψ i)))).Carrier) := by
    rw [hn.1]
    intro z hz
    exact lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hk)
  obtain ⟨Wt, hWt, -⟩ := exists_spatialCanonicalWitness_of_canonicalWitness_restrictOpen
    ((H (f (ψ i))).stageMetric ((H (f (ψ i))).activeStage (t (f (ψ i)))) (t (f (ψ i))))
    (hR (f (ψ i))) (W k (f (ψ i))) ⟨y (f (ψ i)), hy⟩ (hscal (f (ψ i)))
    (neg_nonpos.mpr (Nat.cast_nonneg _)) (h k (f (ψ i))) hh0 K hKc hball
  unfold HasSpatialCanonicalTimeControl
  refine ⟨⟨Wt, hWt⟩, fun hlt _ => ?_⟩
  let m : ℕ := f (ψ i)
  let S := ((H m).closedPrefixAt (t m) hlt).flow
  have hdom : ∀ τ ∈ Icc ((H m).time ((H m).activeStage (t m))) (t m : ℝ),
      τ ∈ (H m).stageDomain ((H m).activeStage (t m)) := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with he | hlo
    · rw [← he]
      exact (H m).time_mem_stageDomain _
    rcases hτ.2.eq_or_lt with he | hhi
    · rw [he]
      exact (H m).activeStage_mem (t m)
    exact (H m).mem_stageDomain_of_mem_Ioo ⟨hlo, hhi.trans_le
      ((H m).le_stageEndTime_of_mem_stageDomain ((H m).activeStage_mem (t m)))⟩
  have hfun : (fun v => S.scalar v (y m)) =
      fun v => metricScalarAt ((H m).stageMetric ((H m).activeStage (t m)) v) (y m) := by
    funext v
    change metricScalarAt (S.metric v) (y m) = _
    rw [(H m).closedPrefixAt_metric]
  have hSR : S.scalar (t m) (y m) = R m := by
    rw [congrFun hfun (t m)]
    exact hscal m
  have hid : ∀ s ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0, (t m : ℝ) + s / R m ∈
      (Analysis.TimeInterval.RealTimeInterval.closed _ _ ((H m).closedPrefixAt (t m) hlt).lt.le).carrier →
      h k m s = scaleMetric (R m) (hR m)
        ((S.metric ((t m : ℝ) + s / R m)).restrictOpen (W k m)) := by
    intro s hs hsD
    rw [(H m).closedPrefixAt_metric]
    exact hn.2.2.1 s hs (hdom _ hsD)
  have hηs : Icc ((t m : ℝ) - ((t m : ℝ) - (H m).time ((H m).activeStage (t m)))) (t m) ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed _ _ ((H m).closedPrefixAt (t m) hlt).lt.le).carrier :=
    fun τ hτ => ⟨by linarith only [hτ.1], hτ.2⟩
  have key :=
    (Surgery.Topology.scalar_derivative_bounds_of_local_canonicalWitness S
    ((H m).closedPrefixAt (t m) hlt).equation (hR m) (sub_pos.mpr hlt)
    (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ)) hSR hηs (W k m) hy (h k m) hid
    (neg_nonpos.mpr (Nat.cast_nonneg _)) K).1
  rw [hfun, hSR] at key
  rw [Real.coe_toNNReal C (zero_le_one.trans hC), hscal]
  exact key



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
