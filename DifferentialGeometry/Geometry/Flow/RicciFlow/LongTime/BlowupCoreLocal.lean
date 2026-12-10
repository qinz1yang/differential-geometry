module

public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
public import DifferentialGeometry.Geometry.Comparison.Volume.BallGrowth
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciUpper
public import DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AdditiveDistance
public import DifferentialGeometry.Geometry.Comparison.Volume.PointedBallVolumeLower
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.ScalarSupConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardWindowShiftConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientAvrZero
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison (SectionalBoundedBelowAt)
open DifferentialGeometry.Geometry.Curvature.DimensionThree
  (sectionalBoundedBelowAt_iff_curvatureOperatorLowerBoundAt)
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Neck (ancientTimeInterval)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (IsAncientKappaSolution PointedFlowScalarAtBase)
open DifferentialGeometry.RicciFlow.Surgery.Topology
  (isAncientKappaSolution_flowOfMetric_of_curvatureOperator_nonnegative)
open scoped Manifold ContDiff Topology NNReal ENNReal

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (isScaledSurvivor riemannianBallOf_scaleMetric_eq mem_Icc_of_mem_window exists_isScaledSurvivor_of_isTracedRegion exists_curvDerivNorm_bound_of_window comp_inclusion_eq_of_backward_maps scaleMetric_restrictOpenOfSubset)

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

section AncientVolumeNoncollapse

open Set Filter _root_.MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Comparison.BonnetMyers
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

private local instance avrO9Measurable : MeasurableSpace M := borel M
private local instance avrO9Borel : BorelSpace M := ⟨rfl⟩

theorem ballVolume_lower_all_times_of_ancient (hdim : 2 ≤ Module.finrank ℝ E)
    [ConnectedSpace M] (G : ℝ → SmoothRiemannianMetric I M)
    (hsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl))
    (hcomplete : ∀ t ≤ (0 : ℝ), RiemannianMetricComplete (G t))
    (hcone : ∀ t ≤ (0 : ℝ), ∀ x : M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    {C : ℝ} (hC : 0 ≤ C) (hscal : ∀ t ≤ (0 : ℝ), ∀ x : M, metricScalarAt (G t) x ≤ C)
    (p : M) (v : ℝ≥0∞)
    (hv : ∀ r : ℝ, 0 < r →
      v * ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure (I := I) (M := M) (G 0) (riemannianBallOf (G 0) p r)) :
    ∀ t ≤ (0 : ℝ), ∀ (x : M) (r : ℝ), 0 < r →
      v * ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure (I := I) (M := M) (G t) (riemannianBallOf (G t) x r) := by
  intro t ht x r hr
  set S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) :=
    { metric := G } with hSdef
  have hRicNonneg : ∀ s ≤ (0 : ℝ), RicciBoundedBelow (I := I) (G s) 0 := by
    intro s hs y w
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    exact metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (G s) y (hcone s hs y) w
  set n := Module.finrank ℝ E
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdim
    linarith
  set K : ℝ := C / ((n : ℝ) - 1) with hKdef
  have hK : 0 ≤ K := div_nonneg hC hn1.le
  have hslab : Icc t 0 ⊆ (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl).carrier :=
    fun s hs => hs.2
  have hreg : Ioo t 0 ⊆ (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl).regular :=
    fun s hs => hs.2
  have hRic2 : ∀ s ∈ Icc t 0, ∀ y : M, ∀ w : TangentSpace I y,
      0 ≤ S.ricciAt s y (vec2 w w) ∧
        S.ricciAt s y (vec2 w w) ≤ ((n : ℝ) - 1) * K * (S.metric s).inner y w w := by
    intro s hs y w
    have hcs := hcone s hs.2 y
    refine ⟨metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (G s) y hcs w, ?_⟩
    have h1 := metricRicciAt_le_half_scalar_mul_inner_of_curvatureOperator_nonnegative
      (G s) y hcs w
    have hR0 := metricScalarAt_nonnegative_of_curvatureOperator_nonnegative (G s) y hcs
    have hin : 0 ≤ (G s).inner y w w := metric_inner_self_nonneg (G s) y w
    have hRC : metricScalarAt (G s) y / 2 ≤ C := by
      have := hscal s hs.2 y
      linarith
    have hnK : ((n : ℝ) - 1) * K = C := by rw [hKdef]; field_simp
    change metricRicciAt (G s) y (vec2 w w) ≤ ((n : ℝ) - 1) * K * (G s).inner y w w
    rw [hnK]
    exact h1.trans (mul_le_mul_of_nonneg_right hRC hin)
  have hdistAll : ∀ y : M,
      (riemannianEDistOf (I := I) (G t) p y).toReal -
          (10 / 3 : ℝ) * ((n : ℝ) - 1) * Real.sqrt K * (0 - t) ≤
        (riemannianEDistOf (I := I) (G 0) p y).toReal := by
    intro y
    have h := (ricciFlow_additive_distance_bound_of_ricci_upper S hsol hdim
      inferInstance ht hK hslab hreg (fun s hs => hcomplete s hs.2) hRic2 p y).2
    change (riemannianEDistOf (I := I) (G t) p y).toReal -
        (riemannianEDistOf (I := I) (G 0) p y).toReal ≤ _ at h
    linarith
  have hCdist : 0 ≤ (10 / 3 : ℝ) * ((n : ℝ) - 1) * Real.sqrt K * (0 - t) := by
    have : 0 ≤ 0 - t := by linarith
    positivity
  have hmetric : ∀ y : M, ∀ w : TangentSpace I y, (G 0).inner y w w ≤ (G t).inner y w w := by
    intro y w
    have hanti := RicciFlow.Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior S hsol
      (a := t) (b := 0) hslab hreg
      (fun s hs z u => metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (G s) z
        (hcone s hs.2.le z) u) y w
    exact hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hcomp : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (G 0) p ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (G t) p :=
    DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio.asymptoticVolumeRatio_le_of_additive_distance_and_metric_le (G t) (G 0)
      (hcomplete t ht) (hcomplete 0 le_rfl) (hRicNonneg t ht) (hRicNonneg 0 le_rfl) p hCdist
      hdistAll hmetric
  have hbase : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (G t) p = DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (G t) x := by
    exact
      DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio.asymptoticVolumeRatio_basepoint_eq
        (G t) (hcomplete t ht) (hRicNonneg t ht) p x
  have hlow : v / DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (G 0) p :=
    Geometry.Comparison.Volume.asymptoticVolumeRatio_lower_of_ball_volume_lower (G 0) p v hv
  have hchain : v / DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n ≤ DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio (G t) x r :=
    hlow.trans (hcomp.trans (hbase.le.trans (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_le_ratio (G t) x hr)))
  exact DifferentialGeometry.Geometry.Comparison.Volume.le_ballVolume_of_div_le_ratio (G t) x hr hchain

end AncientVolumeNoncollapse

section BlowupCore

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Neck (ancientTimeInterval)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (IsAncientKappaSolution PointedFlowScalarAtBase)
open DifferentialGeometry.RicciFlow.Surgery.Topology
  (isAncientKappaSolution_flowOfMetric_of_curvatureOperator_nonnegative)
open scoped _root_.Manifold ContDiff _root_.Topology NNReal ENNReal

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (isScaledSurvivor riemannianBallOf_scaleMetric_eq mem_Icc_of_mem_window exists_isScaledSurvivor_of_isTracedRegion exists_curvDerivNorm_bound_of_window comp_inclusion_eq_of_backward_maps scaleMetric_restrictOpenOfSubset)

theorem metricScalarAt_le_of_local_flow_limit
    {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
    {f : ℕ → ℕ} (hf : StrictMono f)
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W k n)}
    {V : ℕ → Opens P.M} {N : ℕ → ℕ}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (φ k j hj)}
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.M}
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i,
        ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
            (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
            ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {B : ℝ} (hB : ∀ k, ∀ᶠ n in atTop, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ z : W k n,
      metricScalarAt (h k n s) z ≤ B) (hconn : ConnectedSpace P.M) :
    ∀ t ≤ (0 : ℝ), ∀ x : P.M, metricScalarAt (G t) x ≤ B := by
  intro t ht x
  have := hconn
  have hne := riemannianEDistOf_ne_top P.metric P.basepoint x
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (riemannianEDistOf P.metric P.basepoint x).toReal - t)
  have hd0 : 0 ≤ (riemannianEDistOf P.metric P.basepoint x).toReal := ENNReal.toReal_nonneg
  have hxk : x ∈ (V k : Set P.M) := by
    rw [hV]
    refine (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr ?_
    have : 0 ≤ -t := by linarith
    push_cast
    linarith
  have htk : t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 := ⟨by push_cast; linarith, ht⟩
  let x₀ : V k := ⟨x, hxk⟩
  let _ : SigmaCompactSpace (V k) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel (V k).isOpen)
  let g : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (V k) := fun i =>
    if hi : N k ≤ ψ i then localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi)
    else (G t).restrictOpen (V k)
  have hconv' : ∀ K : Set (V k), IsCompact K → ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K 2 (g i) ((G t).restrictOpen (V k))
        (P.metric.restrictOpen (V k)) < e := by
    intro K hK e he
    obtain ⟨j₀, hj₀⟩ := hconv k K hK 2 e he
    filter_upwards [eventually_ge_atTop j₀] with i hi
    obtain ⟨hNi, hbound⟩ := hj₀ i hi
    have hg : g i = localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hNi) (hφ k (ψ i) hNi) :=
      dite_eq_left hNi
    rw [hg]
    exact hbound t htk
  have hlim := DifferentialGeometry.Geometry.Metric.Convergence.Curvature.tendsto_metricScalarAt_of_metricDerivNormSupOn hconv'
    (tendsto_const_nhds (x := x₀))
  have hG' : metricScalarAt ((G t).restrictOpen (V k)) x₀ = metricScalarAt (G t) x := by
    rw [RicciRestriction.metricScalarAt_restrictOpen]
  rw [hG'] at hlim
  have hev : ∀ᶠ i in atTop, metricScalarAt (g i) x₀ ≤ B := by
    filter_upwards [(hf.comp hψ).tendsto_atTop.eventually (hB k),
      hψ.tendsto_atTop.eventually_ge_atTop (N k)] with i hBi hNi
    have hg : g i = localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hNi) (hφ k (ψ i) hNi) :=
      dite_eq_left hNi
    rw [hg, metricScalarAt_localPull]
    exact hBi t htk _
  exact le_of_tendsto hlim hev

theorem blowup_core
    (H : ℕ → EventData.ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop)
    (hscal : ∀ n, metricScalarAt ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) = R n)
    {K : ℝ}
    (htraced : ∀ A T : ℝ, 0 < A → 0 < T → ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (A / Real.sqrt (R n)) (T / R n) (K * R n))
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n (v : Icc (0 : ℝ) (H n).horizon), (v : ℝ) ≤ t n →
      ∀ x : ((H n).stageAt v).Carrier,
        curvatureOperatorLowerBoundAt ((H n).stageMetric ((H n).activeStage v) v) x
          (metricAlgebraicCurvatureTensorAt ((H n).stageMetric ((H n).activeStage v) v) x)
          (Phi (metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) x)))
    {v : ℝ} (hv : 0 < v)
    (hvol : ∀ D : ℝ, 0 < D → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianClosedBallOf
          (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage (t n)) (t n))) (y n) D,
      ∀ s : ℝ, 0 < s → s ≤ D →
        ENNReal.ofReal (v * s ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stageAt (t n)).Carrier
            (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage (t n)) (t n)))
            (riemannianBallOf
              (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage (t n)) (t n)))
              x s)) :
    False := by
  classical
  let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
    { obj := fun n =>
        { M := ((H n).stageAt (t n)).Carrier
          basepoint := y n
          metric := scaleMetric (R n) (hR n)
            ((H n).stageMetric ((H n).activeStage (t n)) (t n)) } }
  have hθ (k : ℕ) : 0 < 2 * ((k + 2 : ℕ) : ℝ) := by positivity
  have hKev : ∀ k : ℕ, ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n))
        (2 * ((k + 2 : ℕ) : ℝ) / R n) (K * R n) :=
    fun k => htraced ((k + 3 : ℕ) : ℝ) (2 * ((k + 2 : ℕ) : ℝ)) (by positivity) (hθ k)
  have hex : ∀ k n, ∃ (Wk : Opens (X.obj n).M) (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel Wk),
      (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n))
          (2 * ((k + 2 : ℕ) : ℝ) / R n) (K * R n) →
        EventData.ObservedHistory.isScaledSurvivor (H n) (t n) (y n) (R n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n))
          (2 * ((k + 2 : ℕ) : ℝ)) K (hR n) Wk g := by
    intro k n
    by_cases htr : (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n))
        (2 * ((k + 2 : ℕ) : ℝ) / R n) (K * R n)
    · obtain ⟨Wk, g, hg⟩ :=
        EventData.ObservedHistory.exists_isScaledSurvivor_of_isTracedRegion (H n) (t n) (y n) (hR n) htr
      exact ⟨Wk, g, fun _ => hg⟩
    · exact ⟨⊤, fun _ => (X.obj n).metric.restrictOpen ⊤, fun hh => absurd hh htr⟩
  choose W h hWh using hex
  have hsurv (k : ℕ) : ∀ᶠ n in atTop,
      EventData.ObservedHistory.isScaledSurvivor (H n) (t n) (y n) (R n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n))
        (2 * ((k + 2 : ℕ) : ℝ)) K (hR n) (W k n) (h k n) :=
    (hKev k).mono fun n hn => hWh k n hn
  have hWset (k n : ℕ) (hn : EventData.ObservedHistory.isScaledSurvivor (H n) (t n) (y n) (R n)
      (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n)) (2 * ((k + 2 : ℕ) : ℝ)) K (hR n) (W k n)
      (h k n)) :
      (W k n : Set (X.obj n).M) =
        riemannianBallOf (X.obj n).metric (X.obj n).basepoint ((k + 3 : ℕ) : ℝ) := by
    rw [hn.1]
    exact (EventData.ObservedHistory.riemannianBallOf_scaleMetric_eq _ (hR n) _ _).symm
  have hcompact : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r) :=
    fun r _ => Eventually.of_forall fun n =>
      (Geometry.Metric.isClosed_riemannianClosedBallOf (X.obj n).metric _ r).isCompact
  have hsubW (k n : ℕ) (hn : EventData.ObservedHistory.isScaledSurvivor (H n) (t n) (y n) (R n)
      (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n)) (2 * ((k + 2 : ℕ) : ℝ)) K (hR n) (W k n)
      (h k n)) :
      riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 2 : ℕ) : ℝ) ⊆
        W k n := by
    intro z hz
    rw [hWset k n hn]
    exact lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by push_cast; linarith only))
  have hball : ∀ k : ℕ, ∀ᶠ n in atTop,
      riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) ⊆
        W k n := by
    intro k
    filter_upwards [hsurv k] with n hn
    exact (riemannianClosedBallOf_mono _ _ (by push_cast; linarith only)).trans (hsubW k n hn)
  have hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ metric := h k n } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W k n)) (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
          (neg_nonpos.mpr (Nat.cast_nonneg _))) := by
    intro k
    filter_upwards [hsurv k] with n hn
    exact hn.2.1 ((k + 2 : ℕ) : ℝ) (Nat.cast_nonneg _)
      (by have := (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ _); linarith only [this])
  have hzero : ∀ k : ℕ, ∀ᶠ n in atTop, h k n 0 = (X.obj n).metric.restrictOpen (W k n) := by
    intro k
    filter_upwards [hsurv k] with n hn
    exact hn.2.2.1
  have hjets : ∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
        (x : (X.obj n).M) ∈
          riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
        CurvatureOperator.Derivatives.curvDerivNorm m (h k n s) x ≤ B := by
    intro k m
    obtain ⟨B, hB0, hB⟩ := EventData.ObservedHistory.exists_curvDerivNorm_bound_of_window (hθ k) (K := K)
    refine ⟨B m, hB0 m, ?_⟩
    filter_upwards [hsurv k] with n hn s hs x hx
    let _ : SigmaCompactSpace (W k n) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W k n).isOpen)
    have hcpt : IsCompact (riemannianClosedBallOf (h k n 0) x 1) := by
      rw [hn.2.2.1]
      apply FILL910.isCompact_riemannianClosedBallOf_restrictOpen_of_subset
      refine (riemannianClosedBallOf_subset_of_add_radius_le _ (Nat.cast_nonneg _) zero_le_one
        ?_ hx).trans (hsubW k n hn)
      push_cast
      linarith only
    refine hB (h k n) (hn.2.1 _ (hθ k).le le_rfl) hn.2.2.2.1 x hcpt m s ⟨?_, hs.2⟩
    have := hs.1
    push_cast at this ⊢
    linarith only [this]
  have hcompat : ∀ k l : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-((min k l + 1 : ℕ) : ℝ)) 0,
      (h k n s).restrictOpenOfSubset (inf_le_left : W k n ⊓ W l n ≤ W k n) =
        (h l n s).restrictOpenOfSubset (inf_le_right : W k n ⊓ W l n ≤ W l n) := by
    intro k l
    filter_upwards [hsurv k, hsurv l] with n hk hl s hs
    obtain ⟨a₁, hat₁, ha₁, f₁, hf₁, hc₁, hl₁, hp₁⟩ := hk.2.2.2.2.2
    obtain ⟨a₂, hat₂, ha₂, f₂, hf₂, hc₂, hl₂, hp₂⟩ := hl.2.2.2.2.2
    have hkl := min_le_left (k : ℝ) (l : ℝ)
    have hlk := min_le_right (k : ℝ) (l : ℝ)
    have hs1 := hs.1
    push_cast at hs1
    have hsk : s ∈ Icc (-(2 * ((k + 2 : ℕ) : ℝ))) 0 :=
      ⟨by push_cast; linarith only [hs1, hkl, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], hs.2⟩
    have hsl : s ∈ Icc (-(2 * ((l + 2 : ℕ) : ℝ))) 0 :=
      ⟨by push_cast; linarith only [hs1, hlk, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)], hs.2⟩
    have hv₁ := EventData.ObservedHistory.mem_Icc_of_mem_window (hR n) ha₁ hsk
    have hv₂ := EventData.ObservedHistory.mem_Icc_of_mem_window (hR n) ha₂ hsl
    let w : Icc (0 : ℝ) (H n).horizon :=
      ⟨(t n : ℝ) + s / R n, a₁.2.1.trans hv₁.1, hv₁.2.trans (t n).2.2⟩
    have hja₁ : (H n).activeStage a₁ ≤ (H n).activeStage w :=
      (H n).activeStage_mono (show a₁ ≤ w from hv₁.1)
    have hja₂ : (H n).activeStage a₂ ≤ (H n).activeStage w :=
      (H n).activeStage_mono (show a₂ ≤ w from hv₂.1)
    have hjt : (H n).activeStage w ≤ (H n).activeStage (t n) :=
      (H n).activeStage_mono (show w ≤ t n from hv₁.2)
    have hdom := (H n).activeStage_mem w
    rw [hp₁ s hsk ⟨_, hja₁, hjt⟩ hdom, hp₂ s hsl ⟨_, hja₂, hjt⟩ hdom,
      EventData.ObservedHistory.scaleMetric_restrictOpenOfSubset,
      EventData.ObservedHistory.scaleMetric_restrictOpenOfSubset]
    congr 1
    exact localPullMetric_restrictOpenOfSubset_eq_of_comp_eq _ _ _ _ _ _ _
      (EventData.ObservedHistory.comp_inclusion_eq_of_backward_maps (H n) hat₁ hat₂ f₁ hc₁ hl₁ f₂ hc₂
        hl₂ _ hja₁ hja₂ hjt)
  have hvolX : ∀ r R' : ℝ, 0 < r → r < R' → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R' ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ' * a ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a) := by
    intro r R' hr hrR' C hC
    set a := min (min (R' - r) 1) (1 / (C + 1)) with ha
    have ha0 : 0 < a := lt_min (lt_min (by linarith only [hrR']) one_pos) (by positivity)
    have ha1 : a ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have har : a ≤ R' - r := (min_le_left _ _).trans (min_le_left _ _)
    have haC : a * (C + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hac : a * C ≤ 1 := by nlinarith only [haC, ha0]
    have hac0 : 0 ≤ a * C := by positivity
    have h1 : (a * C) ^ 2 ≤ 1 := by nlinarith only [hac0, hac]
    have h2 : a ^ 2 ≤ 1 := by nlinarith only [ha0, ha1]
    refine ⟨a, v, ha0, hv, by linarith only [har], ?_, ?_⟩
    · calc a ^ 4 * C ^ 2 = a ^ 2 * (a * C) ^ 2 := by ring
        _ ≤ 1 * 1 := mul_le_mul h2 h1 (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · have hD : 0 < r + 1 := by linarith only [hr]
      filter_upwards [hvol (r + 1) hD] with n hn x hx
      have hx' := riemannianClosedBallOf_mono _ _ (show r ≤ r + 1 by linarith only) hx
      have := hn x hx' a ha0 (by linarith only [ha1, hr])
      simpa [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace] using this
  obtain ⟨f, hf, P, F, ⟨C0, hC0⟩, hPc, hconn, -, V, N, hV, hVF, φ, hφ, hφF, G, hG0, hG, ψ, hψ,
      hconv⟩ :=
    exists_ancient_pointed_flow_limit_of_local_solutions X hcompact hvolX W h hball hsol hzero
      hjets hcompat
  have hpinchW : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ q ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
      ∀ x : W k n, curvatureOperatorLowerBoundAt (h k n q) x
        (metricAlgebraicCurvatureTensorAt (h k n q) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (R n) Phi (metricScalarAt (h k n q) x)) := by
    intro k
    filter_upwards [hsurv k] with n hn q hq x
    obtain ⟨a, -, ha, fs, hfs, -, -, hp⟩ := hn.2.2.2.2.2
    have hqθ : q ∈ Icc (-(2 * ((k + 2 : ℕ) : ℝ))) 0 :=
      ⟨by have := hq.1; push_cast at this ⊢
          linarith only [this, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], hq.2⟩
    have hv := EventData.ObservedHistory.mem_Icc_of_mem_window (hR n) ha hqθ
    let w : Icc (0 : ℝ) (H n).horizon :=
      ⟨(t n : ℝ) + q / R n, a.2.1.trans hv.1, hv.2.trans (t n).2.2⟩
    let j : (H n).StageInterval ((H n).activeStage a) ((H n).activeStage (t n)) :=
      ⟨(H n).activeStage w, (H n).activeStage_mono (show a ≤ w from hv.1),
        (H n).activeStage_mono (show w ≤ t n from hv.2)⟩
    have hq' := hp q hqθ j ((H n).activeStage_mem w)
    have hpull := (curvatureOperatorLowerBoundAt_localPullMetric_iff _ (fs j) (hfs j) x _).mpr
      (hpinch n w hv.2 (fs j x))
    rw [hq', curvatureOperatorLowerBoundAt_scaleMetric_iff, Geometry.Curvature.metricScalarAt_scaleMetric,
      metricScalarAt_localPull]
    unfold DifferentialGeometry.Analysis.rescalePinchingFunction
    simp only [mul_inv_cancel_left₀ (hR n).ne']
    exact hpull
  obtain ⟨hcone, hcomplete⟩ := ancient_pointed_flow_limit_curvatureOperator_nonnegative_and_complete
    hf hPc hconn hV hG0 hG hψ hconv hRlim hPhi hpinchW
  have hbaseP : metricScalarAt P.metric P.basepoint = 1 := by
    refine DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.metricScalarAt_basepoint_eq_of_local_flow_limit hf F hV hφF hG0 hψ hconv ?_ ?_
    · intro k
      filter_upwards [hsurv k] with n hn z
      rw [hn.2.2.1, RicciRestriction.metricScalarAt_restrictOpen]
    · intro n
      change metricScalarAt (scaleMetric (R n) (hR n)
        ((H n).stageMetric ((H n).activeStage (t n)) (t n))) (y n) = 1
      rw [Geometry.Curvature.metricScalarAt_scaleMetric, hscal n, inv_mul_cancel₀ (hR n).ne']
  set Bs : ℝ := (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * |K| with hBs
  have hscalW : ∀ k, ∀ᶠ n in atTop, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ z : W k n,
      metricScalarAt (h k n s) z ≤ Bs := by
    intro k
    filter_upwards [hsurv k] with n hn s hs z
    have hs' : s ∈ Icc (-(2 * ((k + 2 : ℕ) : ℝ))) 0 :=
      ⟨by have := hs.1; push_cast at this ⊢
          linarith only [this, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], hs.2⟩
    have hc := hn.2.2.2.1 s hs' z
    have hsq : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (h k n s) z 4 (metricRm04At (h k n s) z)) ≤
        |K| := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hc
    exact (le_abs_self _).trans ((scalar_abs_le_rm (h k n s) z).trans
      (mul_le_mul_of_nonneg_left hsq (by positivity)))
  have hbound := metricScalarAt_le_of_local_flow_limit hf hV hψ hconv hscalW hconn
  have hsource : ∀ s : ℝ, 0 < s → ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal v * ENNReal.ofReal (s ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj (f k)).M
          (X.obj (f k)).metric
          (riemannianBallOf (X.obj (f k)).metric (X.obj (f k)).basepoint s) := by
    intro s hs
    filter_upwards [hf.tendsto_atTop.eventually (hvol s hs)] with k hk
    have hbase : (X.obj (f k)).basepoint ∈
        riemannianClosedBallOf (X.obj (f k)).metric (X.obj (f k)).basepoint s := by
      rw [riemannianClosedBallOf, mem_ofPred_eq, riemannianEDistOf_self]
      exact bot_le
    have := hk _ hbase s hs le_rfl
    rw [← ENNReal.ofReal_mul hv.le]
    simpa [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace] using this
  have hlimvol := Geometry.Comparison.Volume.pointed_ball_volume_lower_of_eventually C0 hC0 hPc (ENNReal.ofReal v) hsource
  have hv0 : ENNReal.ofReal v ≠ 0 := (ENNReal.ofReal_pos.mpr hv).ne'
  have hG0vol : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal v * ENNReal.ofReal (r ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.M (G 0)
          (riemannianBallOf (G 0) P.basepoint r) := by
    rw [hG0]
    exact hlimvol
  have hBs0 : 0 ≤ Bs := by positivity
  have hall := ballVolume_lower_all_times_of_ancient (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) G hG hcomplete
    hcone hBs0 hbound P.basepoint (ENNReal.ofReal v) hG0vol
  have hkappa : ∀ ρ : ℝ, 0 < ρ → Perelman.ParabolicallyKappaNoncollapsedBelowScale
      ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.M)) ancientTimeInterval
        v ρ := by
    intro ρ hρ
    refine ⟨hρ, fun time B _ _ => ⟨hv, ?_⟩⟩
    have h := hall (time : ℝ) time.2 B.center B.radius B.radius_pos
    have hpow : ENNReal.ofReal (B.radius ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
        ENNReal.ofReal B.radius ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
      ENNReal.ofReal_pow B.radius_pos.le _
    rw [hpow] at h
    exact h
  obtain ⟨hanc, -⟩ := isAncientKappaSolution_flowOfMetric_of_curvatureOperator_nonnegative
    P hG hG0 hconn hcomplete hcone hbound hv hkappa hbaseP
  have hnoncompact : NoncompactSpace P.M :=
    DifferentialGeometry.Geometry.Comparison.Volume.noncompact_of_positive_ball_volume_lower P.metric P.basepoint (ENNReal.ofReal v) hv0
      hlimvol
  have havr := Geometry.Comparison.Volume.asymptoticVolumeRatio_lower_of_ball_volume_lower P.metric P.basepoint
    (ENNReal.ofReal v) hlimvol
  have hzero := ancientKappaThree_avr_eq_zero
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric ancientTimeInterval P G hG) hanc (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) hnoncompact 0
    (by simp) P.basepoint
  change DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (G 0) P.basepoint = 0 at hzero
  rw [hG0] at hzero
  rw [hzero] at havr
  have hpos : 0 < ENNReal.ofReal v / DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
    ENNReal.div_pos hv0 (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top _)
  exact (not_le.mpr hpos) havr

end BlowupCore

theorem blowup_core_local
    (H : ℕ → EventData.ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hscal : ∀ n, metricScalarAt ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) = R n)
    {K : ℝ}
    (htraced : ∀ A T : ℝ, 0 < A → 0 < T → ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (A / Real.sqrt (R n)) (T / R n) (K * R n))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (hsec : ∀ A T : ℝ, 0 < A → 0 < T → ∀ᶠ n in atTop,
      ∀ (a : Icc (0 : ℝ) (H n).horizon) (hat : a ≤ t n), (a : ℝ) = t n - T / R n →
      ∀ q ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
          (A / Real.sqrt (R n)),
      ∀ X : BackwardPointTrace (H n) ((H n).activeStage a) ((H n).activeStage (t n))
          ((H n).activeStage_mono hat) q,
      ∀ (v : Icc (0 : ℝ) (H n).horizon) (hav : a ≤ v) (hvt : v ≤ t n),
        SectionalBoundedBelowAt ((H n).stageMetric ((H n).activeStage v) v)
          (X.point ((H n).activeStage v) ((H n).activeStage_mono hav)
            ((H n).activeStage_mono hvt)) (-(ε n * R n)))
    {v : ℝ} (hv : 0 < v)
    (hvol : ∀ D : ℝ, 0 < D → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianClosedBallOf
          (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage (t n)) (t n))) (y n) D,
      ∀ s : ℝ, 0 < s → s ≤ D →
        ENNReal.ofReal (v * s ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stageAt (t n)).Carrier
            (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage (t n)) (t n)))
            (riemannianBallOf
              (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage (t n)) (t n)))
              x s)) :
    False := by
  classical
  let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
    { obj := fun n =>
        { M := ((H n).stageAt (t n)).Carrier
          topology := (H n).stageAt (t n) |>.topology
          charted := (H n).stageAt (t n) |>.charts
          smooth := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.smooth ((H n).stageAt (t n))
          sigmaCompact := inferInstance
          t2 := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.hausdorff ((H n).stageAt (t n))
          t2TangentBundle := inferInstance
          basepoint := y n
          metric := scaleMetric (R n) (hR n)
            ((H n).stageMetric ((H n).activeStage (t n)) (t n)) } }
  have hθ (k : ℕ) : 0 < 2 * ((k + 2 : ℕ) : ℝ) := by positivity
  have hKev : ∀ k : ℕ, ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n))
        (2 * ((k + 2 : ℕ) : ℝ) / R n) (K * R n) :=
    fun k => htraced ((k + 3 : ℕ) : ℝ) (2 * ((k + 2 : ℕ) : ℝ)) (by positivity) (hθ k)
  have hex : ∀ k n, ∃ (Wk : Opens (X.obj n).M) (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel Wk),
      (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n))
          (2 * ((k + 2 : ℕ) : ℝ) / R n) (K * R n) →
        EventData.ObservedHistory.isScaledSurvivor (H n) (t n) (y n) (R n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n))
          (2 * ((k + 2 : ℕ) : ℝ)) K (hR n) Wk g := by
    intro k n
    by_cases htr : (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n))
        (2 * ((k + 2 : ℕ) : ℝ) / R n) (K * R n)
    · obtain ⟨Wk, g, hg⟩ :=
        EventData.ObservedHistory.exists_isScaledSurvivor_of_isTracedRegion (H n) (t n) (y n) (hR n) htr
      exact ⟨Wk, g, fun _ => hg⟩
    · exact ⟨⊤, fun _ => (X.obj n).metric.restrictOpen ⊤, fun hh => absurd hh htr⟩
  choose W h hWh using hex
  have hinstW : ∀ (k n : ℕ), IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (W k n) := fun k n => inferInstance
  have hinstX : ∀ n : ℕ, IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (X.obj n).M := fun n => inferInstance
  have hinstStage : ∀ n : ℕ, IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 ((H n).stageAt (t n)).Carrier :=
    fun n => inferInstance
  have hsurv (k : ℕ) : ∀ᶠ n in atTop,
      EventData.ObservedHistory.isScaledSurvivor (H n) (t n) (y n) (R n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n))
        (2 * ((k + 2 : ℕ) : ℝ)) K (hR n) (W k n) (h k n) :=
    (hKev k).mono fun n hn => hWh k n hn
  have hWset (k n : ℕ) (hn : EventData.ObservedHistory.isScaledSurvivor (H n) (t n) (y n) (R n)
      (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n)) (2 * ((k + 2 : ℕ) : ℝ)) K (hR n) (W k n)
      (h k n)) :
      (W k n : Set (X.obj n).M) =
        riemannianBallOf (X.obj n).metric (X.obj n).basepoint ((k + 3 : ℕ) : ℝ) := by
    rw [hn.1]
    exact (EventData.ObservedHistory.riemannianBallOf_scaleMetric_eq _ (hR n) _ _).symm
  have hcompact : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r) :=
    fun r _ => Eventually.of_forall fun n =>
      (Geometry.Metric.isClosed_riemannianClosedBallOf (X.obj n).metric _ r).isCompact
  have hsubW (k n : ℕ) (hn : EventData.ObservedHistory.isScaledSurvivor (H n) (t n) (y n) (R n)
      (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n)) (2 * ((k + 2 : ℕ) : ℝ)) K (hR n) (W k n)
      (h k n)) :
      riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 2 : ℕ) : ℝ) ⊆
        W k n := by
    intro z hz
    rw [hWset k n hn]
    exact lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by push_cast; linarith only))
  have hball : ∀ k : ℕ, ∀ᶠ n in atTop,
      riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) ⊆
        W k n := by
    intro k
    filter_upwards [hsurv k] with n hn
    exact (riemannianClosedBallOf_mono _ _ (by push_cast; linarith only)).trans (hsubW k n hn)
  have hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ metric := h k n } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W k n)) (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
          (neg_nonpos.mpr (Nat.cast_nonneg _))) := by
    intro k
    filter_upwards [hsurv k] with n hn
    exact hn.2.1 ((k + 2 : ℕ) : ℝ) (Nat.cast_nonneg _)
      (by have := (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ _); linarith only [this])
  have hzero : ∀ k : ℕ, ∀ᶠ n in atTop, h k n 0 = (X.obj n).metric.restrictOpen (W k n) := by
    intro k
    filter_upwards [hsurv k] with n hn
    exact hn.2.2.1
  have hjets : ∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
        (x : (X.obj n).M) ∈
          riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
        CurvatureOperator.Derivatives.curvDerivNorm m (h k n s) x ≤ B := by
      intro k m
      obtain ⟨B, hB0, hB⟩ := EventData.ObservedHistory.exists_curvDerivNorm_bound_of_window (hθ k) (K := K)
      refine ⟨B m, hB0 m, ?_⟩
      filter_upwards [hsurv k] with n hn s hs x hx
      let _ : SigmaCompactSpace (W k n) := isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W k n).isOpen)
      have hcpt : IsCompact (riemannianClosedBallOf (h k n 0) x 1) := by
        rw [hn.2.2.1]
        apply FILL910.isCompact_riemannianClosedBallOf_restrictOpen_of_subset
        refine (riemannianClosedBallOf_subset_of_add_radius_le _ (Nat.cast_nonneg _) zero_le_one
          ?_ hx).trans (hsubW k n hn)
        push_cast
        linarith only
      refine hB (h k n) (hn.2.1 _ (hθ k).le le_rfl) hn.2.2.2.1 x hcpt m s ⟨?_, hs.2⟩
      have := hs.1
      push_cast at this ⊢
      linarith only [this, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
  have hcompat : ∀ k l : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-((min k l + 1 : ℕ) : ℝ)) 0,
      (h k n s).restrictOpenOfSubset (inf_le_left : W k n ⊓ W l n ≤ W k n) =
        (h l n s).restrictOpenOfSubset (inf_le_right : W k n ⊓ W l n ≤ W l n) := by
      intro k l
      filter_upwards [hsurv k, hsurv l] with n hk hl s hs
      obtain ⟨a₁, hat₁, ha₁, f₁, hf₁, hc₁, hl₁, hp₁⟩ := hk.2.2.2.2.2
      obtain ⟨a₂, hat₂, ha₂, f₂, hf₂, hc₂, hl₂, hp₂⟩ := hl.2.2.2.2.2
      have hkl := min_le_left (k : ℝ) (l : ℝ)
      have hlk := min_le_right (k : ℝ) (l : ℝ)
      have hs1 := hs.1
      push_cast at hs1
      have hsk : s ∈ Icc (-(2 * ((k + 2 : ℕ) : ℝ))) 0 :=
        ⟨by push_cast; linarith only [hs1, hkl, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))], hs.2⟩
      have hsl : s ∈ Icc (-(2 * ((l + 2 : ℕ) : ℝ))) 0 :=
        ⟨by push_cast; linarith only [hs1, hlk, (Nat.cast_nonneg l : (0 : ℝ) ≤ (l : ℝ))], hs.2⟩
      have hv₁ := EventData.ObservedHistory.mem_Icc_of_mem_window (hR n) ha₁ hsk
      have hv₂ := EventData.ObservedHistory.mem_Icc_of_mem_window (hR n) ha₂ hsl
      let w : Icc (0 : ℝ) (H n).horizon :=
        ⟨(t n : ℝ) + s / R n, a₁.2.1.trans hv₁.1, hv₁.2.trans (t n).2.2⟩
      have hja₁ : (H n).activeStage a₁ ≤ (H n).activeStage w :=
        (H n).activeStage_mono (show a₁ ≤ w from hv₁.1)
      have hja₂ : (H n).activeStage a₂ ≤ (H n).activeStage w :=
        (H n).activeStage_mono (show a₂ ≤ w from hv₂.1)
      have hjt : (H n).activeStage w ≤ (H n).activeStage (t n) :=
        (H n).activeStage_mono (show w ≤ t n from hv₁.2)
      have hdom := (H n).activeStage_mem w
      rw [hp₁ s hsk ⟨_, hja₁, hjt⟩ hdom, hp₂ s hsl ⟨_, hja₂, hjt⟩ hdom,
        EventData.ObservedHistory.scaleMetric_restrictOpenOfSubset,
        EventData.ObservedHistory.scaleMetric_restrictOpenOfSubset]
      congr 1
      exact localPullMetric_restrictOpenOfSubset_eq_of_comp_eq _ _ _ _ _ _ _
        (EventData.ObservedHistory.comp_inclusion_eq_of_backward_maps (H n) hat₁ hat₂ f₁ hc₁ hl₁ f₂ hc₂
          hl₂ _ hja₁ hja₂ hjt)
  have hvolX : ∀ r R' : ℝ, 0 < r → r < R' → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R' ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ' * a ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a) := by
      intro r R' hr hrR' C hC
      set a := min (min (R' - r) 1) (1 / (C + 1)) with ha
      have ha0 : 0 < a := lt_min (lt_min (by linarith only [hrR']) one_pos) (by positivity)
      have ha1 : a ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      have har : a ≤ R' - r := (min_le_left _ _).trans (min_le_left _ _)
      have haC : a * (C + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hac : a * C ≤ 1 := by nlinarith only [haC, ha0]
      have hac0 : 0 ≤ a * C := by positivity
      have h1 : (a * C) ^ 2 ≤ 1 := by nlinarith only [hac, hac0]
      have h2 : a ^ 2 ≤ 1 := by nlinarith only [ha0, ha1]
      refine ⟨a, v, ha0, hv, by linarith only [har], ?_, ?_⟩
      · calc a ^ 4 * C ^ 2 = a ^ 2 * (a * C) ^ 2 := by ring
          _ ≤ 1 * 1 := mul_le_mul h2 h1 (sq_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · have hD : 0 < r + 1 := by linarith only [hr]
        filter_upwards [hvol (r + 1) hD] with n hn x hx
        have hx' := riemannianClosedBallOf_mono _ _ (show r ≤ r + 1 by linarith only) hx
        have := hn x hx' a ha0 (by linarith only [ha1, hr])
        simpa [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace] using this
  obtain ⟨f, hf, P, F, ⟨C0, hC0⟩, hPc, hconn, -, V, N, hV, hVF, φ, hφ, hφF, G, hG0, hG, ψ, hψ,
      hconv⟩ :=
    exists_ancient_pointed_flow_limit_of_local_solutions X hcompact hvolX W h hball hsol hzero
      hjets hcompat
  have hinstP : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 P.M := inferInstance
  have hPhi1 : DifferentialGeometry.Analysis.AdmissiblePinchingFunction (fun _ : ℝ => (1 : ℝ)) :=
    DifferentialGeometry.Analysis.AdmissiblePinchingFunction.const one_pos
  have hQ' : Tendsto (fun n => (ε n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hεlim, Eventually.of_forall hε⟩)
  have hpinchW : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ q ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
      ∀ x : W k n, curvatureOperatorLowerBoundAt (h k n q) x
        (metricAlgebraicCurvatureTensorAt (h k n q) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (ε n)⁻¹ (fun _ : ℝ => (1 : ℝ))
          (metricScalarAt (h k n q) x)) := by
      intro k
      filter_upwards [hsurv k, hsec ((k + 3 : ℕ) : ℝ) (2 * ((k + 2 : ℕ) : ℝ)) (by positivity)
        (hθ k)] with n hn hsn q hq x
      obtain ⟨a, hat, ha, fs, hfs, hcr, htop, hp⟩ := hn.2.2.2.2.2
      have hxball : (x : ((H n).stageAt (t n)).Carrier) ∈ riemannianBallOf
          ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
          (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n)) := by
        have hx : (x : ((H n).stageAt (t n)).Carrier) ∈ (W k n : Set (X.obj n).M) := x.2
        rw [hn.1] at hx
        exact hx
      let Xtr : BackwardPointTrace (H n) ((H n).activeStage a) ((H n).activeStage (t n))
          ((H n).activeStage_mono hat) x.val :=
        { point := fun j h1 h2 => fs ⟨j, h1, h2⟩ x
          endpoint_eq := htop x
          crossing := fun i hf hl => hcr i hf hl x }
      have hqθ : q ∈ Icc (-(2 * ((k + 2 : ℕ) : ℝ))) 0 :=
        ⟨by have := hq.1; push_cast at this ⊢; linarith only [this, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))], hq.2⟩
      have hv := EventData.ObservedHistory.mem_Icc_of_mem_window (hR n) ha hqθ
      let w : Icc (0 : ℝ) (H n).horizon :=
        ⟨(t n : ℝ) + q / R n, a.2.1.trans hv.1, hv.2.trans (t n).2.2⟩
      let j : (H n).StageInterval ((H n).activeStage a) ((H n).activeStage (t n)) :=
        ⟨(H n).activeStage w, (H n).activeStage_mono (show a ≤ w from hv.1),
          (H n).activeStage_mono (show w ≤ t n from hv.2)⟩
      have hq' := hp q hqθ j ((H n).activeStage_mem w)
      have hs := hsn a hat ha x.val hxball Xtr w hv.1 hv.2
      have hop := (sectionalBoundedBelowAt_iff_curvatureOperatorLowerBoundAt
        finrank_euclideanSpace_fin).mp hs
      have hpull := (curvatureOperatorLowerBoundAt_localPullMetric_iff _ (fs j) (hfs j) x _).mpr hop
      rw [hq', curvatureOperatorLowerBoundAt_scaleMetric_iff]
      convert hpull using 1
      simp only [DifferentialGeometry.Analysis.rescalePinchingFunction, inv_inv, mul_one]
      ring
  obtain ⟨hcone, hcomplete⟩ := ancient_pointed_flow_limit_curvatureOperator_nonnegative_and_complete
    hf hPc hconn hV hG0 hG hψ hconv hQ' hPhi1 hpinchW
  have hbaseP : metricScalarAt P.metric P.basepoint = 1 := by
    refine DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.metricScalarAt_basepoint_eq_of_local_flow_limit hf F hV hφF hG0 hψ hconv ?_ ?_
    · intro k
      filter_upwards [hsurv k] with n hn z
      rw [hn.2.2.1, RicciRestriction.metricScalarAt_restrictOpen]
    · intro n
      change metricScalarAt (scaleMetric (R n) (hR n)
        ((H n).stageMetric ((H n).activeStage (t n)) (t n))) (y n) = 1
      rw [Geometry.Curvature.metricScalarAt_scaleMetric, hscal n, inv_mul_cancel₀ (hR n).ne']
  set Bs : ℝ := (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * |K| with hBs
  have hscalW : ∀ k, ∀ᶠ n in atTop, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ z : W k n,
      metricScalarAt (h k n s) z ≤ Bs := by
      intro k
      filter_upwards [hsurv k] with n hn s hs z
      have hs' : s ∈ Icc (-(2 * ((k + 2 : ℕ) : ℝ))) 0 :=
        ⟨by have := hs.1; push_cast at this ⊢; linarith only [this, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))], hs.2⟩
      have hc := hn.2.2.2.1 s hs' z
      have hsq : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (h k n s) z 4 (metricRm04At (h k n s) z)) ≤
          |K| := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hc
      exact (le_abs_self _).trans ((scalar_abs_le_rm (h k n s) z).trans
        (mul_le_mul_of_nonneg_left hsq (by exact sq_nonneg _)))
  have hbound := metricScalarAt_le_of_local_flow_limit hf hV hψ hconv hscalW hconn
  have hsource : ∀ s : ℝ, 0 < s → ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal v * ENNReal.ofReal (s ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj (f k)).M
          (X.obj (f k)).metric
          (riemannianBallOf (X.obj (f k)).metric (X.obj (f k)).basepoint s) := by
    intro s hs
    filter_upwards [hf.tendsto_atTop.eventually (hvol s hs)] with k hk
    have hbase : (X.obj (f k)).basepoint ∈
        riemannianClosedBallOf (X.obj (f k)).metric (X.obj (f k)).basepoint s := by
      rw [riemannianClosedBallOf, mem_ofPred_eq, riemannianEDistOf_self]
      exact bot_le
    have := hk _ hbase s hs le_rfl
    rw [← ENNReal.ofReal_mul hv.le]
    simpa [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace] using this
  have hlimvol := Geometry.Comparison.Volume.pointed_ball_volume_lower_of_eventually C0 hC0 hPc (ENNReal.ofReal v) hsource
  have hv0 : ENNReal.ofReal v ≠ 0 := (ENNReal.ofReal_pos.mpr hv).ne'
  have hG0vol : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal v * ENNReal.ofReal (r ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.M (G 0)
          (riemannianBallOf (G 0) P.basepoint r) := by
    rw [hG0]
    exact hlimvol
  have hBs0 : 0 ≤ Bs := by
    rw [hBs]
    exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hall := ballVolume_lower_all_times_of_ancient (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) G hG hcomplete
    hcone hBs0 hbound P.basepoint (ENNReal.ofReal v) hG0vol
  have hkappa : ∀ ρ : ℝ, 0 < ρ → Perelman.ParabolicallyKappaNoncollapsedBelowScale
      ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.M)) ancientTimeInterval
        v ρ := by
    intro ρ hρ
    refine ⟨hρ, fun time B _ _ => ⟨hv, ?_⟩⟩
    have h := hall (time : ℝ) time.2 B.center B.radius B.radius_pos
    have hpow : ENNReal.ofReal (B.radius ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
        ENNReal.ofReal B.radius ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
      ENNReal.ofReal_pow B.radius_pos.le _
    rw [hpow] at h
    exact h
  obtain ⟨hanc, -⟩ := isAncientKappaSolution_flowOfMetric_of_curvatureOperator_nonnegative
    P hG hG0 hconn hcomplete hcone hbound hv hkappa hbaseP
  have hnoncompact : NoncompactSpace P.M :=
    DifferentialGeometry.Geometry.Comparison.Volume.noncompact_of_positive_ball_volume_lower P.metric P.basepoint (ENNReal.ofReal v) hv0
      hlimvol
  have havr := Geometry.Comparison.Volume.asymptoticVolumeRatio_lower_of_ball_volume_lower P.metric P.basepoint
    (ENNReal.ofReal v) hlimvol
  have hzero := ancientKappaThree_avr_eq_zero
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric ancientTimeInterval P G hG) hanc (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) hnoncompact 0
    (by simp) P.basepoint
  change DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (G 0) P.basepoint = 0 at hzero
  rw [hG0] at hzero
  rw [hzero] at havr
  have hpos : 0 < ENNReal.ofReal v / DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
    ENNReal.div_pos hv0 (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top _)
  exact (not_le.mpr hpos) havr


end DifferentialGeometry.RicciFlow.LongTime
