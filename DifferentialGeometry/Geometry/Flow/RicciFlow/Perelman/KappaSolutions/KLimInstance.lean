module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BoundedAtDistanceFromRmBallBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalDerivativeLocalCurvatureBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimHarnackCollapseBoundReduction
public import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
public import DifferentialGeometry.Geometry.Comparison.Volume.EuclideanUnitBall
public import DifferentialGeometry.Geometry.Metric.Distance.EuclideanBall
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.DifferentialGeometry.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Topology.Homotopy.LoopModel
open CanonicalNeighborhood CanonicalNeighborhood
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

section General

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance klimBoundTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance klimBoundCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance klimBoundSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
local instance klimBoundC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance klimBoundC2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 2 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance klimBoundT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance klimBoundSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact

def KLimTerminalDerivativeBound (kappa : ℝ) : Prop :=
  ∃ K : ℝ → ℝ, (∀ A, 0 < K A) ∧
    ∀ (D : Analysis.TimeInterval.RealTimeInterval) (F : PointedFlowData.{u, uE, uH} (I := I) D),
      KLim (I := I) kappa F → F.S.scalar 0 F.basepoint = 1 →
        ∀ A : ℝ, 0 ≤ A → ∀ m : ℕ, ∀ y : F.M,
          riemannianEDistOf (I := I) (F.S.metric 0) F.basepoint y ≤
            ENNReal.ofReal A →
          CurvatureOperator.Derivatives.curvDerivNorm (I := I) m (F.S.metric 0) y ≤
            shiLocalUniformBound (Module.finrank ℝ E) m (K A) (Real.sqrt (K A)) * K A

omit [I.Boundaryless] in
theorem kLim_terminal_curvDerivNorm_zero_le_sqrt_three_mul_scalar
    (hdim : Module.finrank ℝ E = 3)
    {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
    {kappa : ℝ} (hK : KLim (I := I) kappa F)
    {t : ℝ} (ht : t ∈ D.carrier) (y : F.M) :
    CurvatureOperator.Derivatives.curvDerivNorm (I := I) 0 (F.S.metric t) y ≤
      Real.sqrt 3 * F.S.scalar t y := by
  have h := pointedFlow_rmNormLeScalar_of_nonnegativeOperator (I := I) F hdim
    hK.nonnegativeCurvatureOperator t ht y
  change Real.sqrt (CurvatureOperator.Derivatives.curvDerivNormSq (I := I) 0 (F.S.metric t) y) ≤
    Real.sqrt 3 * F.S.scalar t y at h
  simpa only [CurvatureOperator.Derivatives.curvDerivNorm] using h

theorem kLimTerminalDerivativeBound_of_localCurvatureBound
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ}
    (h : KLimLocalCurvatureBound.{u, uE, uH} (I := I) kappa) :
    KLimTerminalDerivativeBound.{u, uE, uH} (I := I) kappa := by
  obtain ⟨K, hK, hbound⟩ :=
    exists_normalized_klim_spatial_jet_constants_of_localCurvatureBound
      (I := I) hdim kappa h
  refine ⟨K, hK, fun D F hKL hbase A hA m y hy => ?_⟩
  have hb := hbound D F hKL hbase A hA 0 (le_refl (0 : ℝ)) m y hy
  simpa only [hdim] using hb

theorem kLimTerminalDerivativeBound_of_harnackCollapseBound
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ}
    (h : KLimHarnackCollapseBound.{u, uE, uH} (I := I) kappa) :
    KLimTerminalDerivativeBound.{u, uE, uH} (I := I) kappa :=
  kLimTerminalDerivativeBound_of_localCurvatureBound (I := I) hdim
    (kLimLocalCurvatureBound_of_harnackCollapseBound (I := I) hdim h)

end General

section ThreeSpace

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

def KLimBlowupLimitBridge (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∀ K : ℝ → ℝ, (∀ A, 0 < K A) →
    (∀ (D : Analysis.TimeInterval.RealTimeInterval) (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) D),
        KLim (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F → F.S.scalar 0 F.basepoint = 1 →
          ∀ A : ℝ, 0 ≤ A → ∀ m : ℕ, ∀ y : F.M,
            riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric 0) F.basepoint y ≤
              ENNReal.ofReal A →
            CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) m (F.S.metric 0) y ≤
              shiLocalUniformBound (Module.finrank ℝ ThreeSpace) m (K A)
                (Real.sqrt (K A)) * K A) →
      ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, TerminalDerivativeBounds X

theorem exists_terminalDerivativeBounds_of_kLimTerminalDerivativeBound_and_blowupBridge
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hK : KLimTerminalDerivativeBound.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa)
    (hb : KLimBlowupLimitBridge.{u} kappa sigma Phi) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi := by
  obtain ⟨K, hKpos, hKbound⟩ := hK
  exact hb K hKpos fun D F hKL hbase A hA m y hy =>
    hKbound D F hKL hbase A hA m y hy

theorem exists_terminalDerivativeBounds_of_harnackCollapseBound_and_blowupBridge
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : KLimHarnackCollapseBound.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa)
    (hb : KLimBlowupLimitBridge.{u} kappa sigma Phi) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi :=
  exists_terminalDerivativeBounds_of_kLimTerminalDerivativeBound_and_blowupBridge
    (kLimTerminalDerivativeBound_of_harnackCollapseBound (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (by simp [ThreeSpace]) h) hb

end ThreeSpace

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.DifferentialGeometry.Manifold Set
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH

local instance flatThreeSpaceMeasurable : MeasurableSpace ThreeSpace := borel ThreeSpace
local instance flatThreeSpaceBorel : BorelSpace ThreeSpace := ⟨rfl⟩

abbrev euclideanFlatFlow : PointedFlowData.{0, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval where
  M := ThreeSpace
  basepoint := 0
  S := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const (euclideanMetric (E := ThreeSpace))
  isSolution := isSolutionOn_const_of_ricciTensor_eq_zero (euclideanMetric (E := ThreeSpace))
    (fun x v w => DifferentialGeometry.Geometry.euclideanMetric_ricciTensor x v w)
    DifferentialGeometry.Geometry.Neck.ancientTimeInterval

theorem euclideanFlatFlow_rm04 (t : ℝ) (x : ThreeSpace) :
    euclideanFlatFlow.S.rm04 t x =
      metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (euclideanMetric (E := ThreeSpace)) x := by
  simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const_metric, metricRm04_apply]

theorem euclideanFlatFlow_metric (t : ℝ) :
    euclideanFlatFlow.S.metric t = euclideanMetric (E := ThreeSpace) :=
  DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const_metric (euclideanMetric (E := ThreeSpace)) t

theorem euclideanFlatFlow_rmNormSq (t : ℝ) (x : ThreeSpace) :
    euclideanFlatFlow.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) t x = 0 := by
  have h : euclideanFlatFlow.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) t x =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (euclideanMetric (E := ThreeSpace)) x 4
        (0 : Tensor0SSpace 4 DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := by
    rw [PointedFlowData.rmNormSq, euclideanFlatFlow_metric,
      euclideanFlatFlow_rm04,
      DifferentialGeometry.Geometry.euclideanMetric_metricRm04At_eq_zero]
  rw [h]
  simp only [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S]
  exact (DifferentialGeometry.Geometry.Metric.MetricFiberData.inner_self_eq_zero_iff _ (0 : Tensor0SSpace 4 DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x)).2 rfl

theorem euclideanFlatFlow_not_notFlat :
    ¬ PointedFlowNotFlat (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow := by
  rintro ⟨t, _ht, x, hx⟩
  exact hx (euclideanFlatFlow_rmNormSq t x)

theorem euclideanFlatFlow_nonnegativeCurvatureOperator (t : ℝ) :
    PointedFlowNonnegativeCurvatureOperator (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow t := by
  intro x n c v w
  rw [euclideanFlatFlow_rm04,
    DifferentialGeometry.Geometry.euclideanMetric_metricRm04At_eq_zero]
  simp only [Tensor0SSpace.zero_apply, mul_zero, Finset.sum_const_zero, le_refl]

theorem euclideanFlatFlow_noncollapsed {kappa : ℝ} (hkappa : 0 < kappa)
    (hvol : ENNReal.ofReal kappa ≤ DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3) :
    PointedFlowNoncollapsedAllScales (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow kappa := by
  intro time B _hcontrolled
  refine ⟨hkappa, ?_⟩
  have hvolume : B.volume = DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 *
      ENNReal.ofReal (B.radius ^ 3) := by
    simp only [Noncollapsing.FlowMetricBall.volume, Noncollapsing.FlowMetricBall.set, Noncollapsing.FlowMetricBall.setAt,
      volumeMeasureOn_eq_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const_metric]
    exact DifferentialGeometry.Geometry.Comparison.Volume.euclideanMetric_ball_volume B.center B.radius_pos
  rw [hvolume]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow B.radius_pos.le]
  exact mul_le_mul' hvol le_rfl

theorem euclideanFlatFlow_traceHarnack (t : ℝ) (ht : t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier)
    (x : ThreeSpace) (V : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    0 ≤ derivWithin (fun s : ℝ => euclideanFlatFlow.S.scalar s x)
          DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier t +
      2 * (euclideanFlatFlow.S.metric t).inner x
        (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow.S) t
          (euclideanFlatFlow.S.scalar t) x) V +
      2 * metricRicci (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := ThreeSpace)
        (euclideanFlatFlow.S.metric t) x (vec2 V V) := by
  have hcomplete : ∀ s ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier,
      RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (euclideanFlatFlow.S.metric s) :=
    fun _ _ => euclideanMetric_complete (E := ThreeSpace)
  have hcurv : ∀ a b : ℝ, Set.Icc a b ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier →
      ∃ C : ℝ, ∀ s ∈ Set.Icc a b, ∀ y : ThreeSpace,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (euclideanFlatFlow.S.metric s) y 4
          (euclideanFlatFlow.S.rm04 s y) ≤ C :=
    fun _ _ _ => ⟨0, fun s _ y => by
      rw [euclideanFlatFlow_rm04,
        DifferentialGeometry.Geometry.euclideanMetric_metricRm04At_eq_zero]
      simp only [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S]
      exact le_of_eq ((DifferentialGeometry.Geometry.Metric.MetricFiberData.inner_self_eq_zero_iff _
        (0 : Tensor0SSpace 4 DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y)).2 rfl)⟩
  have hR : ∀ s ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, ∀ y : ThreeSpace,
      metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := ThreeSpace)
        (euclideanFlatFlow.S.metric s) y ∈
        algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := ThreeSpace) := by
    intro s _ y
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const_metric, metricRm04_apply] using
      euclideanFlatFlow_nonnegativeCurvatureOperator s y n c v w
  by_cases ht0 : t = 0
  · subst t
    exact hamilton_ancient_trace_harnack_at_terminal euclideanFlatFlow.S
      euclideanFlatFlow.isSolution DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular
      hcomplete hcurv hR x V
  · have htneg : t < 0 := lt_of_le_of_ne
      (by simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using ht) ht0
    have htreg : t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, Set.mem_Iio] using htneg
    rw [derivWithin_of_mem_nhds (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_mem_nhds htreg)]
    apply hamilton_ancient_trace_harnack euclideanFlatFlow.S euclideanFlatFlow.isSolution
      (fun s hs => hcomplete s (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset hs))
      (fun a b hab => hcurv a b (hab.trans DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset))
      (fun s hs y => hR s (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset hs) y) _ x V
    intro s hs
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, Set.mem_Iio] using hs.trans_lt htneg

theorem not_kLim_euclideanFlatFlow (kappa : ℝ) :
    ¬ KLim (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa euclideanFlatFlow :=
  fun hK => euclideanFlatFlow_not_notFlat hK.notFlat

theorem euclideanFlatFlow_kLim_iff_notFlat {kappa : ℝ} (hkappa : 0 < kappa)
    (hvol : ENNReal.ofReal kappa ≤ DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3) :
    KLim (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa euclideanFlatFlow ↔
      PointedFlowNotFlat (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow := by
  refine ⟨fun hK => hK.notFlat, fun hflat => ?_⟩
  exact
    { dimension_ge_two := by norm_num [finrank_euclideanSpace, Fintype.card_fin]
      kappa_pos := hkappa
      carrier_eq := rfl
      regular_eq := rfl
      connected := inferInstance
      complete := fun _ _ => (euclideanMetric_complete (E := ThreeSpace)).complete
      nonnegativeCurvatureOperator := fun t _ =>
        euclideanFlatFlow_nonnegativeCurvatureOperator t
      noncollapsed := euclideanFlatFlow_noncollapsed hkappa hvol
      notFlat := hflat
      traceHarnack := fun t ht x V => euclideanFlatFlow_traceHarnack t ht x V }

section KappaMonotone

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private local instance kappaMonotoneMeasurable {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : MeasurableSpace F.M := borel F.M
private local instance kappaMonotoneBorel {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : BorelSpace F.M := ⟨rfl⟩

omit [CompleteSpace E] in
theorem flowMetricBall_isKappaNoncollapsed_of_kappa_le
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {t : Analysis.TimeInterval.RealTimeInterval.FlowTime D} {B : Noncollapsing.FlowMetricBall (I := I) S t}
    {kappa kappa' : ℝ} (hkappa : 0 < kappa) (hle : kappa ≤ kappa')
    (hB : B.IsKappaNoncollapsed kappa') : B.IsKappaNoncollapsed kappa := by
  obtain ⟨_, hvol⟩ := hB
  exact ⟨hkappa, (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl).trans hvol⟩

theorem pointedFlowNoncollapsedAllScales_of_kappa_le {D : Analysis.TimeInterval.RealTimeInterval}
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa kappa' : ℝ} (hkappa : 0 < kappa)
    (hle : kappa ≤ kappa') (h : PointedFlowNoncollapsedAllScales (I := I) F kappa') :
    PointedFlowNoncollapsedAllScales (I := I) F kappa :=
  fun time B hcontrolled =>
    flowMetricBall_isKappaNoncollapsed_of_kappa_le hkappa hle (h time B hcontrolled)

theorem kLim_of_kappa_le {D : Analysis.TimeInterval.RealTimeInterval}
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa kappa' : ℝ}
    (hK : KLim (I := I) kappa' F) (hkappa : 0 < kappa) (hle : kappa ≤ kappa') :
    KLim (I := I) kappa F :=
  { dimension_ge_two := hK.dimension_ge_two
    kappa_pos := hkappa
    carrier_eq := hK.carrier_eq
    regular_eq := hK.regular_eq
    connected := hK.connected
    complete := hK.complete
    nonnegativeCurvatureOperator := hK.nonnegativeCurvatureOperator
    noncollapsed := pointedFlowNoncollapsedAllScales_of_kappa_le hkappa hle hK.noncollapsed
    notFlat := hK.notFlat
    traceHarnack := hK.traceHarnack }

theorem kLimSeedVolumeBound_of_kappa_le {kappa kappa' : ℝ}
    (h : KLimSeedVolumeBound.{u, uE, uH} (I := I) kappa) (hkappa : 0 < kappa)
    (hle : kappa ≤ kappa') :
    KLimSeedVolumeBound.{u, uE, uH} (I := I) kappa' := by
  obtain ⟨v, hv, hbound⟩ := h
  exact ⟨v, hv, fun D F hK x hx => hbound D F (kLim_of_kappa_le hK hkappa hle) x hx⟩

theorem kLimNormalizedSeedVolumeBound_of_kappa_le {kappa kappa' : ℝ}
    (h : KLimNormalizedSeedVolumeBound.{u, uE, uH} (I := I) kappa) (hkappa : 0 < kappa)
    (hle : kappa ≤ kappa') :
    KLimNormalizedSeedVolumeBound.{u, uE, uH} (I := I) kappa' := by
  obtain ⟨v, hv, hbound⟩ := h
  exact ⟨v, hv, fun F hK hbase =>
    hbound F (kLim_of_kappa_le hK hkappa hle) hbase⟩

theorem kLimAnchoredScalarBound_of_kappa_le {kappa kappa' : ℝ}
    (h : KLimAnchoredScalarBound.{u, uE, uH} (I := I) kappa) (hkappa : 0 < kappa)
    (hle : kappa ≤ kappa') :
    KLimAnchoredScalarBound.{u, uE, uH} (I := I) kappa' := by
  intro v D hv hD
  obtain ⟨C, hC, hbound⟩ := h v D hv hD
  exact ⟨C, hC, fun T F hK p hp q hq =>
    hbound T F (kLim_of_kappa_le hK hkappa hle) p hp q hq⟩

theorem kLimThreeCollapseRadius_of_kappa_le {kappa kappa' : ℝ}
    (h : KLimThreeCollapseRadius.{u, uE, uH} (I := I) kappa) (hkappa : 0 < kappa)
    (hle : kappa ≤ kappa') :
    KLimThreeCollapseRadius.{u, uE, uH} (I := I) kappa' := by
  intro epsilon hepsilon
  obtain ⟨A, hA, hbound⟩ := h epsilon hepsilon
  exact ⟨A, hA, fun F hK hbase hscalar =>
    hbound F (kLim_of_kappa_le hK hkappa hle) hbase hscalar⟩

theorem kLimAlmostAncientCollapse_of_kappa_le {kappa kappa' : ℝ}
    (h : KLimAlmostAncientCollapse.{u, uE, uH} (I := I) kappa) (hkappa : 0 < kappa)
    (hle : kappa ≤ kappa') :
    KLimAlmostAncientCollapse.{u, uE, uH} (I := I) kappa' := by
  intro epsilon hepsilon
  obtain ⟨A, L, hA, hAL, hbound⟩ := h epsilon hepsilon
  exact ⟨A, L, hA, hAL, fun D F hK x Q r hQ hx hr hlocal hscale =>
    hbound D F (kLim_of_kappa_le hK hkappa hle) x Q r hQ hx hr hlocal hscale⟩

theorem kLimSeedAncientLimit_of_kappa_le {kappa kappa' : ℝ}
    (h : KLimSeedAncientLimit.{u, uE, uH} (I := I) kappa) (hkappa : 0 < kappa)
    (hle : kappa ≤ kappa') :
    KLimSeedAncientLimit.{u, uE, uH} (I := I) kappa' := by
  intro X hD hK hdim hvolume
  exact h X hD (fun i => kLim_of_kappa_le (hK i) hkappa hle) hdim hvolume

theorem kLimHarnackCollapseBound_of_kappa_le {kappa kappa' : ℝ}
    (h : KLimHarnackCollapseBound.{u, uE, uH} (I := I) kappa) (hkappa : 0 < kappa)
    (hle : kappa ≤ kappa') :
    KLimHarnackCollapseBound.{u, uE, uH} (I := I) kappa' :=
  ⟨kLimSeedVolumeBound_of_kappa_le h.1 hkappa hle,
    kLimAnchoredScalarBound_of_kappa_le h.2 hkappa hle⟩

theorem kLimLocalCurvatureBound_of_kappa_le {kappa kappa' : ℝ}
    (h : KLimLocalCurvatureBound.{u, uE, uH} (I := I) kappa) (hkappa : 0 < kappa)
    (hle : kappa ≤ kappa') :
    KLimLocalCurvatureBound.{u, uE, uH} (I := I) kappa' := by
  obtain ⟨C, hC, hbound⟩ := h
  exact ⟨C, hC, fun D F hK hbase A y hy t ht =>
    hbound D F (kLim_of_kappa_le hK hkappa hle) hbase A y hy t ht⟩

theorem kLimTerminalDerivativeBound_of_kappa_le {kappa kappa' : ℝ}
    (h : KLimTerminalDerivativeBound.{u, uE, uH} (I := I) kappa) (hkappa : 0 < kappa)
    (hle : kappa ≤ kappa') :
    KLimTerminalDerivativeBound.{u, uE, uH} (I := I) kappa' := by
  obtain ⟨K, hKpos, hbound⟩ := h
  exact ⟨K, hKpos, fun D F hK hbase A hA m y hy =>
    hbound D F (kLim_of_kappa_le hK hkappa hle) hbase A hA m y hy⟩

end KappaMonotone

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
