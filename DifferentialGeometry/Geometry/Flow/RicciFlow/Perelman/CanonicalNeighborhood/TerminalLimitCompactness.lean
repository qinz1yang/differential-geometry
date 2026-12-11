module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedNoncollapse
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalLimitFrontierInputs
public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalSliceNoncollapse
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
public import DifferentialGeometry.Topology.Manifold.OrientationLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StaircaseCompactnessReduction

public import DifferentialGeometry.Geometry.Metric.Convergence.Noncollapsing
public import DifferentialGeometry.Geometry.Metric.Convergence.SourceCapture
public import DifferentialGeometry.Analysis.Pinching.Admissible
public section
public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hasInjRadiusAt_of_injOn_expMap
    (X : PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)) (p : X.M)
    {rho : ℝ} (hpos : 0 < rho)
    (hinj : Set.InjOn (fun v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p =>
      DifferentialGeometry.Geometry.Exponential.expMap (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X.metric p v)
      {v | Real.sqrt (X.metric.inner p v v) < rho}) :
    Bounds.HasInjRadiusAt X p rho := by
  exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.hasInjRadiusAt_of_expMap_injOn
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X p hpos hinj

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.riemannianMetricComplete_of_metricComplete
    (X : PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    (h : MetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X) :
    DifferentialGeometry.RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X.metric := by
  refine ⟨?_⟩
  let : TopologicalSpace X.M := X.topology
  let : ChartedSpace ThreeSpace X.M := X.charted
  let : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ X.M := X.smooth
  let : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 X.M :=
    IsManifold.of_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := X.M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace X.M := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel X.M
  let : T3Space X.M := inferInstance
  let : RiemannianBundle (fun x : X.M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :=
    ⟨X.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun x : X.M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :=
    ⟨⟨X.metric.inner, X.metric.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace X.M := EMetricSpace.ofRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel X.M
  exact MetricComplete.complete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X h

theorem terminalLimitBallInjectivity_of_curvatureAndNoncollapse
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {kappa' : ℝ} (hnc : X.TerminalSliceNoncollapsed kappa')
    (hcurv : TerminalDerivativeBounds X) :
    ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in Filter.atTop,
      ∀ x : ((X.toFlowSequence.atTime 0).obj i).M,
        riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.toFlowSequence.atTime 0).obj i).metric
          ((X.toFlowSequence.atTime 0).obj i).basepoint x ≤ ENNReal.ofReal r →
        Bounds.HasInjRadiusAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.toFlowSequence.atTime 0).obj i) x η := by
  classical
  intro r hr
  obtain ⟨C₀, hC₀⟩ := hcurv (r + 1) (by linarith) 0
  let C : ℝ := max C₀ 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hC₀le : C₀ ≤ C := le_max_left C₀ 1
  let rho : ℝ := min 1 (1 / C)
  have hrho_pos : 0 < rho := lt_min zero_lt_one (one_div_pos.mpr hCpos)
  have hrho_one : rho ≤ 1 := min_le_left 1 (1 / C)
  have hrho_inv : rho ≤ 1 / C := min_le_right 1 (1 / C)
  have hrhoC : rho * C ≤ 1 := (le_div_iff₀ hCpos).mp hrho_inv
  have hrho_sq : rho ^ 2 * C ≤ 1 := by
    calc rho ^ 2 * C = rho * (rho * C) := by ring
      _ ≤ rho * 1 := mul_le_mul_of_nonneg_left hrhoC hrho_pos.le
      _ = rho := mul_one rho
      _ ≤ 1 := hrho_one
  obtain ⟨iota, hiota, hinj⟩ := DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.local_metric_injectivity (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hnc.1
  refine ⟨iota * rho, mul_pos hiota hrho_pos, ?_⟩
  filter_upwards [hnc.2] with i hnc_i
  intro x hx
  have hzero : (0 : ℝ) ∈ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  let F : PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) := (X.toFlowSequence.atTime 0).obj i
  let x₀ : (X.term i).M := x
  let B : Noncollapsing.FlowMetricBall (X.term i).S ⟨0, hzero⟩ := ⟨x₀, rho, hrho_pos⟩
  have hcomp : MetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F := X.complete i 0 hzero
  let _ : TopologicalSpace (X.term i).M := (X.term i).topology
  let _ : ChartedSpace ThreeSpace (X.term i).M := (X.term i).charted
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (X.term i).M := (X.term i).smooth
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 (X.term i).M :=
    IsManifold.of_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.term i).M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace (X.term i).M := (X.term i).sigmaCompact
  let _ : T2Space (X.term i).M := (X.term i).t2
  let _ : RiemannianBundle (fun y : (X.term i).M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) := F.riemBundle (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
  let _ : IsContinuousRiemannianBundle ThreeSpace
      (fun y : (X.term i).M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) := F.riemBundle_cont (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
  let _ : EMetricSpace (X.term i).M := F.emetricSpace (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
  let _ : IsRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.term i).M := ⟨fun _ _ => rfl⟩
  have hed : ∀ a b : (X.term i).M,
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) a b = edist a b := by
    intro a b
    rw [riemannianEDistOf_eq_riemannianEDist (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0)
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        ((X.term i).S.metric 0)) a b]
    exact (IsRiemannianManifold.out (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a b).symm
  have hx₀ : riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0)
      (X.term i).basepoint x₀ ≤ ENNReal.ofReal r := hx
  have hx₀e : edist (X.term i).basepoint x₀ ≤ ENNReal.ofReal r := by
    have h := hx₀
    rwa [hed (X.term i).basepoint x₀] at h
  have hBctrl : B.IsSpatiallyRmControlled := by
    intro y hy
    have hy' : edist x₀ y < ENNReal.ofReal rho := by
      have h := hy
      change riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) x₀ y <
        ENNReal.ofReal rho at h
      rwa [hed x₀ y] at h
    have hdist : DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y ≤ r + 1 := by
      have hbase : riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0)
          (X.term i).basepoint y ≤ ENNReal.ofReal (r + 1) := by
        rw [hed (X.term i).basepoint y]
        calc edist (X.term i).basepoint y
            ≤ edist (X.term i).basepoint x₀ + edist x₀ y := edist_triangle _ _ _
          _ ≤ ENNReal.ofReal r + ENNReal.ofReal rho := add_le_add hx₀e hy'.le
          _ = ENNReal.ofReal (r + rho) := by
              rw [ENNReal.ofReal_add hr.le hrho_pos.le]
          _ ≤ ENNReal.ofReal (r + 1) := ENNReal.ofReal_le_ofReal (by linarith)
      simpa only [DifferentialGeometry.Geometry.Neck.metricDistance] using
        ENNReal.toReal_le_of_le_ofReal (by linarith : (0 : ℝ) ≤ r + 1) hbase
    have hCb : CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric 0) y ≤ C :=
      (hC₀ i y hdist).trans hC₀le
    have hnn : 0 ≤ DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y 4
        (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        ((X.term i).S.metric 0) y 4 _
    have hsqrt : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        ((X.term i).S.metric 0) y 4
        (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y)) ≤ C :=
      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.normSq0S_metricRm04At_le_curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y).trans
        hCb
    have hnorm : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y 4
        (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y) ≤ C ^ 2 := by
      calc DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y 4
            (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y)
          = (Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y 4
              (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y))) ^ 2 :=
            (Real.sq_sqrt hnn).symm
        _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    have hmain : rho ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y 4
        (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y) ≤ 1 := by
      have h1 : rho ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y 4
          (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y) ≤ rho ^ 4 * C ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      have h2 : rho ^ 4 * C ^ 2 = (rho ^ 2 * C) ^ 2 := by ring
      have h3 : (rho ^ 2 * C) ^ 2 ≤ 1 := by
        calc (rho ^ 2 * C) ^ 2 = (rho ^ 2 * C) * (rho ^ 2 * C) := by ring
          _ ≤ 1 * 1 := mul_le_mul hrho_sq hrho_sq (by positivity) zero_le_one
          _ = 1 := one_mul 1
      calc rho ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y 4
            (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y)
          ≤ rho ^ 4 * C ^ 2 := h1
        _ = (rho ^ 2 * C) ^ 2 := h2
        _ ≤ 1 := h3
    exact hmain
  have hvol : ENNReal.ofReal (kappa' * rho ^ Module.finrank ℝ ThreeSpace) ≤
      riemannianVolumeMeasure (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.term i).M) ((X.term i).S.metric 0)
        (riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) x₀ rho) := by
    have hB := hnc_i ⟨0, hzero⟩ rfl B hrho_one hBctrl
    rw [ENNReal.ofReal_mul hnc.1.le, ENNReal.ofReal_pow hrho_pos.le]
    convert hB.2 using 1
    rfl
  have hrmc : DifferentialGeometry.RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((X.term i).S.metric 0) :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.riemannianMetricComplete_of_metricComplete F hcomp
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hasInjRadiusAt_of_injOn_expMap F x₀ (mul_pos hiota hrho_pos)
    (hinj F.M F.metric hrmc x₀ rho hrho_pos (fun y hy => hBctrl y hy) hvol)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

set_option autoImplicit false
noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem NormalizedSequence.localCurvatureJetBound_atTime_zero
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (h : TerminalDerivativeBounds X) :
    KappaSolutions.LocalCurvatureJetBound (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0) := by
  intro rho hrho a
  obtain ⟨C, hC⟩ := h rho hrho a
  refine ⟨max C 0, le_max_right _ _, Filter.Eventually.of_forall fun i y hy => ?_⟩
  have hdist : DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y ≤ rho := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
    rw [ENNReal.toReal_ofReal hrho.le] at ht
    convert ht using 1
    with_unfolding_all rfl
  exact (hC i y hdist).trans (le_max_left _ _)

theorem NormalizedSequence.exists_oriented_metric_compact_limit
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) {kappa' : ℝ}
    (hnc : X.TerminalSliceNoncollapsed kappa') (hd : TerminalDerivativeBounds X) :
    ∃ P : Convergence.MetricCompactLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0),
      (∀ k, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData P.maps k) ∧
      ConnectedSpace P.limit.M ∧ Convergence.MetricSourceCapture P.maps ∧
      (∀ i, IsCompact (closure (P.maps.partialDiffeomorph i).source)) ∧
      (∀ i, IsConnected (P.maps.partialDiffeomorph i).source) ∧
      (∀ i, closure (P.maps.partialDiffeomorph i).source ⊆
        (P.maps.partialDiffeomorph (i + 1)).source) ∧
      (∃ o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection P.limit.M,
        ∀ i y, y ∈ (P.maps.partialDiffeomorph i).source →
          ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph i) y),
            DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt o (X.orientation (P.subseq i))
              (P.maps.partialDiffeomorph i) y hf) ∧
      MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1) := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hcomplete : SeqMetricComplete (X.toFlowSequence.atTime 0) := by
    refine ⟨fun i => X.complete i 0 ?_⟩
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  obtain ⟨P, hcanonical, hreference, hconnected, hprecompact, hsourceConnected, hnested⟩ :=
    exists_canonical_metric_compact_limit_with_source_geometry_of_local_curvature_injectivity
      (X.toFlowSequence.atTime 0) hcomplete X.connected
      (X.localCurvatureJetBound_atTime_zero hd)
      (terminalLimitBallInjectivity_of_curvatureAndNoncollapse X hnc hd)
  have hcapture := metricSourceCapture_of_metricConvergenceData P.convergence.metrics
    hreference P.limit_complete
  obtain ⟨σ, hσ, o, _, hcanonical', hcapture', hprecompact', hsourceConnected', hnested',
      horientation⟩ := DifferentialGeometry.Topology.Manifold.exists_oriented_subsequence_with_canonical_domains
    P.strictMono P.maps P.convergence.metrics hcanonical hcapture hprecompact
    hsourceConnected hnested X.orientation
  let Q := P.compSubseq σ hσ
  refine ⟨Q, hcanonical', hconnected, hcapture', hprecompact', hsourceConnected', hnested',
    ⟨o, horientation⟩, ?_⟩
  exact X.metric_noncollapsed_of_canonical_convergence hnc Q.limit Q.subseq Q.strictMono
    Q.maps Q.convergence.metrics hcanonical' Q.limit_complete

theorem terminal_limit_compactness_frontier {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    TerminalLimitCompactnessFrontier.{u} kappa sigma Phi := by
  obtain ⟨epsNC, hepsNC, hnc⟩ := exists_terminalSliceNoncollapsed.{u} hkappa
  obtain ⟨kappa', hkappa', hncX⟩ := hnc Phi hPhi
  refine ⟨epsNC, hepsNC, fun eps heps hle X _ hd => ?_⟩
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    X.exists_oriented_metric_compact_limit (hncX eps heps hle sigma X) hd
  exact ⟨P, h1, h2, h3, h4, h5, h6, h7, kappa', hkappa', h8⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
