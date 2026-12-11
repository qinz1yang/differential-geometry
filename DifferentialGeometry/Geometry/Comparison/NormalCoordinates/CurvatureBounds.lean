module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Instances
public import Mathlib.Topology.Separation.CompletelyRegular
public import DifferentialGeometry.Geometry.Comparison.Jacobi.FrameBounds
public import DifferentialGeometry.Geometry.Comparison.Volume.Ball.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.NormalCoordinates

open _root_.Bundle Set _root_.Manifold
open DifferentialGeometry.Geometry.Exponential.Inverse.Branch
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal _root_.Bundle

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

def PointedRm04Bound
    (Y : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold
      (I := I)) (K : ℝ) : Prop :=
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  DifferentialGeometry.Geometry.Comparison.Volume.Ball.Rm04GlobalBound
    (I := I) (M := Y.M) Y.metric K

def PointedIntrinsicFrameControl
    (Y : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold
      (I := I))
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete
      (I := I) Y) (r : ℝ) : Prop :=
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M :=
    IsManifold.of_le (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace ℝ (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete
      (I := I) Y hcomplete
  let hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) Y.metric :=
    fun y w => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
      (I := I) Y.metric y w
  ∀ p : Y.M,
    (∀ z, ‖z‖ < r → ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
          Exponential.Intrinsic.Framed.Coordinates.intrinsicFrameMetric (I := I) Y.metric hEnorm p z v v ∧
        Exponential.Intrinsic.Framed.Coordinates.intrinsicFrameMetric (I := I) Y.metric hEnorm p z v v ≤ 2 * ‖v‖ ^ 2) ∧
    (∀ z, ‖z‖ < r → ∃ B : ExponentialInverseBranch (I := I) Y.metric hEnorm p,
      (Exponential.NormalCoordinates.normalFrame (I := I) Y.metric p z : E) ∈ B.hom.source) ∧
    IsLocalDiffeomorphOn (modelWithCornersSelf ℝ E) I ∞
      (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) Y.metric hEnorm p) (Metric.ball (0 : E) r)

theorem exists_uniform_metricEquiv_of_curvatureBound
    (Y : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold
      (I := I))
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete
      (I := I) Y)
    {K : ℝ} (hK : 0 ≤ K)
    (hRm : PointedRm04Bound (I := I) Y K) :
    ∃ r : ℝ, 0 < r ∧ PointedIntrinsicFrameControl (I := I) Y hcomplete r := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M :=
    IsManifold.of_le (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace ℝ (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : PseudoEMetricSpace Y.M := (Y.emetricSpace (I := I)).toPseudoEMetricSpace
  let : CompleteSpace Y.M :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete
      (I := I) Y hcomplete
  let hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) Y.metric :=
    fun y w => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
      (I := I) Y.metric y w
  change DifferentialGeometry.Geometry.Comparison.Volume.Ball.Rm04GlobalBound
    (I := I) (M := Y.M) Y.metric K at hRm
  obtain ⟨r, hr, hrR, hcontrol⟩ :=
    Comparison.Jacobi.exists_uniform_intrinsicFrame_metric_bounds_and_localDiffeomorph (I := I) (M := Y.M) Y.metric hEnorm
      (R := 1) (K := K) (by norm_num) hK
  refine ⟨r, hr, ?_⟩
  dsimp only [PointedIntrinsicFrameControl]
  intro p
  refine ⟨?_, ?_, ?_⟩
  · intro z hz v
    exact (hcontrol p (fun y _ => hRm y)).1 z
      (by simpa [Metric.mem_ball, dist_zero_right] using hz) v
  · intro z hz
    exact (hcontrol p (fun y _ => hRm y)).2.2.1 z
      (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  · exact (hcontrol p (fun y _ => hRm y)).2.2.2

theorem exists_uniform_metricEquiv_of_curvatureBound_uniform
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (Y : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold
          (I := I))
        (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete
          (I := I) Y),
        PointedRm04Bound (I := I) Y K →
          PointedIntrinsicFrameControl (I := I) Y hcomplete r := by
  obtain ⟨r, hr, hrR, herror⟩ :=
    Comparison.Jacobi.exists_uniform_intrinsicFrame_gronwall_scale (Module.finrank ℝ E)
      (R := 1) (K := K) (by norm_num) hK
  refine ⟨r, hr, ?_⟩
  intro Y hcomplete hRm
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M :=
    IsManifold.of_le (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace ℝ (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : PseudoEMetricSpace Y.M := (Y.emetricSpace (I := I)).toPseudoEMetricSpace
  let : CompleteSpace Y.M :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete
      (I := I) Y hcomplete
  let hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) Y.metric :=
    fun y w => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
      (I := I) Y.metric y w
  change DifferentialGeometry.Geometry.Comparison.Volume.Ball.Rm04GlobalBound
    (I := I) (M := Y.M) Y.metric K at hRm
  dsimp only [PointedIntrinsicFrameControl]
  intro p
  have hmetric : ∀ z, ‖z‖ < r → ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
          Exponential.Intrinsic.Framed.Coordinates.intrinsicFrameMetric (I := I) Y.metric hEnorm p z v v ∧
        Exponential.Intrinsic.Framed.Coordinates.intrinsicFrameMetric (I := I) Y.metric hEnorm p z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro z hz v
    exact Comparison.Jacobi.intrinsicFrameMetric_bounds_of_gronwall (I := I) (M := Y.M)
      Y.metric hEnorm p (K := K) (R := 1) hK (fun y _ => hRm y)
      (hz.trans_le hrR) (herror ‖z‖ (norm_nonneg _) hz.le) v
  have hnot : ∀ z ∈ Metric.ball (0 : E) r,
      ¬ ConjugatePoint.IsConjVec (I := I) Y.metric hEnorm p
        (Exponential.NormalCoordinates.normalFrame (I := I) Y.metric p z : E) := by
    intro z hz
    exact Exponential.Intrinsic.Framed.intrinsicFrame_not_conj (I := I) Y.metric hEnorm p z
      (by norm_num : (0 : ℝ) < 1 / 2)
      (fun v => (hmetric z (by simpa only [Metric.mem_ball, dist_zero_right] using hz) v).1)
  have hbranches : ∀ z, ‖z‖ < r →
      ∃ B : ExponentialInverseBranch (I := I) Y.metric hEnorm p,
        (Exponential.NormalCoordinates.normalFrame (I := I) Y.metric p z : E) ∈ B.hom.source := by
    intro z hz
    exact Exponential.Inverse.branch_of_not_conj (I := I) Y.metric hEnorm
      (hnot z (by simpa only [Metric.mem_ball, dist_zero_right] using hz))
  exact ⟨hmetric, hbranches,
    Exponential.Intrinsic.Framed.intrinsicFrame_localOn (I := I) Y.metric hEnorm p
      (Metric.ball (0 : E) r)
      (fun z hz => hbranches z (by simpa only [Metric.mem_ball, dist_zero_right] using hz))⟩

end DifferentialGeometry.Geometry.Comparison.NormalCoordinates
