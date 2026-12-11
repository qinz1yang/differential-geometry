module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.FiniteNormalCharts
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.FiniteNormalChartInputs
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.RotatedBallImage
public import DifferentialGeometry.Geometry.Metric.Approximation.ChartLimits.Atlas
public import DifferentialGeometry.Geometry.Metric.Approximation.ChartLimits.Basic
public import DifferentialGeometry.Geometry.Metric.Approximation.ChartLimits.Countable
public import DifferentialGeometry.Geometry.Metric.Approximation.ChartLimits.Radial
public import DifferentialGeometry.Geometry.Metric.Comparison.RadialChartDistance
public import DifferentialGeometry.Geometry.Metric.Convergence.NormalChartRealization
public import DifferentialGeometry.Topology.MetricSpace.SeparableCover

public section

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold Metric Filter Topology
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Approximation.ChartLimits
namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
universe u w

theorem exists_uniform_complete_normal_charts_of_pointed_bounds (n K : ℕ) (hn : 2 ≤ n)
    {r v S A : ℝ} (hr : 0 < r) (hv : 0 < v) (hS : 0 < S) (hA : 0 < A) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using (show n ≠ 0 by omega)⟩
    letI : NormedAddCommGroup ((EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ ((EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ 2 * a < 1 ∧
      ∀ (P : PointedRiemannianManifold.{u} (𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))))
        (hcomplete : MetricComplete P)
        (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M) (p : P.M),
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) P.M := P.charted
    letI : IsManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) ∞ P.M := P.smooth
    letI : IsManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 1 P.M :=
      IsManifold.of_le (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      P.riemBundle (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : (x : P.M) → InnerProductSpace Real (TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      P.riemInner (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : P.M => TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      P.riemBundle_cont (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : ∀ (x : P.M) (v : TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt (P.metric.inner x v v)) := by
      intro x v
      with_unfolding_all
        exact
          DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) P.metric x v
    ENNReal.ofReal v ≤ riemannianVolumeMeasure _ P.M P.metric
      (riemannianBallOf P.metric P.basepoint r) →
    (∀ q : ℕ, q ≤ K → ∀ y ∈ riemannianBallOf P.metric P.basepoint (2 * S + r + 4),
      CurvatureOperator.Derivatives.curvDerivNorm q P.metric y ≤ A) →
    p ∈ riemannianBallOf P.metric P.basepoint (S + 1) →
    ∀ Q : (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)), ∃ Φ : PartialDiffeomorph 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)) P.M ∞,
      Φ.source = Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (2 * a) ∧
      Φ.target = (intrinsicFramedExp P.metric hEnorm p ∘ Q) ''
        Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (2 * a) ∧
      EqOn Φ (intrinsicFramedExp P.metric hEnorm p ∘ Q) (Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (2 * a)) ∧
      Φ 0 = p ∧
      ContDiffOn ℝ ∞ (pullbackMetricCoefficients P.metric Φ) (Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (2 * a)) ∧
      ContDiffOn ℝ K (fun z => Ring.inverse
        (IsCoercive.gramCLM (pullbackMetricCoefficients P.metric Φ z)))
        (Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (2 * a)) ∧
      ∀ z ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) a,
        (∀ v : (EuclideanSpace ℝ (Fin n)), (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients P.metric Φ z v v ∧
          pullbackMetricCoefficients P.metric Φ z v v ≤ 2 * ‖v‖ ^ 2) ∧
        ∀ q : ℕ, q ≤ K →
          ‖iteratedFDeriv ℝ q (pullbackMetricCoefficients P.metric Φ) z‖ +
            ‖iteratedFDeriv ℝ q (fun y => Ring.inverse
              (IsCoercive.gramCLM (pullbackMetricCoefficients P.metric Φ y))) z‖ ≤ C := by
  let E := EuclideanSpace ℝ (Fin n)
  let _ : NeZero (Module.finrank ℝ E) := ⟨by simpa [E] using (show n ≠ 0 by omega)⟩
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  dsimp only
  obtain ⟨ι, hι, hi⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.uniform_injectivity_and_unit_ball_curvature
    n K hn hr hv hS hA
  obtain ⟨a, C, ha, hC, hsmall, hcharts⟩ :=
    NormalCoordinates.exists_uniform_complete_normal_charts n K (by omega) hA hι
  refine ⟨a, C, ha, hC, hsmall.trans_le (min_le_left _ _), ?_⟩
  intro P hcomplete hconn p
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace E P.M := P.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
  let _ : IsManifold 𝓘(ℝ, E) 1 P.M :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle 𝓘(ℝ, E) P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace 𝓘(ℝ, E) x) :=
    P.riemBundle (I := 𝓘(ℝ, E))
  let _ : (x : P.M) → InnerProductSpace Real (TangentSpace 𝓘(ℝ, E) x) :=
    P.riemInner (I := 𝓘(ℝ, E))
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace 𝓘(ℝ, E) x) :=
    P.riemBundle_cont (I := 𝓘(ℝ, E))
  let _ : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, E))
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := 𝓘(ℝ, E)) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  intro hvol hcurv hp Q
  obtain ⟨hinj, hjets⟩ := hi P hcomplete hvol hcurv p hp
  exact hcharts P hcomplete hconn p hjets hinj Q

theorem exists_uniform_complete_normal_charts_with_metric_laws (n K : ℕ) (hn : 2 ≤ n)
    {r v S A : ℝ} (hr : 0 < r) (hv : 0 < v) (hS : 0 < S) (hA : 0 < A) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using (show n ≠ 0 by omega)⟩
    letI : NormedAddCommGroup ((EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ ((EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ 2 * a < 1 ∧
      ∀ (P : PointedRiemannianManifold.{u} (𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))))
        (hcomplete : MetricComplete P)
        (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M) (p : P.M),
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) P.M := P.charted
    letI : IsManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) ∞ P.M := P.smooth
    letI : IsManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 1 P.M :=
      IsManifold.of_le (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      P.riemBundle (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : (x : P.M) → InnerProductSpace Real (TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      P.riemInner (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : P.M => TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      P.riemBundle_cont (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) P hcomplete
    letI : ConnectedSpace P.M := hconn
    letI : MetricSpace P.M := HopfRinow.riemMetricSpace (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (M := P.M)
    let hEnorm : ∀ (x : P.M) (v : TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt (P.metric.inner x v v)) := by
      intro x v
      with_unfolding_all
        exact
          DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) P.metric x v
    ENNReal.ofReal v ≤ riemannianVolumeMeasure _ P.M P.metric
      (riemannianBallOf P.metric P.basepoint r) →
    (∀ q : ℕ, q ≤ K → ∀ y ∈ riemannianBallOf P.metric P.basepoint (2 * S + r + 4),
      CurvatureOperator.Derivatives.curvDerivNorm q P.metric y ≤ A) →
    p ∈ riemannianBallOf P.metric P.basepoint (S + 1) →
    ∀ Q : (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)), ∃ Φ : PartialDiffeomorph 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)) P.M ∞,
      Φ.source = Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (2 * a) ∧
      Φ.target = (intrinsicFramedExp P.metric hEnorm p ∘ Q) ''
        Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (2 * a) ∧
      EqOn Φ (intrinsicFramedExp P.metric hEnorm p ∘ Q) (Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (2 * a)) ∧
      Φ 0 = p ∧
      ContDiffOn ℝ ∞ (pullbackMetricCoefficients P.metric Φ) (Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (2 * a)) ∧
      ContDiffOn ℝ K (fun z => Ring.inverse
        (IsCoercive.gramCLM (pullbackMetricCoefficients P.metric Φ z)))
        (Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (2 * a)) ∧
      (∀ z ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) a,
        (∀ v : (EuclideanSpace ℝ (Fin n)), (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients P.metric Φ z v v ∧
          pullbackMetricCoefficients P.metric Φ z v v ≤ 2 * ‖v‖ ^ 2) ∧
        ∀ q : ℕ, q ≤ K →
          ‖iteratedFDeriv ℝ q (pullbackMetricCoefficients P.metric Φ) z‖ +
            ‖iteratedFDeriv ℝ q (fun y => Ring.inverse
              (IsCoercive.gramCLM (pullbackMetricCoefficients P.metric Φ y))) z‖ ≤ C) ∧
      LipschitzWith 2 (fun z : Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) (a / 8) => Φ z) ∧
      AntilipschitzWith 2 (fun z : Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) (a / 8) => Φ z) ∧
      (∀ z ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (2 * a), dist (Φ z) p = ‖z‖) ∧
      (∀ r ≤ 2 * a, (Φ : (EuclideanSpace ℝ (Fin n)) → P.M) '' Metric.ball 0 r = Metric.ball p r) ∧
      ∀ r < 2 * a, (Φ : (EuclideanSpace ℝ (Fin n)) → P.M) '' Metric.closedBall 0 r = Metric.closedBall p r := by
  let E := EuclideanSpace ℝ (Fin n)
  let _ : NeZero (Module.finrank ℝ E) := ⟨by simpa [E] using (show n ≠ 0 by omega)⟩
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  dsimp only
  obtain ⟨a, C, ha, hC, hsmall, hcharts⟩ :=
    exists_uniform_complete_normal_charts_of_pointed_bounds n K hn hr hv hS hA
  refine ⟨a, C, ha, hC, hsmall, ?_⟩
  intro P hcomplete hconn p
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace E P.M := P.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
  let _ : IsManifold 𝓘(ℝ, E) 1 P.M :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle 𝓘(ℝ, E) P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace 𝓘(ℝ, E) x) :=
    P.riemBundle (I := 𝓘(ℝ, E))
  let _ : (x : P.M) → InnerProductSpace Real (TangentSpace 𝓘(ℝ, E) x) :=
    P.riemInner (I := 𝓘(ℝ, E))
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace 𝓘(ℝ, E) x) :=
    P.riemBundle_cont (I := 𝓘(ℝ, E))
  let _ : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, E))
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := 𝓘(ℝ, E)) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let _ : MetricSpace P.M := HopfRinow.riemMetricSpace (I := 𝓘(ℝ, E)) (M := P.M)
  let hEnorm : ∀ (x : P.M) (v : TangentSpace 𝓘(ℝ, E) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (P.metric.inner x v v)) := by
    intro x v
    with_unfolding_all
      exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(ℝ, E)) P.metric x v
  intro hvol hcurv hp Q
  obtain ⟨Φ, hsource, htarget, hmap, hzero, hsmooth, hinverse, hbounds⟩ :=
    hcharts P hcomplete hconn p hvol hcurv hp Q
  refine ⟨Φ, hsource, htarget, hmap, hzero, hsmooth, hinverse, hbounds, ?_⟩
  have hsrc' : Metric.ball (0 : E) (2 * a) ⊆ Φ.toOpenPartialHomeomorph.source := by
    intro x hx
    have hx' : x ∈ Φ.source := by
      rw [hsource]
      exact hx
    exact hx'
  have hgeom := Exponential.Intrinsic.Framed.radial_geometry_of_eqOn_intrinsicFramedExp P.metric hEnorm p Q
    Φ.toOpenPartialHomeomorph hsrc' hmap
  have hdist (x y : Metric.closedBall (0 : E) (a / 8)) :
      edist (x : E) y ≤ 2 * edist (Φ x) (Φ y) ∧
        edist (Φ x) (Φ y) ≤ 2 * edist (x : E) y := by
    apply Geometry.Metric.edist_bounds_of_normalized_radial_chart P.metric
      (show letI : RiemannianBundle (fun x : P.M => TangentSpace 𝓘(ℝ, E) x) :=
        ⟨P.metric.toRiemannianMetric⟩; IsRiemannianManifold 𝓘(ℝ, E) P.M from inferInstance)
      Φ.toOpenPartialHomeomorph
      (Φ.contMDiffOn_toFun.of_le (by decide))
      (Φ.contMDiffOn_invFun.of_le (by decide)) ha
    · exact (_root_.Metric.ball_subset_ball (by linarith)).trans hsrc'
    · exact (hgeom.2.1 a (by linarith)).trans
        (congrArg (fun y => Metric.ball y a) hzero.symm)
    · intro z hz
      have h := hgeom.1 z (_root_.Metric.ball_subset_ball (by linarith) hz)
      rw [← hzero] at h
      exact h
    · intro z hz
      exact (hbounds z (Metric.ball_subset_closedBall hz)).1
    · exact mem_closedBall_zero_iff.mp x.2
    · exact mem_closedBall_zero_iff.mp y.2
  refine ⟨?_, ?_, hgeom.1, hgeom.2.1, hgeom.2.2⟩
  · intro x y
    rw [ENNReal.coe_ofNat]
    exact (hdist x y).2
  · intro x y
    rw [ENNReal.coe_ofNat]
    exact (hdist x y).1

theorem exists_uniform_pointed_limit_normal_charts_of_approximations
    (n K : ℕ) (hn : 2 ≤ n) {r v S A : ℝ}
    (hr : 0 < r) (hv : 0 < v) (hS : 0 < S) (hA : 0 < A) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using (show n ≠ 0 by omega)⟩
    letI : NormedAddCommGroup ((EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ ((EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    ∃ (a C : ℝ) (ha : 0 < a), 0 < C ∧ 2 * a < 1 ∧
      ∀ (P : ℕ → PointedRiemannianManifold.{u} (𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))))
        (hcomplete : ∀ i, MetricComplete (P i))
        (hconn : ∀ i, letI : TopologicalSpace (P i).M := (P i).topology; ConnectedSpace (P i).M),
    letI : ∀ i, TopologicalSpace (P i).M := fun i => (P i).topology
    letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i).M := fun i => (P i).charted
    letI : ∀ i, IsManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) ∞ (P i).M := fun i => (P i).smooth
    letI : ∀ i, IsManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 1 (P i).M := fun i =>
      IsManifold.of_le (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (M := (P i).M) (n := ∞) (by decide)
    letI : ∀ i, SigmaCompactSpace (P i).M := fun i => (P i).sigmaCompact
    letI : ∀ i, T2Space (P i).M := fun i => (P i).t2
    letI : ∀ i, T2Space (TangentBundle 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (P i).M) :=
      fun i => (P i).t2TangentBundle
    letI : ∀ i, RiemannianBundle (fun x : (P i).M => TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      fun i => (P i).riemBundle (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : ∀ i, (x : (P i).M) → InnerProductSpace Real (TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      fun i => (P i).riemInner (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : ∀ i, IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : (P i).M => TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      fun i => (P i).riemBundle_cont (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : ∀ i, EMetricSpace (P i).M := fun i => (P i).emetricSpace (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : ∀ i, CompleteSpace (P i).M := fun i =>
      MetricComplete.complete (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (P i) (hcomplete i)
    letI : ∀ i, ConnectedSpace (P i).M := hconn
    letI : ∀ i, MetricSpace (P i).M := fun i =>
      HopfRinow.riemMetricSpace (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (M := (P i).M)
    let hEnorm : ∀ (i : ℕ) (x : (P i).M) (v : TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt ((P i).metric.inner x v v)) := by
      intro i x v
      with_unfolding_all
        exact
          DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (P i).metric x v
    ∀ (Q : ∀ i, (P i).M → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))),
    (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure _ (P i).M (P i).metric
      (riemannianBallOf (P i).metric (P i).basepoint r)) →
    (∀ i, ∀ k : ℕ, k ≤ K → ∀ y ∈ riemannianBallOf (P i).metric (P i).basepoint (2 * S + r + 4),
      CurvatureOperator.Derivatives.curvDerivNorm k (P i).metric y ≤ A) →
    ∀ (X : Type w) [MetricSpace X] [ProperSpace X] (p q : X) (R ε : ℕ → ℝ)
      (F : ∀ i, DifferentialGeometry.Geometry.Metric.Approximation.PointedBallApprox (P i).basepoint p (R i) (ε i)),
      Tendsto R atTop atTop → Tendsto ε atTop (𝓝 0) → q ∈ ball p S →
    ∃ (z : ∀ i, (P i).M)
      (Φ : ∀ i, PartialDiffeomorph 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))
        (EuclideanSpace ℝ (Fin n)) (P i).M ∞)
      (σ : ℕ → ℕ) (g : closedBall (0 : EuclideanSpace ℝ (Fin n)) (a / 8) → X),
      (q = p → ∀ i, z i = (P i).basepoint) ∧
      (∀ i, z i ∈ closedBall (P i).basepoint (R i) ∧ z i ∈ ball (P i).basepoint (S + 1)) ∧
      Tendsto (fun i => (F i).extendToWholeSpace (z i)) atTop (𝓝 q) ∧
      (∀ i, (Φ i).source = ball 0 (2 * a) ∧
        EqOn (Φ i) (intrinsicFramedExp (P i).metric (hEnorm i) (z i) ∘ Q i (z i))
          (ball 0 (2 * a)) ∧
        Φ i 0 = z i ∧
        ContDiffOn ℝ ∞ (pullbackMetricCoefficients (P i).metric (Φ i)) (ball 0 (2 * a)) ∧
        ContDiffOn ℝ K (fun w => Ring.inverse
          (IsCoercive.gramCLM (pullbackMetricCoefficients (P i).metric (Φ i) w)))
          (ball 0 (2 * a)) ∧
        (∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) a,
          (∀ v : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
              pullbackMetricCoefficients (P i).metric (Φ i) w v v ∧
            pullbackMetricCoefficients (P i).metric (Φ i) w v v ≤ 2 * ‖v‖ ^ 2) ∧
          ∀ k : ℕ, k ≤ K →
            ‖iteratedFDeriv ℝ k (pullbackMetricCoefficients (P i).metric (Φ i)) w‖ +
              ‖iteratedFDeriv ℝ k (fun y => Ring.inverse
                (IsCoercive.gramCLM (pullbackMetricCoefficients (P i).metric (Φ i) y))) w‖ ≤ C) ∧
        LipschitzWith 2 (fun w : closedBall (0 : EuclideanSpace ℝ (Fin n)) (a / 8) => Φ i w) ∧
        AntilipschitzWith 2 (fun w : closedBall (0 : EuclideanSpace ℝ (Fin n)) (a / 8) => Φ i w) ∧
        (∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * a), dist (Φ i w) (z i) = ‖w‖) ∧
        (∀ t ≤ 2 * a, (Φ i : EuclideanSpace ℝ (Fin n) → (P i).M) '' ball 0 t = ball (z i) t) ∧
        ∀ t < 2 * a,
          (Φ i : EuclideanSpace ℝ (Fin n) → (P i).M) '' closedBall 0 t = closedBall (z i) t) ∧
      StrictMono σ ∧ LipschitzWith 2 g ∧ AntilipschitzWith 2 g ∧
      g ⟨0, mem_closedBall_self (div_nonneg ha.le (by norm_num))⟩ = q ∧
      (∀ w, dist (g w) q = ‖(w : EuclideanSpace ℝ (Fin n))‖) ∧
      (∀ i (w : closedBall (0 : EuclideanSpace ℝ (Fin n)) (a / 8)),
        Φ (σ i) w ∈ closedBall (P (σ i)).basepoint (R (σ i))) ∧
      TendstoUniformly (fun i (w : closedBall (0 : EuclideanSpace ℝ (Fin n)) (a / 8)) =>
        (F (σ i)).extendToWholeSpace (Φ (σ i) w)) g atTop ∧
      ball q (a / 8) ⊆ range g ∧
      ∃ e : ball (0 : EuclideanSpace ℝ (Fin n)) (a / 16) ≃ₜ ball q (a / 16),
        (e ⟨0, mem_ball_self (div_pos ha (by norm_num))⟩ : X) = q ∧
        LipschitzWith 2 e ∧ AntilipschitzWith 2 e ∧
        ∀ w, (e w : X) = g ⟨w, _root_.Metric.closedBall_subset_closedBall (by linarith [ha])
          (ball_subset_closedBall w.property)⟩ := by
  let E := EuclideanSpace ℝ (Fin n)
  let _ : NeZero (Module.finrank ℝ E) := ⟨by simpa [E] using (show n ≠ 0 by omega)⟩
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  dsimp only
  obtain ⟨a, C, ha, hC, hsmall, hcharts⟩ :=
    exists_uniform_complete_normal_charts_with_metric_laws.{u}
      n K hn hr hv hS hA
  refine ⟨a, C, ha, hC, hsmall, ?_⟩
  intro P hcomplete hconn
  let _ : ∀ i, TopologicalSpace (P i).M := fun i => (P i).topology
  let _ : ∀ i, ChartedSpace E (P i).M := fun i => (P i).charted
  let _ : ∀ i, IsManifold 𝓘(ℝ, E) ∞ (P i).M := fun i => (P i).smooth
  let _ : ∀ i, IsManifold 𝓘(ℝ, E) 1 (P i).M := fun i =>
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := (P i).M) (n := ∞) (by decide)
  let _ : ∀ i, SigmaCompactSpace (P i).M := fun i => (P i).sigmaCompact
  let _ : ∀ i, T2Space (P i).M := fun i => (P i).t2
  let _ : ∀ i, T2Space (TangentBundle 𝓘(ℝ, E) (P i).M) := fun i => (P i).t2TangentBundle
  let _ : ∀ i, RiemannianBundle (fun x : (P i).M => TangentSpace 𝓘(ℝ, E) x) :=
    fun i => (P i).riemBundle (I := 𝓘(ℝ, E))
  let _ : ∀ i, (x : (P i).M) → InnerProductSpace Real (TangentSpace 𝓘(ℝ, E) x) :=
    fun i => (P i).riemInner (I := 𝓘(ℝ, E))
  let _ : ∀ i, IsContinuousRiemannianBundle E
      (fun x : (P i).M => TangentSpace 𝓘(ℝ, E) x) :=
    fun i => (P i).riemBundle_cont (I := 𝓘(ℝ, E))
  let _ : ∀ i, EMetricSpace (P i).M := fun i => (P i).emetricSpace (I := 𝓘(ℝ, E))
  let _ : ∀ i, CompleteSpace (P i).M := fun i =>
    MetricComplete.complete (I := 𝓘(ℝ, E)) (P i) (hcomplete i)
  let _ : ∀ i, ConnectedSpace (P i).M := hconn
  let _ : ∀ i, MetricSpace (P i).M := fun i =>
    HopfRinow.riemMetricSpace (I := 𝓘(ℝ, E)) (M := (P i).M)
  intro Q hvol hcurv X _ _ p q R ε F hR hε hq
  obtain ⟨z, hzp, hz, hzconv⟩ :=
    exists_approximating_centers p q (fun i => (P i).basepoint) F hR hε hS hq
  have hzi (i : ℕ) : z i ∈ riemannianBallOf (P i).metric (P i).basepoint (S + 1) := by
    have h1 : dist (P i).basepoint (z i) < S + 1 := by
      rw [dist_comm]
      exact (hz i).2
    have h2 : edist (P i).basepoint (z i) < ENNReal.ofReal (S + 1) := edist_lt_ofReal.mpr h1
    exact h2
  have hgeom := fun i : ℕ =>
    hcharts (P i) (hcomplete i) (hconn i) (z i) (hvol i) (hcurv i) (hzi i) (Q i (z i))
  choose Φ hΦ using hgeom
  have hnormal := fun i : ℕ => (hΦ i).2.2
  have hzero := fun i : ℕ => (hnormal i).2.1
  have hmetric := fun i : ℕ => (hnormal i).2.2.2.2.2
  have hlip := fun i : ℕ => (hmetric i).1
  have hanti := fun i : ℕ => (hmetric i).2.1
  have hrad := fun i : ℕ => (hmetric i).2.2.1
  have hclosed := fun i : ℕ => (hmetric i).2.2.2.2
  let c (i : ℕ) : closedBall (0 : E) (a / 8) → (P i).M := fun w => Φ i w
  let w₀ : closedBall (0 : E) (a / 8) :=
    ⟨0, mem_closedBall_self (div_nonneg ha.le (by norm_num))⟩
  have hc0 (i : ℕ) : c i w₀ = z i := hzero i
  obtain ⟨σ, g, hσ, hg, hg', hg0, hmem, hconv, hcov⟩ :=
    exists_bilipschitz_chart_limit_of_approximations w₀ p q (fun i => (P i).basepoint)
      2 2 F hR hε c
      (Eventually.of_forall fun i => by
        rw [hc0]
        exact (hz i).1)
      (by
        simp only [hc0]
        exact hzconv)
      hlip hanti
  have hcoverage : ball q (a / 8) ⊆ range g := by
    apply hcov (a / 8)
    apply Eventually.of_forall
    intro i
    rw [hc0]
    intro y hy
    have hy' : y ∈ (Φ i : E → (P i).M) '' closedBall 0 (a / 8) := by
      rw [hclosed i (a / 8) (by linarith [ha])]
      exact ball_subset_closedBall hy
    obtain ⟨w, hw, heq⟩ := hy'
    exact Set.mem_range.mpr ⟨⟨w, hw⟩, heq⟩
  have hradg (w : closedBall (0 : E) (a / 8)) : dist (g w) q = ‖(w : E)‖ := by
    have hrad' : ∀ i (u : closedBall (0 : E) (a / 8)),
        dist (c (σ i) u) (c (σ i) w₀) = ‖(u : E)‖ := by
      intro i u
      rw [hc0]
      exact hrad (σ i) u (closedBall_subset_ball (by linarith [ha]) u.property)
    exact dist_eq_norm_of_radial_chart_limit w₀ p q (fun i => (P (σ i)).basepoint)
      (fun i => F (σ i)) (hε.comp hσ.tendsto_atTop) (fun i => c (σ i)) g hg0
      (Eventually.of_forall fun i => hmem i) hconv hrad' w
  refine ⟨z, Φ, σ, g, hzp, hz, hzconv, fun i => ⟨(hΦ i).1, hnormal i⟩, hσ, hg, hg', hg0,
    hradg, hmem, hconv, hcoverage,
    exists_radial_ball_homeomorph ha q g hg hg' hg0 hradg hcoverage⟩

theorem exists_countable_pointed_limit_normal_charts_of_approximations
    (n K : ℕ) (hn : 2 ≤ n) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) (hA : ∀ R > 0, 0 < A R) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using (show n ≠ 0 by omega)⟩
    letI : NormedAddCommGroup ((EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ ((EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    ∃ (a C : ℕ → ℝ) (ha : ∀ t, 0 < a t), (∀ t, 0 < C t ∧ 2 * a t < 1) ∧
      ∀ (P : ℕ → PointedRiemannianManifold.{u} (𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))))
        (hcomplete : ∀ i, MetricComplete (P i))
        (hconn : ∀ i, letI : TopologicalSpace (P i).M := (P i).topology; ConnectedSpace (P i).M),
    letI : ∀ i, TopologicalSpace (P i).M := fun i => (P i).topology
    letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i).M := fun i => (P i).charted
    letI : ∀ i, IsManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) ∞ (P i).M := fun i => (P i).smooth
    letI : ∀ i, IsManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 1 (P i).M := fun i =>
      IsManifold.of_le (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (M := (P i).M) (n := ∞) (by decide)
    letI : ∀ i, SigmaCompactSpace (P i).M := fun i => (P i).sigmaCompact
    letI : ∀ i, T2Space (P i).M := fun i => (P i).t2
    letI : ∀ i, T2Space (TangentBundle 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (P i).M) :=
      fun i => (P i).t2TangentBundle
    letI : ∀ i, RiemannianBundle (fun x : (P i).M => TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      fun i => (P i).riemBundle (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : ∀ i, (x : (P i).M) → InnerProductSpace Real (TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      fun i => (P i).riemInner (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : ∀ i, IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : (P i).M => TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      fun i => (P i).riemBundle_cont (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : ∀ i, EMetricSpace (P i).M := fun i => (P i).emetricSpace (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : ∀ i, CompleteSpace (P i).M := fun i =>
      MetricComplete.complete (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (P i) (hcomplete i)
    letI : ∀ i, ConnectedSpace (P i).M := hconn
    letI : ∀ i, MetricSpace (P i).M := fun i =>
      HopfRinow.riemMetricSpace (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (M := (P i).M)
    let hEnorm : ∀ (i : ℕ) (x : (P i).M) (v : TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt ((P i).metric.inner x v v)) := by
      intro i x v
      with_unfolding_all
        exact
          DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (P i).metric x v
    ∀ (Q : ∀ i, (P i).M → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))),
    (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure _ (P i).M (P i).metric
      (riemannianBallOf (P i).metric (P i).basepoint r)) →
    (∀ R > 0, ∀ i, ∀ k ≤ K, ∀ y ∈ riemannianBallOf (P i).metric (P i).basepoint R,
      CurvatureOperator.Derivatives.curvDerivNorm k (P i).metric y ≤ A R) →
    ∀ (X : Type w) [MetricSpace X] [ProperSpace X] (p : X) (R ε : ℕ → ℝ)
      (F : ∀ i, DifferentialGeometry.Geometry.Metric.Approximation.PointedBallApprox (P i).basepoint p (R i) (ε i)),
      Tendsto R atTop atTop → Tendsto ε atTop (𝓝 0) →
    ∃ (q : Option (ℕ × ℕ) → X) (z : Option (ℕ × ℕ) → ∀ i, (P i).M)
      (Φ : Option (ℕ × ℕ) → ∀ i, PartialDiffeomorph 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)) (P i).M ∞)
      (σ : ℕ → ℕ)
      (g : ∀ j : Option (ℕ × ℕ),
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (a (j.elim 0 Prod.fst) / 8) → X)
      (ψ : Option (ℕ × ℕ) → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) X),
      q none = p ∧ (∀ i, Φ none i 0 = (P i).basepoint) ∧ StrictMono σ ∧
      (⋃ j : Option (ℕ × ℕ), ball (q j) (a (j.elim 0 Prod.fst) / 64)) = univ ∧
      (∀ x, ∃ j : Option (ℕ × ℕ), x ∈ (ψ j).target) ∧
      ∀ j : Option (ℕ × ℕ),
        q j ∈ ball p (((j.elim 0 Prod.fst : ℕ) : ℝ) + 1) ∧
        (q j = p → ∀ i, z j i = (P i).basepoint) ∧
        (∀ i, z j i ∈ closedBall (P i).basepoint (R i) ∧
          z j i ∈ ball (P i).basepoint (((j.elim 0 Prod.fst : ℕ) : ℝ) + 2)) ∧
        Tendsto (fun i => (F i).extendToWholeSpace (z j i)) atTop (𝓝 (q j)) ∧
        (∀ i, (Φ j i).source = ball 0 (2 * a (j.elim 0 Prod.fst)) ∧
          EqOn (Φ j i) (intrinsicFramedExp (P i).metric (hEnorm i) (z j i) ∘ Q i (z j i))
            (ball 0 (2 * a (j.elim 0 Prod.fst))) ∧
          Φ j i 0 = z j i ∧
          ContDiffOn ℝ ∞ (pullbackMetricCoefficients (P i).metric (Φ j i))
            (ball 0 (2 * a (j.elim 0 Prod.fst))) ∧
          ContDiffOn ℝ K (fun w => Ring.inverse
            (IsCoercive.gramCLM (pullbackMetricCoefficients (P i).metric (Φ j i) w)))
            (ball 0 (2 * a (j.elim 0 Prod.fst))) ∧
          (∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (a (j.elim 0 Prod.fst)),
            (∀ v : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
                pullbackMetricCoefficients (P i).metric (Φ j i) w v v ∧
              pullbackMetricCoefficients (P i).metric (Φ j i) w v v ≤ 2 * ‖v‖ ^ 2) ∧
            ∀ k : ℕ, k ≤ K →
              ‖iteratedFDeriv ℝ k (pullbackMetricCoefficients (P i).metric (Φ j i)) w‖ +
                ‖iteratedFDeriv ℝ k (fun y => Ring.inverse
                  (IsCoercive.gramCLM (pullbackMetricCoefficients (P i).metric (Φ j i) y))) w‖ ≤
                C (j.elim 0 Prod.fst)) ∧
          LipschitzWith 2 (fun w : closedBall (0 : EuclideanSpace ℝ (Fin n))
            (a (j.elim 0 Prod.fst) / 8) => Φ j i w) ∧
          AntilipschitzWith 2 (fun w : closedBall (0 : EuclideanSpace ℝ (Fin n))
            (a (j.elim 0 Prod.fst) / 8) => Φ j i w) ∧
          (∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * a (j.elim 0 Prod.fst)),
            dist (Φ j i w) (z j i) = ‖w‖) ∧
          (∀ t ≤ 2 * a (j.elim 0 Prod.fst),
            (Φ j i : EuclideanSpace ℝ (Fin n) → (P i).M) '' ball 0 t = ball (z j i) t) ∧
          ∀ t < 2 * a (j.elim 0 Prod.fst),
            (Φ j i : EuclideanSpace ℝ (Fin n) → (P i).M) '' closedBall 0 t =
              closedBall (z j i) t) ∧
        LipschitzWith 2 (g j) ∧ AntilipschitzWith 2 (g j) ∧
        g j ⟨0, mem_closedBall_self (div_nonneg (ha (j.elim 0 Prod.fst)).le (by norm_num))⟩ =
          q j ∧
        (∀ u, dist (g j u) (q j) = ‖(u : EuclideanSpace ℝ (Fin n))‖) ∧
        (∀ᶠ i in atTop, ∀ u : closedBall (0 : EuclideanSpace ℝ (Fin n))
            (a (j.elim 0 Prod.fst) / 8),
          Φ j (σ i) u ∈ closedBall (P (σ i)).basepoint (R (σ i))) ∧
        TendstoUniformly (fun i (u : closedBall (0 : EuclideanSpace ℝ (Fin n))
            (a (j.elim 0 Prod.fst) / 8)) =>
          (F (σ i)).extendToWholeSpace (Φ j (σ i) u)) (g j) atTop ∧
        ball (q j) (a (j.elim 0 Prod.fst) / 8) ⊆ range (g j) ∧
        (ψ j).source = ball 0 (a (j.elim 0 Prod.fst) / 16) ∧
        (ψ j).target = ball (q j) (a (j.elim 0 Prod.fst) / 16) ∧ ψ j 0 = q j ∧
        LipschitzWith 2 (fun u : ball (0 : EuclideanSpace ℝ (Fin n))
          (a (j.elim 0 Prod.fst) / 16) => ψ j u) ∧
        AntilipschitzWith 2 (fun u : ball (0 : EuclideanSpace ℝ (Fin n))
          (a (j.elim 0 Prod.fst) / 16) => ψ j u) ∧
        ∀ u : ball (0 : EuclideanSpace ℝ (Fin n)) (a (j.elim 0 Prod.fst) / 16),
          ψ j u = g j ⟨u, (ball_subset_closedBall.trans
            (_root_.Metric.closedBall_subset_closedBall (by linarith [ha (j.elim 0 Prod.fst)]))) u.property⟩ := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let _ : NeZero (Module.finrank ℝ E) := ⟨by simpa [E] using (show n ≠ 0 by omega)⟩
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have H (t : ℕ) :=
    exists_uniform_pointed_limit_normal_charts_of_approximations.{u, w}
      n K hn hr hv (show 0 < (t : ℝ) + 1 by positivity)
      (hA (2 * ((t : ℝ) + 1) + r + 4) (by positivity))
  choose a C hAC using H
  have ha (t : ℕ) : 0 < a t := (hAC t).1
  have hC (t : ℕ) : 0 < C t := (hAC t).2.1
  have hsmall (t : ℕ) : 2 * a t < 1 := (hAC t).2.2.1
  have hcharts (t : ℕ) := (hAC t).2.2.2
  refine ⟨a, C, ha, fun t => ⟨hC t, hsmall t⟩, ?_⟩
  intro P hcomplete hconn
  let _ : ∀ i, TopologicalSpace (P i).M := fun i => (P i).topology
  let _ : ∀ i, ChartedSpace E (P i).M := fun i => (P i).charted
  let _ : ∀ i, IsManifold 𝓘(ℝ, E) ∞ (P i).M := fun i => (P i).smooth
  let _ : ∀ i, IsManifold 𝓘(ℝ, E) 1 (P i).M := fun i =>
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := (P i).M) (n := ∞) (by decide)
  let _ : ∀ i, SigmaCompactSpace (P i).M := fun i => (P i).sigmaCompact
  let _ : ∀ i, T2Space (P i).M := fun i => (P i).t2
  let _ : ∀ i, T2Space (TangentBundle 𝓘(ℝ, E) (P i).M) := fun i => (P i).t2TangentBundle
  let _ : ∀ i, RiemannianBundle (fun x : (P i).M => TangentSpace 𝓘(ℝ, E) x) :=
    fun i => (P i).riemBundle (I := 𝓘(ℝ, E))
  let _ : ∀ i, (x : (P i).M) → InnerProductSpace Real (TangentSpace 𝓘(ℝ, E) x) :=
    fun i => (P i).riemInner (I := 𝓘(ℝ, E))
  let _ : ∀ i, IsContinuousRiemannianBundle E
      (fun x : (P i).M => TangentSpace 𝓘(ℝ, E) x) :=
    fun i => (P i).riemBundle_cont (I := 𝓘(ℝ, E))
  let _ : ∀ i, EMetricSpace (P i).M := fun i => (P i).emetricSpace (I := 𝓘(ℝ, E))
  let _ : ∀ i, CompleteSpace (P i).M := fun i =>
    MetricComplete.complete (I := 𝓘(ℝ, E)) (P i) (hcomplete i)
  let _ : ∀ i, ConnectedSpace (P i).M := hconn
  let _ : ∀ i, MetricSpace (P i).M := fun i =>
    HopfRinow.riemMetricSpace (I := 𝓘(ℝ, E)) (M := (P i).M)
  change ∀ (Q : ∀ i, (P i).M → (E ≃ₗᵢ[ℝ] E)), _
  intro Q hvol hcurv X _ _ p R ε F hR hε
  obtain ⟨q, hq0, hq, hcover⟩ :=
    DifferentialGeometry.Topology.exists_countable_ball_cover_by_shells p
  have hqs (j : Option (ℕ × ℕ)) : q j ∈ ball p (((j.elim 0 Prod.fst : ℕ) : ℝ) + 1) := by
    cases j with
    | none =>
      rw [hq0]
      exact mem_ball_self (by positivity)
    | some sj => exact hq sj.1 sj.2
  have each (j : Option (ℕ × ℕ)) :=
    hcharts (j.elim 0 Prod.fst) P hcomplete hconn Q hvol
      (hcurv (2 * (((j.elim 0 Prod.fst : ℕ) : ℝ) + 1) + r + 4) (by positivity))
      X p (q j) R ε F hR hε (hqs j)
  choose z Φ hrest using each
  have hdata (j : Option (ℕ × ℕ)) :=
    (hrest j).choose_spec.choose_spec
  have hzp (j : Option (ℕ × ℕ)) := (hdata j).1
  have hz (j : Option (ℕ × ℕ)) := (hdata j).2.1
  have hzconv (j : Option (ℕ × ℕ)) := (hdata j).2.2.1
  have hchart (j : Option (ℕ × ℕ)) := (hdata j).2.2.2.1
  let w₀ (j : Option (ℕ × ℕ)) : closedBall (0 : E) (a (j.elim 0 Prod.fst) / 8) :=
    ⟨0, mem_closedBall_self (div_nonneg (ha (j.elim 0 Prod.fst)).le (by norm_num))⟩
  let c (i : ℕ) (j : Option (ℕ × ℕ)) (u : closedBall (0 : E) (a (j.elim 0 Prod.fst) / 8)) :
      (P i).M := Φ j i u
  have hc0 (j : Option (ℕ × ℕ)) (i : ℕ) : c i j (w₀ j) = z j i := (hchart j i).2.2.1
  obtain ⟨σ, g, hσ, hg⟩ := exists_bilipschitz_chart_limits_of_approximations
    w₀ p q (fun i => (P i).basepoint) (fun _ => 2) (fun _ => 2) F hR hε c
    (fun j => Eventually.of_forall fun i => by
      rw [hc0]
      exact (hz j i).1)
    (fun j => by
      simp only [hc0]
      exact hzconv j)
    (fun j => Eventually.of_forall fun i =>
      ⟨(hchart j i).2.2.2.2.2.2.1, (hchart j i).2.2.2.2.2.2.2.1⟩)
  have hradg (j : Option (ℕ × ℕ)) (u : closedBall (0 : E) (a (j.elim 0 Prod.fst) / 8)) :
      dist (g j u) (q j) = ‖(u : E)‖ := by
    obtain ⟨_, _, hzero, hmem, hconv, _⟩ := hg j
    have hrad' : ∀ i (v : closedBall (0 : E) (a (j.elim 0 Prod.fst) / 8)),
        dist (c (σ i) j v) (c (σ i) j (w₀ j)) = ‖(v : E)‖ := by
      intro i v
      rw [hc0]
      exact (hchart j (σ i)).2.2.2.2.2.2.2.2.1 v
        (closedBall_subset_ball (by linarith only [ha (j.elim 0 Prod.fst)]) v.property)
    exact dist_eq_norm_of_radial_chart_limit (w₀ j) p (q j) (fun i => (P (σ i)).basepoint)
      (fun i => F (σ i)) (hε.comp hσ.tendsto_atTop) (fun i => c (σ i) j) (g j) hzero hmem
      hconv hrad' u
  have hcoverage (j : Option (ℕ × ℕ)) :
      ball (q j) (a (j.elim 0 Prod.fst) / 8) ⊆ range (g j) := by
    apply (hg j).2.2.2.2.2 (a (j.elim 0 Prod.fst) / 8)
    apply Eventually.of_forall
    intro i
    rw [hc0]
    intro y hy
    have he : y ∈ (Φ j i : E → (P i).M) '' closedBall 0 (a (j.elim 0 Prod.fst) / 8) := by
      rw [(hchart j i).2.2.2.2.2.2.2.2.2.2 (a (j.elim 0 Prod.fst) / 8)
        (by linarith only [ha (j.elim 0 Prod.fst)])]
      exact ball_subset_closedBall hy
    obtain ⟨v, hv, heq⟩ := he
    exact Set.mem_range.mpr ⟨⟨v, hv⟩, heq⟩
  have hopen (j : Option (ℕ × ℕ)) := exists_radial_openPartialHomeomorph_of_closedBall
    (div_pos (ha (j.elim 0 Prod.fst)) (by norm_num : (0 : ℝ) < 16))
    (by linarith only [ha (j.elim 0 Prod.fst)]) (q j) (g j) (hg j).1 (hg j).2.1 (hradg j)
    ((_root_.Metric.ball_subset_ball (by linarith only [ha (j.elim 0 Prod.fst)])).trans (hcoverage j))
  choose ψ hψs hψt hψlip hψanti hψmap using hopen
  have hsmallcover : (⋃ j : Option (ℕ × ℕ), ball (q j) (a (j.elim 0 Prod.fst) / 64)) = univ :=
    hcover (fun t => a t / 64) (fun t => div_pos (ha t) (by norm_num))
  refine ⟨q, z, Φ, σ, g, ψ, hq0, fun i => (hchart none i).2.2.1.trans (hzp none hq0 i), hσ,
    hsmallcover, ?_, ?_⟩
  · intro x
    obtain ⟨j, hj⟩ := mem_iUnion.mp (Set.eq_univ_iff_forall.mp hsmallcover x)
    refine ⟨j, ?_⟩
    rw [hψt j]
    exact _root_.Metric.ball_subset_ball (by linarith only [ha (j.elim 0 Prod.fst)]) hj
  · intro j
    obtain ⟨hlip, hanti, hzero, hmem, hconv, _⟩ := hg j
    have hz2 (i : ℕ) : z j i ∈ closedBall (P i).basepoint (R i) ∧
        z j i ∈ ball (P i).basepoint (((j.elim 0 Prod.fst : ℕ) : ℝ) + 2) :=
      ⟨(hz j i).1, _root_.Metric.ball_subset_ball (by linarith only) (hz j i).2⟩
    have hψ0 : ψ j 0 = q j :=
      (hψmap j ⟨0, mem_ball_self (div_pos (ha (j.elim 0 Prod.fst)) (by norm_num))⟩).trans hzero
    exact ⟨hqs j, hzp j, hz2, hzconv j, hchart j, hlip, hanti, hzero, hradg j, hmem, hconv,
      hcoverage j, hψs j, hψt j, hψ0, hψlip j, hψanti j, hψmap j⟩

private theorem tendstoUniformly_comp_strictMono {α β : Type*} [UniformSpace β]
    {F : ℕ → α → β} {f : α → β} (h : TendstoUniformly F f atTop)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoUniformly (fun i => F (σ i)) f atTop :=
  fun u hu => hσ.tendsto_atTop.eventually (h u hu)

private theorem tendstoUniformlyOn_ball_of_closedBall
    {E X : Type*} [NormedAddCommGroup E] [MetricSpace X]
    {ρ δ : ℝ} (hρδ : ρ ≤ δ) {G : ℕ → E → X} {g : closedBall (0 : E) δ → X} {f : E → X}
    (hconv : TendstoUniformly (fun i (u : closedBall (0 : E) δ) => G i u) g atTop)
    (hf : ∀ u : ball (0 : E) ρ, f u = g ⟨u,
      (ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall hρδ)) u.property⟩) :
    TendstoUniformlyOn G f atTop (ball 0 ρ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [Metric.tendstoUniformly_iff.mp hconv η hη] with i hi
  intro u hu
  have h := hi ⟨u, (ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall hρδ)) hu⟩
  have hfu : f u = g ⟨u, (ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall hρδ)) hu⟩ :=
    hf ⟨u, hu⟩
  rw [hfu]
  exact h

private theorem exists_limit_atlas_of_normal_chart_limits
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace X] [Countable ι]
    {Y : ℕ → Type*} [∀ i, MetricSpace (Y i)] [∀ i, ChartedSpace E (Y i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (Y i)]
    (K : ℕ) (hK : 1 ≤ K) (p : X) (o : ∀ i, Y i) {R ε : ℕ → ℝ}
    (F : ∀ i, DifferentialGeometry.Geometry.Metric.Approximation.PointedBallApprox (o i) p (R i) (ε i)) (hε : Tendsto ε atTop (𝓝 0))
    (g : ∀ i, DifferentialGeometry.SmoothRiemannianMetric 𝓘(ℝ, E) (Y i))
    (a C : ι → ℝ) (ha : ∀ j, 0 < a j)
    (Φ : ι → ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E (Y i) ∞) (z : ι → ∀ i, Y i)
    (hΦs : ∀ j i, (Φ j i).source = ball 0 (2 * a j)) (hΦ0 : ∀ j i, Φ j i 0 = z j i)
    (hrad : ∀ j i, ∀ w ∈ ball (0 : E) (2 * a j), dist (Φ j i w) (z j i) = ‖w‖)
    (himage : ∀ j i, ∀ t ≤ 2 * a j, (Φ j i : E → Y i) '' ball 0 t = ball (z j i) t)
    (hell : ∀ j i, ∀ w ∈ closedBall (0 : E) (a j), ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients (g i) (Φ j i) w v v ∧
        pullbackMetricCoefficients (g i) (Φ j i) w v v ≤ 2 * ‖v‖ ^ 2)
    (hjets : ∀ j i, ∀ w ∈ closedBall (0 : E) (a j), ∀ k : ℕ, k ≤ K →
      ‖iteratedFDeriv ℝ k (pullbackMetricCoefficients (g i) (Φ j i)) w‖ ≤ C j)
    (gl : ∀ j, closedBall (0 : E) (a j / 8) → X)
    (hmem : ∀ j, ∀ᶠ i in atTop, ∀ u : closedBall (0 : E) (a j / 8),
      Φ j i u ∈ closedBall (o i) (R i))
    (hconv : ∀ j, TendstoUniformly (fun i (u : closedBall (0 : E) (a j / 8)) =>
      (F i).extendToWholeSpace (Φ j i u)) (gl j) atTop)
    (ψ : ι → OpenPartialHomeomorph E X) (q : ι → X)
    (hψs : ∀ j, (ψ j).source = ball 0 (a j / 16))
    (hψt : ∀ j, (ψ j).target = ball (q j) (a j / 16)) (hψ0 : ∀ j, ψ j 0 = q j)
    (hcover : ∀ x, ∃ j, x ∈ (ψ j).target)
    (hψanti : ∀ j, AntilipschitzWith 2 (fun u : ball (0 : E) (a j / 16) => ψ j u))
    (hψmap : ∀ j, ∀ u : ball (0 : E) (a j / 16), ψ j u = gl j ⟨u, (ball_subset_closedBall.trans
      (_root_.Metric.closedBall_subset_closedBall (by linarith [ha j]))) u.property⟩) :
    ∃ (σ : ℕ → ℕ) (b : ι → E → E →L[ℝ] E →L[ℝ] ℝ), StrictMono σ ∧
      (∀ j, ContDiffOn ℝ (K - 1 : ℕ) (b j) (ball 0 (a j)) ∧
        (∀ u ∈ ball (0 : E) (a j), ∀ v w : E, b j u v w = b j u w v) ∧
        (∀ u ∈ ball (0 : E) (a j), ∀ v : E,
          (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ b j u v v ∧ b j u v v ≤ 2 * ‖v‖ ^ 2) ∧
        ∀ D : Set E, IsCompact D → D ⊆ ball 0 (a j) →
          Analysis.Calculus.MapConvergence.MapCPConvergenceOn D (K - 1)
            (fun i => pullbackMetricCoefficients (g (σ i)) (Φ j (σ i))) (b j)) ∧
      (∀ j d, ContDiffOn ℝ K ((ψ j).trans (ψ d).symm) ((ψ j).trans (ψ d).symm).source ∧
        ∀ S : Set E, IsCompact S → S ⊆ ((ψ j).trans (ψ d).symm).source →
          Analysis.Calculus.MapConvergence.MapCPConvergenceOn S K (fun i u => (Φ d (σ i)).symm (Φ j (σ i) u))
            ((ψ j).trans (ψ d).symm) ∧
          ∃ s : ℝ, 0 < s ∧ s < a d / 16 ∧ ∀ᶠ i in atTop,
            S ⊆ ((Φ j (σ i)).trans (Φ d (σ i)).symm).source ∧
            MapsTo (fun u => (Φ d (σ i)).symm (Φ j (σ i) u)) S (closedBall 0 s)) ∧
      (∀ j d u, u ∈ ((ψ j).symm.symm.trans (ψ d).symm).source →
        b j u = (b d (((ψ j).symm.symm.trans (ψ d).symm) u)).bilinearComp
          (fderiv ℝ ((ψ j).symm.symm.trans (ψ d).symm) u)
          (fderiv ℝ ((ψ j).symm.symm.trans (ψ d).symm) u)) ∧
      (∀ j d, ContDiffOn ℝ ((K - 1 + 1 : ℕ) : ℕ∞ω) ((ψ j).symm.symm.trans (ψ d).symm)
        ((ψ j).symm.symm.trans (ψ d).symm).source) ∧
      (letI := DifferentialGeometry.Topology.Manifold.chartedSpaceOfOpenCover
        (fun j => (ψ j).symm) hcover
       IsManifold 𝓘(ℝ, E) K X) := by
  have hdom (j : ι) : ∀ᶠ i in atTop, ∀ u ∈ ball (0 : E) (a j / 16),
      Φ j i u ∈ closedBall (o i) (R i) := by
    filter_upwards [hmem j] with i hi u hu
    exact hi ⟨u, (ball_subset_closedBall.trans
      (_root_.Metric.closedBall_subset_closedBall (by linarith [ha j]))) hu⟩
  have hlim (j : ι) : TendstoUniformlyOn (fun i u => (F i).extendToWholeSpace (Φ j i u))
      (ψ j) atTop (ball 0 (a j / 16)) :=
    tendstoUniformlyOn_ball_of_closedBall (by linarith [ha j])
      (G := fun i u => (F i).extendToWholeSpace (Φ j i u)) (hconv j) (hψmap j)
  have hρ (j : ι) : 0 < a j / 16 := div_pos (ha j) (by norm_num)
  have hρr (j : ι) : a j / 16 ≤ 2 * a j := by linarith [ha j]
  have hρV (j : ι) : ball (0 : E) (a j / 16) ⊆ ball 0 (a j) :=
    _root_.Metric.ball_subset_ball (by linarith [ha j])
  have hVr (j : ι) : ball (0 : E) (a j) ⊆ ball 0 (2 * a j) :=
    _root_.Metric.ball_subset_ball (by linarith [ha j])
  have hell' (j : ι) : ∀ᶠ i in atTop, ∀ u ∈ ball (0 : E) (a j), ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients (g i) (Φ j i) u v v ∧
        pullbackMetricCoefficients (g i) (Φ j i) u v v ≤ 2 * ‖v‖ ^ 2 :=
    Eventually.of_forall fun i u hu => hell j i u (ball_subset_closedBall hu)
  have hjets' (j : ι) : ∀ᶠ i in atTop, ∀ k : ℕ, k ≤ K → ∀ u ∈ ball (0 : E) (a j),
      ‖iteratedFDeriv ℝ k (pullbackMetricCoefficients (g i) (Φ j i)) u‖ ≤ C j :=
    Eventually.of_forall fun i k hk u hu => hjets j i u (ball_subset_closedBall hu) k hk
  exact exists_limit_atlas_of_pointed_chart_limits K hK p o F hε g Φ z (fun j => 2 * a j)
    hΦs hΦ0 hrad himage ψ q (fun j => a j / 16) hρ hρr hψs hψt hψ0 hcover (fun _ => 2)
    hψanti hdom hlim (fun j => ball 0 (a j)) (fun _ => isOpen_ball) hρV hVr C hell' hjets'

theorem exists_smooth_riemannian_limit_of_approximations
    (n K : ℕ) (hn : 2 ≤ n) (hK : 1 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) (hA : ∀ R > 0, 0 < A R) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using (show n ≠ 0 by omega)⟩
    letI : NormedAddCommGroup ((EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ ((EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    ∃ (a C : ℕ → ℝ) (ha : ∀ t, 0 < a t), (∀ t, 0 < C t ∧ 2 * a t < 1) ∧
      ∀ (P : ℕ → PointedRiemannianManifold.{u} (𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))))
        (hcomplete : ∀ i, MetricComplete (P i))
        (hconn : ∀ i, letI : TopologicalSpace (P i).M := (P i).topology; ConnectedSpace (P i).M),
    letI : ∀ i, TopologicalSpace (P i).M := fun i => (P i).topology
    letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i).M := fun i => (P i).charted
    letI : ∀ i, IsManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) ∞ (P i).M := fun i => (P i).smooth
    letI : ∀ i, IsManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 1 (P i).M := fun i =>
      IsManifold.of_le (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (M := (P i).M) (n := ∞) (by decide)
    letI : ∀ i, SigmaCompactSpace (P i).M := fun i => (P i).sigmaCompact
    letI : ∀ i, T2Space (P i).M := fun i => (P i).t2
    letI : ∀ i, T2Space (TangentBundle 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (P i).M) :=
      fun i => (P i).t2TangentBundle
    letI : ∀ i, RiemannianBundle (fun x : (P i).M => TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      fun i => (P i).riemBundle (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : ∀ i, (x : (P i).M) → InnerProductSpace Real (TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      fun i => (P i).riemInner (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : ∀ i, IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : (P i).M => TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x) :=
      fun i => (P i).riemBundle_cont (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : ∀ i, EMetricSpace (P i).M := fun i => (P i).emetricSpace (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))))
    letI : ∀ i, CompleteSpace (P i).M := fun i =>
      MetricComplete.complete (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (P i) (hcomplete i)
    letI : ∀ i, ConnectedSpace (P i).M := hconn
    letI : ∀ i, MetricSpace (P i).M := fun i =>
      HopfRinow.riemMetricSpace (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (M := (P i).M)
    let hEnorm : ∀ (i : ℕ) (x : (P i).M) (v : TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt ((P i).metric.inner x v v)) := by
      intro i x v
      with_unfolding_all
        exact
          DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) (P i).metric x v
    ∀ (Q : ∀ i, (P i).M → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))),
    (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure _ (P i).M (P i).metric
      (riemannianBallOf (P i).metric (P i).basepoint r)) →
    (∀ R > 0, ∀ i, ∀ k ≤ K, ∀ y ∈ riemannianBallOf (P i).metric (P i).basepoint R,
      CurvatureOperator.Derivatives.curvDerivNorm k (P i).metric y ≤ A R) →
    ∀ (X : Type w) [MetricSpace X] [ProperSpace X],
    (∀ x y : X, Metric.intrinsicEDist x y = edist x y) →
    ∀ (p : X) (R ε : ℕ → ℝ) (F : ∀ i, DifferentialGeometry.Geometry.Metric.Approximation.PointedBallApprox (P i).basepoint p (R i) (ε i)),
      Tendsto R atTop atTop → Tendsto ε atTop (𝓝 0) →
    ∃ (q : Option (ℕ × ℕ) → X) (z : Option (ℕ × ℕ) → ∀ i, (P i).M)
      (Φ : Option (ℕ × ℕ) → ∀ i, PartialDiffeomorph 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)) (P i).M ∞)
      (τ : ℕ → ℕ)
      (g : ∀ j : Option (ℕ × ℕ),
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (a (j.elim 0 Prod.fst) / 8) → X)
      (ψ : Option (ℕ × ℕ) → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) X)
      (hcover : ∀ x, ∃ j : Option (ℕ × ℕ), x ∈ (ψ j).target)
      (b : Option (ℕ × ℕ) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      q none = p ∧ (∀ i, Φ none i 0 = (P i).basepoint) ∧ StrictMono τ ∧
      (⋃ j : Option (ℕ × ℕ), ball (q j) (a (j.elim 0 Prod.fst) / 64)) = univ ∧
      (∀ j : Option (ℕ × ℕ),
        q j ∈ ball p (((j.elim 0 Prod.fst : ℕ) : ℝ) + 1) ∧
        (q j = p → ∀ i, z j i = (P i).basepoint) ∧
        (∀ i, z j i ∈ closedBall (P i).basepoint (R i) ∧
          z j i ∈ ball (P i).basepoint (((j.elim 0 Prod.fst : ℕ) : ℝ) + 2)) ∧
        Tendsto (fun i => (F i).extendToWholeSpace (z j i)) atTop (𝓝 (q j)) ∧
        (∀ i, (Φ j i).source = ball 0 (2 * a (j.elim 0 Prod.fst)) ∧
          EqOn (Φ j i) (intrinsicFramedExp (P i).metric (hEnorm i) (z j i) ∘ Q i (z j i))
            (ball 0 (2 * a (j.elim 0 Prod.fst))) ∧
          Φ j i 0 = z j i ∧
          ContDiffOn ℝ ∞ (pullbackMetricCoefficients (P i).metric (Φ j i))
            (ball 0 (2 * a (j.elim 0 Prod.fst))) ∧
          ContDiffOn ℝ K (fun w => Ring.inverse
            (IsCoercive.gramCLM (pullbackMetricCoefficients (P i).metric (Φ j i) w)))
            (ball 0 (2 * a (j.elim 0 Prod.fst))) ∧
          (∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (a (j.elim 0 Prod.fst)),
            (∀ v : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
                pullbackMetricCoefficients (P i).metric (Φ j i) w v v ∧
              pullbackMetricCoefficients (P i).metric (Φ j i) w v v ≤ 2 * ‖v‖ ^ 2) ∧
            ∀ k : ℕ, k ≤ K →
              ‖iteratedFDeriv ℝ k (pullbackMetricCoefficients (P i).metric (Φ j i)) w‖ +
                ‖iteratedFDeriv ℝ k (fun y => Ring.inverse
                  (IsCoercive.gramCLM (pullbackMetricCoefficients (P i).metric (Φ j i) y))) w‖ ≤
                C (j.elim 0 Prod.fst)) ∧
          LipschitzWith 2 (fun w : closedBall (0 : EuclideanSpace ℝ (Fin n))
            (a (j.elim 0 Prod.fst) / 8) => Φ j i w) ∧
          AntilipschitzWith 2 (fun w : closedBall (0 : EuclideanSpace ℝ (Fin n))
            (a (j.elim 0 Prod.fst) / 8) => Φ j i w) ∧
          (∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * a (j.elim 0 Prod.fst)),
            dist (Φ j i w) (z j i) = ‖w‖) ∧
          (∀ t ≤ 2 * a (j.elim 0 Prod.fst),
            (Φ j i : EuclideanSpace ℝ (Fin n) → (P i).M) '' ball 0 t = ball (z j i) t) ∧
          ∀ t < 2 * a (j.elim 0 Prod.fst),
            (Φ j i : EuclideanSpace ℝ (Fin n) → (P i).M) '' closedBall 0 t =
              closedBall (z j i) t) ∧
        LipschitzWith 2 (g j) ∧ AntilipschitzWith 2 (g j) ∧
        g j ⟨0, mem_closedBall_self (div_nonneg (ha (j.elim 0 Prod.fst)).le (by norm_num))⟩ =
          q j ∧
        (∀ u, dist (g j u) (q j) = ‖(u : EuclideanSpace ℝ (Fin n))‖) ∧
        (∀ᶠ i in atTop, ∀ u : closedBall (0 : EuclideanSpace ℝ (Fin n))
            (a (j.elim 0 Prod.fst) / 8),
          Φ j (τ i) u ∈ closedBall (P (τ i)).basepoint (R (τ i))) ∧
        TendstoUniformly (fun i (u : closedBall (0 : EuclideanSpace ℝ (Fin n))
            (a (j.elim 0 Prod.fst) / 8)) =>
          (F (τ i)).extendToWholeSpace (Φ j (τ i) u)) (g j) atTop ∧
        ball (q j) (a (j.elim 0 Prod.fst) / 8) ⊆ range (g j) ∧
        (ψ j).source = ball 0 (a (j.elim 0 Prod.fst) / 16) ∧
        (ψ j).target = ball (q j) (a (j.elim 0 Prod.fst) / 16) ∧ ψ j 0 = q j ∧
        LipschitzWith 2 (fun u : ball (0 : EuclideanSpace ℝ (Fin n))
          (a (j.elim 0 Prod.fst) / 16) => ψ j u) ∧
        AntilipschitzWith 2 (fun u : ball (0 : EuclideanSpace ℝ (Fin n))
          (a (j.elim 0 Prod.fst) / 16) => ψ j u) ∧
        ∀ u : ball (0 : EuclideanSpace ℝ (Fin n)) (a (j.elim 0 Prod.fst) / 16),
          ψ j u = g j ⟨u, (ball_subset_closedBall.trans
            (_root_.Metric.closedBall_subset_closedBall (by linarith [ha (j.elim 0 Prod.fst)]))) u.property⟩) ∧
      (∀ j : Option (ℕ × ℕ),
        ContDiffOn ℝ (K - 1 : ℕ) (b j) (ball 0 (a (j.elim 0 Prod.fst))) ∧
        (∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (a (j.elim 0 Prod.fst)),
          ∀ v w : EuclideanSpace ℝ (Fin n), b j u v w = b j u w v) ∧
        (∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (a (j.elim 0 Prod.fst)),
          ∀ v : EuclideanSpace ℝ (Fin n),
            (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ b j u v v ∧ b j u v v ≤ 2 * ‖v‖ ^ 2) ∧
        ∀ D : Set (EuclideanSpace ℝ (Fin n)), IsCompact D →
          D ⊆ ball 0 (a (j.elim 0 Prod.fst)) →
          Analysis.Calculus.MapConvergence.MapCPConvergenceOn D (K - 1)
            (fun i => pullbackMetricCoefficients (P (τ i)).metric (Φ j (τ i))) (b j)) ∧
      (∀ j d : Option (ℕ × ℕ),
        ContDiffOn ℝ K ((ψ j).trans (ψ d).symm) ((ψ j).trans (ψ d).symm).source ∧
        ∀ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S →
          S ⊆ ((ψ j).trans (ψ d).symm).source →
          Analysis.Calculus.MapConvergence.MapCPConvergenceOn S K (fun i u => (Φ d (τ i)).symm (Φ j (τ i) u))
            ((ψ j).trans (ψ d).symm) ∧
          ∃ s : ℝ, 0 < s ∧ s < a (d.elim 0 Prod.fst) / 16 ∧ ∀ᶠ i in atTop,
            S ⊆ ((Φ j (τ i)).trans (Φ d (τ i)).symm).source ∧
            MapsTo (fun u => (Φ d (τ i)).symm (Φ j (τ i) u)) S (closedBall 0 s)) ∧
      (∀ (j d : Option (ℕ × ℕ)) (u : EuclideanSpace ℝ (Fin n)),
        u ∈ ((ψ j).symm.symm.trans (ψ d).symm).source →
        b j u = (b d (((ψ j).symm.symm.trans (ψ d).symm) u)).bilinearComp
          (fderiv ℝ ((ψ j).symm.symm.trans (ψ d).symm) u)
          (fderiv ℝ ((ψ j).symm.symm.trans (ψ d).symm) u)) ∧
      (∀ j d : Option (ℕ × ℕ),
        ContDiffOn ℝ ((K - 1 + 1 : ℕ) : ℕ∞ω) ((ψ j).symm.symm.trans (ψ d).symm)
          ((ψ j).symm.symm.trans (ψ d).symm).source) ∧
      (letI := DifferentialGeometry.Topology.Manifold.chartedSpaceOfOpenCover
        (fun j => (ψ j).symm) hcover
       ∃ hM : IsManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) K X,
         letI := hM
         letI : IsManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 1 X :=
           IsManifold.of_le (n := (K : ℕ∞ω)) (by exact_mod_cast hK)
         ∃! G : ContMDiffRiemannianMetric 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) ((K - 1 : ℕ) : ℕ∞ω)
             (EuclideanSpace ℝ (Fin n))
             (TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) : X → Type _),
           (∀ j x, x ∈ (ψ j).symm.source → ∀ v w : EuclideanSpace ℝ (Fin n),
             G.inner x v w = b j ((ψ j).symm x)
               (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))
                 (ψ j).symm x v)
               (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))
                 (ψ j).symm x w)) ∧
           (letI : RiemannianBundle
               (TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) : X → Type _) :=
             ⟨G.toRiemannianMetric⟩
            IsRiemannianManifold 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) X)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let _ : NeZero (Module.finrank ℝ E) := ⟨by simpa [E] using (show n ≠ 0 by omega)⟩
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  dsimp only
  obtain ⟨a, C, ha, hC, hcharts⟩ :=
    exists_countable_pointed_limit_normal_charts_of_approximations.{u, w}
      n K hn hr hv A hA
  refine ⟨a, C, ha, hC, ?_⟩
  intro P hcomplete hconn
  let _ : ∀ i, TopologicalSpace (P i).M := fun i => (P i).topology
  let _ : ∀ i, ChartedSpace E (P i).M := fun i => (P i).charted
  let _ : ∀ i, IsManifold 𝓘(ℝ, E) ∞ (P i).M := fun i => (P i).smooth
  let _ : ∀ i, IsManifold 𝓘(ℝ, E) 1 (P i).M := fun i =>
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := (P i).M) (n := ∞) (by decide)
  let _ : ∀ i, SigmaCompactSpace (P i).M := fun i => (P i).sigmaCompact
  let _ : ∀ i, T2Space (P i).M := fun i => (P i).t2
  let _ : ∀ i, T2Space (TangentBundle 𝓘(ℝ, E) (P i).M) := fun i => (P i).t2TangentBundle
  let _ : ∀ i, RiemannianBundle (fun x : (P i).M => TangentSpace 𝓘(ℝ, E) x) :=
    fun i => (P i).riemBundle (I := 𝓘(ℝ, E))
  let _ : ∀ i, (x : (P i).M) → InnerProductSpace Real (TangentSpace 𝓘(ℝ, E) x) :=
    fun i => (P i).riemInner (I := 𝓘(ℝ, E))
  let _ : ∀ i, IsContinuousRiemannianBundle E
      (fun x : (P i).M => TangentSpace 𝓘(ℝ, E) x) :=
    fun i => (P i).riemBundle_cont (I := 𝓘(ℝ, E))
  let _ : ∀ i, EMetricSpace (P i).M := fun i => (P i).emetricSpace (I := 𝓘(ℝ, E))
  let _ : ∀ i, CompleteSpace (P i).M := fun i =>
    MetricComplete.complete (I := 𝓘(ℝ, E)) (P i) (hcomplete i)
  let _ : ∀ i, ConnectedSpace (P i).M := hconn
  let _ : ∀ i, MetricSpace (P i).M := fun i =>
    HopfRinow.riemMetricSpace (I := 𝓘(ℝ, E)) (M := (P i).M)
  intro Q hvol hcurv X _ _ hX p R ε F hR hε
  obtain ⟨q, z, Φ, σA, g, ψ, hq0, hbase, hσA, hsmall, hcover, hdata⟩ :=
    hcharts P hcomplete hconn Q hvol hcurv X p R ε F hR hε
  have hchart (j : Option (ℕ × ℕ)) := (hdata j).2.2.2.2.1
  have hmem (j : Option (ℕ × ℕ)) := (hdata j).2.2.2.2.2.2.2.2.2.1
  have hconvA (j : Option (ℕ × ℕ)) := (hdata j).2.2.2.2.2.2.2.2.2.2.1
  have hψs (j : Option (ℕ × ℕ)) := (hdata j).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hψt (j : Option (ℕ × ℕ)) := (hdata j).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hψ0 (j : Option (ℕ × ℕ)) := (hdata j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hψanti (j : Option (ℕ × ℕ)) := (hdata j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hψmap (j : Option (ℕ × ℕ)) := (hdata j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨σB, b, hσB, hb1, hb2, hb3, hb4, hman⟩ :=
    exists_limit_atlas_of_normal_chart_limits (E := E) (X := X) (ι := Option (ℕ × ℕ)) (Y := fun i => (P (σA i)).M) K hK p
      (fun i => (P (σA i)).basepoint) (fun i => F (σA i)) (hε.comp hσA.tendsto_atTop)
      (fun i => (P (σA i)).metric) (fun j => a (j.elim 0 Prod.fst))
      (fun j => C (j.elim 0 Prod.fst)) (fun j => ha (j.elim 0 Prod.fst))
      (fun j i => Φ j (σA i)) (fun j i => z j (σA i))
      (fun j i => (hchart j (σA i)).1) (fun j i => (hchart j (σA i)).2.2.1)
      (fun j i => (hchart j (σA i)).2.2.2.2.2.2.2.2.1)
      (fun j i => (hchart j (σA i)).2.2.2.2.2.2.2.2.2.1)
      (fun j i w hw => ((hchart j (σA i)).2.2.2.2.2.1 w hw).1)
      (fun j i w hw k hk => le_trans (le_add_of_nonneg_right (norm_nonneg _))
        (((hchart j (σA i)).2.2.2.2.2.1 w hw).2 k hk))
      g hmem hconvA ψ q hψs hψt hψ0 hcover hψanti hψmap
  refine ⟨q, z, Φ, fun i => σA (σB i), g, ψ, hcover, b, hq0, hbase, hσA.comp hσB, hsmall,
    fun j => ⟨(hdata j).1, (hdata j).2.1, (hdata j).2.2.1, (hdata j).2.2.2.1,
      (hdata j).2.2.2.2.1, (hdata j).2.2.2.2.2.1, (hdata j).2.2.2.2.2.2.1,
      (hdata j).2.2.2.2.2.2.2.1, (hdata j).2.2.2.2.2.2.2.2.1,
      hσB.tendsto_atTop.eventually ((hdata j).2.2.2.2.2.2.2.2.2.1),
      tendstoUniformly_comp_strictMono ((hdata j).2.2.2.2.2.2.2.2.2.2.1) hσB,
      (hdata j).2.2.2.2.2.2.2.2.2.2.2⟩, hb1, hb2, hb3, hb4, hman, ?_⟩
  exact DifferentialGeometry.Geometry.Metric.Convergence.exists_unique_metric_of_normal_chart_limits (E := E) (X := X) (ι := Option (ℕ × ℕ))
    (Y := fun i => (P (σA (σB i))).M) hX K p (fun i => (P (σA (σB i))).basepoint)
    (fun i => F (σA (σB i))) (hε.comp (hσA.comp hσB).tendsto_atTop)
    (fun i => (P (σA (σB i))).metric) (fun _ => ⟨fun _ _ => rfl⟩)
    (fun j => a (j.elim 0 Prod.fst)) (fun j => ha (j.elim 0 Prod.fst))
    (fun j i => Φ j (σA (σB i))) (fun j i => z j (σA (σB i)))
    (fun j i => (hchart j (σA (σB i))).1)
    (fun j i => (hchart j (σA (σB i))).2.2.1)
    (fun j i => (hchart j (σA (σB i))).2.2.2.2.2.2.2.2.1)
    (fun j i => (hchart j (σA (σB i))).2.2.2.2.2.2.2.2.2.1)
    (fun j i w hw v => (((hchart j (σA (σB i))).2.2.2.2.2.1 w hw).1 v).1)
    g (fun j => hσB.tendsto_atTop.eventually (hmem j))
    (fun j => tendstoUniformly_comp_strictMono (hconvA j) hσB) ψ hψs hcover hψmap b
    (fun j => (hb1 j).1) (fun j => (hb1 j).2.2.2) hb3 hb4

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit

