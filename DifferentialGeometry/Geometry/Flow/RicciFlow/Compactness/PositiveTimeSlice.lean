module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.UniformInjectivityRadius
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.BoundedGeometryCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.PositiveTimeNoncollapsing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.PositiveTimeUniform
public import DifferentialGeometry.Geometry.Metric.Comparison.CompactBilipschitz

public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

theorem positiveTimeSlice_canonical_compactness_hypotheses [ConnectedSpace M]
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (T B : ℝ) (hT : 0 < T) (hB : 0 < B)
    (τ : ℕ → ℝ) (hτ : ∀ n, T < τ n)
    (F : (n : ℕ) → FlowTo (I := I) (M := M) (gSeq n) (τ n))
    (hcurv : ∀ n t, t ∈ Icc 0 T → ∀ x : M,
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S
        ((F n).S.metric t) x 4
        (metricRm04 ((F n).S.metric t) x)) ≤ B)
    {d₀ v₀ : ℝ} (hv₀ : 0 < v₀)
    (hdiam : ∀ n x y, riemannianEDistOf (gSeq n) x y ≤ ENNReal.ofReal d₀)
    (hvol : ∀ n, ENNReal.ofReal v₀ ≤ riemannianVolumeMeasure I M (gSeq n) Set.univ)
    (p : M) :
    SeqMetricComplete (I := I) (pointedMetricSeq p fun n => (F n).S.metric (T / 2)) ∧
      (∀ i : ℕ,
        let _ : TopologicalSpace
            ((pointedMetricSeq p fun n => (F n).S.metric (T / 2)).obj i).M :=
          ((pointedMetricSeq p fun n => (F n).S.metric (T / 2)).obj i).topology
        ConnectedSpace ((pointedMetricSeq p fun n => (F n).S.metric (T / 2)).obj i).M) ∧
      Nonempty (Bounds.SeqBoundedGeometry (I := I)
        (pointedMetricSeq p fun n => (F n).S.metric (T / 2))) ∧
      Nonempty (Bounds.BaseInjBound (I := I)
        (pointedMetricSeq p fun n => (F n).S.metric (T / 2))) := by
  have hhalf : T / 2 ∈ Icc 0 T := ⟨by positivity, by linarith⟩
  have hhalf' : T / 2 ∈ Icc (T / 2) T := ⟨le_rfl, by linarith⟩
  refine ⟨⟨fun i => (RiemannianMetricComplete.of_compact (I := I)
      ((F i).S.metric (T / 2))).complete⟩, fun i => ‹ConnectedSpace M›, ?_, ?_⟩
  · obtain ⟨A, hA0, hA⟩ :=
      exists_uniform_positive_time_curvature_derivatives gSeq T B hT hB τ hτ F hcurv
    exact ⟨{ C := A
             nonneg := hA0
             bound := fun i k x => hA k i (T / 2) hhalf' x }⟩
  · let dstar : ℝ :=
      Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * B * (T / 2)) * (max d₀ 0 + 1)
    let vstar : ℝ := v₀ * Real.exp (-((Module.finrank ℝ E : ℝ) ^ 3 * B * (T / 2)))
    have hvstar : 0 < vstar := mul_pos hv₀ (Real.exp_pos _)
    obtain ⟨ι, hι, hinj⟩ :=
      Bounds.exists_uniform_hasInjRadiusAt_pointedMetricSeq (I := I) (M := M) (d := dstar) hB hvstar
    refine ⟨{ ρ := ι, pos := hι, bound := ?_ }⟩
    exact hinj p (fun n => (F n).S.metric (T / 2))
      (fun n x => hcurv n (T / 2) hhalf x)
      (fun n x y => riemannianEDistOf_le_of_flowTo (F n) (hτ n) hB
        (fun t ht z => hcurv n t ht z) (hdiam n) hhalf x y)
      (fun n => ofReal_le_volume_univ_of_flowTo (F n) (hτ n) hB
        (fun t ht z => hcurv n t ht z) (hvol n) hhalf)

theorem positiveTimeSlice_canonical_compactness_hypotheses_of_bilipschitz [ConnectedSpace M]
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (T B : ℝ) (hT : 0 < T) (hB : 0 < B)
    (τ : ℕ → ℝ) (hτ : ∀ n, T < τ n)
    (F : (n : ℕ) → FlowTo (I := I) (M := M) (gSeq n) (τ n))
    (hcurv : ∀ n t, t ∈ Icc 0 T → ∀ x : M,
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S
        ((F n).S.metric t) x 4
        (metricRm04 ((F n).S.metric t) x)) ≤ B)
    (gRef : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbil : ∀ n (x : M) (w : TangentSpace I x),
      (gSeq n).inner x w w ≤ Λ * gRef.inner x w w ∧ gRef.inner x w w ≤ Λ * (gSeq n).inner x w w)
    (p : M) :
    SeqMetricComplete (I := I) (pointedMetricSeq p fun n => (F n).S.metric (T / 2)) ∧
      (∀ i : ℕ,
        let _ : TopologicalSpace
            ((pointedMetricSeq p fun n => (F n).S.metric (T / 2)).obj i).M :=
          ((pointedMetricSeq p fun n => (F n).S.metric (T / 2)).obj i).topology
        ConnectedSpace ((pointedMetricSeq p fun n => (F n).S.metric (T / 2)).obj i).M) ∧
      Nonempty (Bounds.SeqBoundedGeometry (I := I)
        (pointedMetricSeq p fun n => (F n).S.metric (T / 2))) ∧
      Nonempty (Bounds.BaseInjBound (I := I)
        (pointedMetricSeq p fun n => (F n).S.metric (T / 2))) := by
  obtain ⟨d, v, hv, huni⟩ := exists_uniform_diam_volume_of_bilipschitz (I := I) gRef hΛ
  exact positiveTimeSlice_canonical_compactness_hypotheses gSeq T B hT hB τ hτ F hcurv hv
    (fun n => (huni (gSeq n) (hbil n)).1) (fun n => (huni (gSeq n) (hbil n)).2) p

theorem exists_canonical_metric_compactness_of_positiveTime_slices [ConnectedSpace M]
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (T B : ℝ) (hT : 0 < T) (hB : 0 < B)
    (τ : ℕ → ℝ) (hτ : ∀ n, T < τ n)
    (F : (n : ℕ) → FlowTo (I := I) (M := M) (gSeq n) (τ n))
    (hcurv : ∀ n t, t ∈ Icc 0 T → ∀ x : M,
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S
        ((F n).S.metric t) x 4
        (metricRm04 ((F n).S.metric t) x)) ≤ B)
    {d₀ v₀ : ℝ} (hv₀ : 0 < v₀)
    (hdiam : ∀ n x y, riemannianEDistOf (gSeq n) x y ≤ ENNReal.ofReal d₀)
    (hvol : ∀ n, ENNReal.ofReal v₀ ≤ riemannianVolumeMeasure I M (gSeq n) Set.univ)
    (p : M) :
    ∃ P : Convergence.MetricCompactLimit (I := I)
        (pointedMetricSeq p fun n => (F n).S.metric (T / 2)),
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (Convergence.MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (Convergence.MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  obtain ⟨hcomplete, hconnected, ⟨hgeom⟩, ⟨hinj⟩⟩ :=
    positiveTimeSlice_canonical_compactness_hypotheses gSeq T B hT hB τ hτ F hcurv hv₀
      hdiam hvol p
  exact exists_canonical_metric_compactness_of_boundedGeometry
    (pointedMetricSeq p fun n => (F n).S.metric (T / 2)) hcomplete hconnected hgeom hinj

end DifferentialGeometry.RicciFlow
