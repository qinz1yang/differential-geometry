import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DuhamelWindow
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ShorterMetricTimeBounds

set_option autoImplicit false

noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def qSeq {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (ht : 0 < t) :
    ℕ → ℝ → SmoothRiemannianMetric I M :=
  fun _ τ => scaleMetric t⁻¹ (inv_pos.2 ht) (S.base.metric (t * τ))

omit [CompleteSpace E] in
theorem ricCovTower_scaleMetric_left (c : ℝ) (hc : 0 < c) (g h : SmoothRiemannianMetric I M)
    (s : ℕ) :
    ricCovTower (I := I) (scaleMetric c hc g) h s = ricCovTower (I := I) g h s := by
  unfold ricCovTower
  simp only [lcConn_scaleMetric]

theorem ricCovTower_scaleMetric_right (c : ℝ) (hc : 0 < c) (g h : SmoothRiemannianMetric I M)
    (s : ℕ) :
    ricCovTower (I := I) g (scaleMetric c hc h) s = ricCovTower (I := I) g h s := by
  unfold ricCovTower
  exact DifferentialGeometry.Geometry.Tensor.iterCov_scaleMetric h c hc 2 _ s

omit [CompleteSpace E] in
theorem nablaRicReal_qSeq {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (h : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t) (q i : ℕ) (τ : ℝ) (x : M) :
    nablaRicReal (I := I) (qSeq S t ht) h q i τ x =
      nablaRicReal (I := I) (fun _ s => S.base.metric s) h q 0 (t * τ) x := by
  unfold nablaRicReal qSeq
  simp only [ricCovTower_scaleMetric_left]

variable [I.Boundaryless] in
theorem qSeq_hasDerivAt {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (h : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t) (q i : ℕ)
    {τ : ℝ} (hτ : t * τ ∈ D.regular) (x : M) (v : Fin (q + 2) → TangentSpace I x) :
    HasDerivAt (fun τ' => metricCovDeriv (I := I) (qSeq S t ht i τ') h q x v)
      (((-2 : ℝ) • nablaRicReal (I := I) (qSeq S t ht) h q i τ x) v) τ := by
  have hF := reference_metric_interior_evolution S hS h q hτ x v
  have hc : HasDerivAt (fun τ' : ℝ => t * τ') t τ := by
    simpa using (hasDerivAt_id τ).const_mul t
  have hcomp := (hF.comp τ hc).const_mul t⁻¹
  have hfun : (fun τ' => metricCovDeriv (I := I) (qSeq S t ht i τ') h q x v) =
      fun τ' => t⁻¹ * (metricCovDeriv (I := I) (S.base.metric (t * τ')) h q x v) := by
    funext τ'
    simp only [qSeq, metricCovDeriv_scaleMetric_left]
    rfl
  rw [hfun, nablaRicReal_qSeq]
  refine HasDerivAt.congr_deriv hcomp ?_
  simp only [smul_apply, smul_eq_mul]
  field_simp

end DifferentialGeometry.RicciFlow.LongTime
