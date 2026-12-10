module

public import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Metric.UniformMetricTimeBounds
public import DifferentialGeometry.Geometry.Metric.DerivativeScaleENorm
public import DifferentialGeometry.Geometry.Curvature.Bounds.Tower

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def qSeq (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (ht : 0 < t) :
    ℕ → ℝ → SmoothRiemannianMetric I M :=
  fun _ τ => scaleMetric t⁻¹ (inv_pos.2 ht) (S.metric (t * τ))

omit [CompleteSpace E] in
theorem nablaRicReal_qSeq (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (h : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t) (q i : ℕ) (τ : ℝ) (x : M) :
    nablaRicReal (I := I) (qSeq S t ht) h q i τ x =
      nablaRicReal (I := I) (fun _ s => S.metric s) h q 0 (t * τ) x := by
  unfold nablaRicReal qSeq
  simp only [Bounds.ricCovTower_scaleMetric_left]

variable [I.Boundaryless] in
theorem qSeq_hasDerivAt {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (h : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t) (q i : ℕ)
    {τ : ℝ} (hτ : t * τ ∈ D.regular) (x : M) (v : Fin (q + 2) → TangentSpace I x) :
    HasDerivAt (fun τ' => Convergence.CovariantDerivative.metricCovDeriv (I := I) (qSeq S t ht i τ') h q x v)
      (((-2 : ℝ) • nablaRicReal (I := I) (qSeq S t ht) h q i τ x) v) τ := by
  have hF := reference_metric_interior_evolution S hS h q hτ x v
  have hc : HasDerivAt (fun τ' : ℝ => t * τ') t τ := by
    simpa using (hasDerivAt_id τ).const_mul t
  have hcomp := (hF.comp τ hc).const_mul t⁻¹
  have hfun : (fun τ' => Convergence.CovariantDerivative.metricCovDeriv (I := I) (qSeq S t ht i τ') h q x v) =
      fun τ' => t⁻¹ * (Convergence.CovariantDerivative.metricCovDeriv (I := I) (S.metric (t * τ')) h q x v) := by
    funext τ'
    simp only [qSeq, metricCovDeriv_scaleMetric_left]
    rfl
  rw [hfun, nablaRicReal_qSeq]
  refine HasDerivAt.congr_deriv hcomp ?_
  simp only [smul_apply, smul_eq_mul]
  field_simp

end DifferentialGeometry.RicciFlow.LongTime
