module

public import DifferentialGeometry.Geometry.Comparison.Jacobi.FrameBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Jacobi

open _root_.Bundle Set _root_.Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_uniform_intrinsicFrame_localDiffeomorph
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ p : M,
      (∀ y : M, riemannianEDist I p y < ENNReal.ofReal R →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
          (metricRm04At (I := I) g y)) ≤ K) →
      IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p) (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball 0 r,
        ¬ IsConjVec (I := I) g hEnorm p (normalFrame (I := I) g p z : E) := by
  obtain ⟨r, hr, hrR, hcontrol⟩ :=
    exists_uniform_intrinsicFrame_metric_bounds_and_localDiffeomorph (I := I) g hEnorm hR hK
  refine ⟨r, hr, hrR, ?_⟩
  intro p hRm
  exact ⟨(hcontrol p hRm).2.2.2, (hcontrol p hRm).2.1⟩

end DifferentialGeometry.Geometry.Comparison.Jacobi
