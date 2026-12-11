module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic

public section

set_option autoImplicit false

noncomputable section

open Set Metric Bundle
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Metric.Scaling

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem rescaled_rankTwo_tests_at_scale
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {Y : Type*} [MetricSpace Y] {q : M} {y₀ : Y}
    {β c A R ε : ℝ}
    (F : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox q
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), y₀)) β)
    (ηc : M → EuclideanSpace ℝ (Fin 2))
    (htests : ∀ x ∈ ball q A, ∀ z ∈ ball q (c * R), c < dist x z →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x z) = z →
      ‖mvfderiv (I := I) ηc x (c • w) -
        (dist x z)⁻¹ • ((F.toFun z).fst - (F.toFun x).fst)‖ < ε)
    (hder : ∀ x ∈ ball q A,
      mvfderiv (I := I) (fun y => c • ηc y) x = c • mvfderiv (I := I) ηc x) :
    ∀ x ∈ ball q A, ∀ z ∈ ball q (c * R), c < dist x z →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x z) = z →
      ‖mvfderiv (I := I) (fun y => c • ηc y) x w -
        (dist x z)⁻¹ • ((F.toFun z).fst - (F.toFun x).fst)‖ < ε := by
  intro x hx z hz hxz w hw hgeo
  have hd := hder x hx
  have hmain := htests x hx z hz hxz w hw hgeo
  have harg : mvfderiv (I := I) (fun y => c • ηc y) x w =
      mvfderiv (I := I) ηc x (c • w) := by
    rw [hd, map_smul, smul_apply]
  simpa only [harg] using hmain

end DifferentialGeometry.Geometry.Metric.Scaling
