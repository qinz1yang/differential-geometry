module

public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

namespace DifferentialGeometry.Geometry.Metric

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem riemannianMetricComplete_of_isMetricNorm
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) :
    RiemannianMetricComplete (I := I) g := by
  let m : PseudoEMetricSpace M := inferInstance
  have hmcomplete : @CompleteSpace M m.toUniformSpace := inferInstance
  have hdist (x y : M) :
      riemannianEDistOf (I := I) g x y = @edist M m.toEDist x y :=
    (riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm x y).trans
      (IsRiemannianManifold.out (I := I) x y).symm
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  refine ⟨?_⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let hEM : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : EMetricSpace M := hEM
  change @CompleteSpace M hEM.toPseudoEMetricSpace.toUniformSpace
  have heq : hEM.toPseudoEMetricSpace = m := by
    apply PseudoEMetricSpace.ext
    ext x y
    change riemannianEDistOf (I := I) g x y = @edist M m.toEDist x y
    exact hdist x y
  rw [heq]
  exact hmcomplete

end DifferentialGeometry.Geometry.Metric

end
