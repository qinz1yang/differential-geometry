module

public import Mathlib.Geometry.Manifold.Metrizable
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Geometry.Thurston.Atlas
public import DifferentialGeometry.Topology.MetricSpace.Complete

public section

noncomputable section
open Bundle Manifold DifferentialGeometry Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [LocallyCompactSpace M]
  [Nonempty M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem homogeneousMetric_complete (g : SmoothRiemannianMetric I M)
    (hg : HomogeneousMetric g) : RiemannianMetricComplete g := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M)
    (n := ∞) (by norm_num)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  refine ⟨?_⟩
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let o : M := Classical.choice inferInstance
  apply DifferentialGeometry.completeSpace_of_transitiveIsometries o
  intro x
  obtain ⟨f, hfo, hf⟩ := hg o x
  have hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g f = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro p v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    exact hf p v w
  refine ⟨{ toEquiv := f.toEquiv, isometry_toFun := ?_ }, hfo⟩
  intro p q
  change riemannianEDistOf g (f p) (f q) = riemannianEDistOf g p q
  rw [← riemannianEDistOf_pullbackMetricCross g f, hmetric]

end DifferentialGeometry.Geometry
