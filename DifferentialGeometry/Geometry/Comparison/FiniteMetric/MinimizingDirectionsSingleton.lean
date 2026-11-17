module

public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Metric
open scoped Manifold ContDiff ENNReal

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {r : ℕ∞}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M] in
theorem expMap_eq_of_mem_finiteMinimizingDirectionsTo_singleton
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    {z₀ x : M} {u : TangentSpace I x} (hu : u ∈ g.finiteMinimizingDirectionsTo {z₀} x) :
    g.inner x u u = 1 ∧ g.expMap (⟨x, dist z₀ x • (u : E)⟩ : TangentBundle I M) = z₀ := by
  obtain ⟨hu1, hend⟩ := hu
  rw [infDist_singleton, dist_comm] at hend
  exact ⟨hu1, hend⟩

end Bundle.ContMDiffRiemannianMetric
