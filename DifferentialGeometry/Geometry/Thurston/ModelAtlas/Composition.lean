module

public import DifferentialGeometry.Geometry.Thurston.ModelAtlas
public import DifferentialGeometry.Geometry.Metric.ModelAtlas.Composition

@[expose] public section

namespace DifferentialGeometry.Geometry
open DifferentialGeometry
open scoped Manifold ContDiff
set_option autoImplicit false
noncomputable section
variable {E F G H H' H'' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {K : ModelWithCorners ℝ G H''}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]

protected theorem CompleteModelAtlas.trans [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J N}
    {k : SmoothRiemannianMetric K P} (hg : CompleteModelAtlas g h)
    (hh : ModelAtlas h k) : CompleteModelAtlas g k :=
  ⟨hg.1, hg.2.trans hh⟩

end
end DifferentialGeometry.Geometry
