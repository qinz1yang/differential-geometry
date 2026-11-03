module

public import DifferentialGeometry.Geometry.Thurston.Transport

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]

theorem GeometricStructure.pullback_spec [I.Boundaryless] (G : GeometricStructure J N)
    (f : M ≃ₘ⟮I, J⟯ N) :
    (G.pullback f).model = G.model ∧
      (G.pullback f).metric = Diffeomorph.pullbackMetricCross G.metric f ∧
      RiemannianMetricComplete (G.pullback f).metric ∧
      ((G.pullback f).model = .hyperbolic →
        Integral.Measure.riemannianVolumeMeasure I M (G.pullback f).metric Set.univ < ⊤) :=
  ⟨rfl, rfl, (G.pullback f).complete, (G.pullback f).hyperbolic_finite_volume⟩

end DifferentialGeometry.Geometry
