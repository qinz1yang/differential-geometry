module

public import DifferentialGeometry.Geometry.Geodesic.Flow.ChartPhase

@[expose] public section

noncomputable section
open Set Filter Bundle Manifold
open scoped Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem contDiffOn_geodesicSpray (g : SmoothRiemannianMetric I M) (x₀ : M) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × (E × E) => chartPhaseVF (I := I) g x₀ p.2)
      (Set.univ ×ˢ ((interior (extChartAt I x₀).target) ×ˢ (Set.univ : Set E))) := by
  exact (chartPhaseVF_contDiffOn (I := I) g x₀).comp contDiffOn_snd
    (by rintro ⟨t, z⟩ ⟨-, hz⟩; exact hz)

end Geodesic
end Riemannian
end Geometry
end DifferentialGeometry
