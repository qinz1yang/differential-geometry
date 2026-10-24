import Mathlib.Geometry.Manifold.BumpFunction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.BumpFunction

noncomputable section
open Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

theorem exists_coordinate_bump (φ : OpenPartialHomeomorph M E)
    (hφ : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source) (a : E) (R : ℝ) (hR : 0 < R)
    (hball : closedBall a R ⊆ φ.target) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧
      support χ = φ.symm '' ball a R ∧
      (∀ x ∈ φ.symm '' ball a R, 0 < χ x) ∧
      tsupport χ ⊆ φ.symm '' closedBall a R ∧
      IsCompact (φ.symm '' closedBall a R) ∧
      φ.symm '' closedBall a R ⊆ φ.source :=
  exists_contMDiff_bump_support_eq_chart_ball φ hφ a R hR hball

end DifferentialGeometry.Topology.Manifold
