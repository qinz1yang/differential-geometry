module

public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold _root_.Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry

open DifferentialGeometry
open DifferentialGeometry.Geometry.Coordinates.Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contMDiffOn_chartGram_inner (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2
        (chartBasisVecFiber (I := I) x₀ i p.2) (chartBasisVecFiber (I := I) x₀ j p.2))
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
  hgram x₀ i j

end DifferentialGeometry.Geometry
