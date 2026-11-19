module

public import DifferentialGeometry.Geometry.Curvature.Family.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialMetricDerivative
public import DifferentialGeometry.Geometry.Metric.Family.EndpointDerivative

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

theorem solutionOn_of_closed_gram
    {a b : ℝ} (hab : a < b) (g : ℝ → SmoothRiemannianMetric I M)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (Icc a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hRF : ∀ t ∈ Ioo a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (g t) x v w) t) :
    IsSolutionOn
      ({ base := { metric := g } } :
        SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a b hab)) := by
  apply solutionOn_of_joint hab g
  · intro x₀ i j
    exact (hgram x₀ i j).mono (Set.prod_mono_left Ico_subset_Icc_self)
  · intro t ht x v w
    rcases eq_or_lt_of_le ht.1 with heq | hlt
    · subst t
      exact hasDerivWithinAt_metric_inner_right_of_chartGram_of_hasDerivAt_Ioo hab g hgram hRF x v w
    · exact (hRF t ⟨hlt, ht.2⟩ x v w).hasDerivWithinAt

end DifferentialGeometry.RicciFlow

end
