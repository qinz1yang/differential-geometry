module

public import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Precompactness

public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Metric.Convergence



open scoped Manifold ContDiff _root_.Topology


variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [IsManifold I 2 M] in
theorem exists_uniform_iteratedFDeriv_chartGram_le
    {ι : Type*} (gRef : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (α : M) {K : Set M} (hK : IsCompact K)
    (hKsrc : K ⊆ (extChartAt I α).source)
    (r : ℕ) (B : Real)
    (hbdd : ∀ k : ι, ∀ q : ℕ, q ≤ r →
      Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOn (I := I) K q (gSeq k) gRef B) :
    ∃ C, 0 ≤ C ∧ ∀ k : ι, ∀ y ∈ K,
      ∀ i j : Fin (Module.finrank Real E),
        ‖iteratedFDeriv Real r (Coordinates.chartGramOnE (I := I) (gSeq k) α i j)
          (extChartAt I α y)‖ ≤ C := by
  have hKchart : K ⊆ (chartAt H α).source := by
    intro y hy
    have hy' : y ∈ (extChartAt I α).source := hKsrc hy
    simpa only [extChartAt_source] using hy'
  exact Compactness.chartGram_of_orders (I := I) gRef gSeq α hK hKchart r B
    (fun k q hq y hy => hbdd k q hq y hy)



end DifferentialGeometry.Geometry.Metric.Convergence

end
