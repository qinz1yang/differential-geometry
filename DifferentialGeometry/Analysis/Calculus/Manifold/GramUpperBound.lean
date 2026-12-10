module

public import DifferentialGeometry.Analysis.Matrix.UniformQuadraticForm
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerLowerBound
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields

public section


noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Calculus.Manifold



open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem exists_chartGramMatrix_quadForm_upper_bound_on_pouTsupport
    [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : M}, b ∈ tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              g.inner b (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)
                       (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) * ξ i * ξ j) ≤
            C * (∑ i : Fin (Module.finrank ℝ E), (ξ i)^2) := by
  classical
  obtain ⟨C, hC, hbound⟩ :=
    Matrix.exists_quadraticForm_upper_bound_on_compact
      (X := M) (n := Fin (Module.finrank ℝ E)) (pouTsupport_isCompact (I := I) (M := M) α)
      (fun b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b)
      (fun i j =>
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_entry_contMDiffOn
          (I := I) g α i j).continuousOn.mono
            (pouTsupport_subset_baseSet (I := I) (M := M) α))
  exact ⟨C, hC, fun hb ξ => hbound _ hb ξ⟩



end DifferentialGeometry.Analysis.Calculus.Manifold

end
