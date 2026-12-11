module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Curvature.ContractionLeibnizGrid

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

theorem exists_riemannianFiberNormSq_iteratedCovGrad_curvatureContraction_kappaGrid_le
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    {X Y : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    ∃ kappa : ℕ → ℕ → ℝ, (∀ p r, 0 ≤ kappa p r) ∧
      ∀ (Z : SmoothCcTensor g 0 s) (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + j) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 s j
              (CurvatureOperator.Bounds.Uniform.curvatureContraction (I := I) (M := M) g s Z hX hY)).toSection
              x) ≤
          (4 : ℝ) ^ j * Calculus.CovariantDerivative.BilinearLeibniz.gridWindowSum kappa 0 s j *
            ∑ q ∈ Finset.range (j + 1),
              riemannianFiberNormSq (I := I) (M := M) g 0 (s + q) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 s q Z).toSection x) :=
  exists_riemannianFiberNormSq_iteratedCovGrad_curvatureContraction_kappaGrid_le_of_construction
    (I := I) (M := M) g hX hY s

theorem exists_riemannianFiberNormSq_iteratedCovGrad_curvatureContraction_grid_le
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    {X Y : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (Z : SmoothCcTensor g 0 s) (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + j) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 s j
              (CurvatureOperator.Bounds.Uniform.curvatureContraction (I := I) (M := M) g s Z hX hY)).toSection
              x) ≤
          C j * ∑ q ∈ Finset.range (j + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + q) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 s q Z).toSection x) := by
  obtain ⟨kappa, hkappa_nn, hbound⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_curvatureContraction_kappaGrid_le
      (I := I) (M := M) g s hX hY
  refine ⟨fun j => (4 : ℝ) ^ j * Calculus.CovariantDerivative.BilinearLeibniz.gridWindowSum kappa 0 s j,
    fun j => mul_nonneg (by positivity) (Calculus.CovariantDerivative.gridWindowSum_nonneg hkappa_nn 0 s j), fun Z j x => ?_⟩
  exact hbound Z j x

theorem curvatureContraction_grid_const_nonneg
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    {X Y : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) (j : ℕ) :
    0 ≤ (exists_riemannianFiberNormSq_iteratedCovGrad_curvatureContraction_grid_le
        (I := I) (M := M) g s hX hY).choose j :=
  (exists_riemannianFiberNormSq_iteratedCovGrad_curvatureContraction_grid_le
    (I := I) (M := M) g s hX hY).choose_spec.1 j

theorem riemannianFiberNormSq_curvatureContraction_le
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    {X Y : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (Z : SmoothCcTensor g 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        ((CurvatureOperator.Bounds.Uniform.curvatureContraction (I := I) (M := M) g s Z hX hY).toSection x) ≤
      (exists_riemannianFiberNormSq_iteratedCovGrad_curvatureContraction_grid_le
          (I := I) (M := M) g s hX hY).choose 0 *
        riemannianFiberNormSq (I := I) (M := M) g 0 s x (Z.toSection x) := by
  have hgrid :=
    (exists_riemannianFiberNormSq_iteratedCovGrad_curvatureContraction_grid_le
      (I := I) (M := M) g s hX hY).choose_spec.2 Z 0 x
  rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] at hgrid
  rw [Finset.sum_range_one, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] at hgrid
  exact hgrid

end Spectral
end Analysis
end DifferentialGeometry

end
