module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.SobolevBounds

public section

open MeasureTheory Set Filter Topology Bundle Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Embedding
namespace CovariantDerivative
namespace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem exists_covariantDerivative_pointwise_bound_of_jet_bounds
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : Module.finrank ℝ E / 2 ≤ a) {R₀ : ℝ} :
    ∃ Λ₁ : ℝ, 0 ≤ Λ₁ ∧
      ∀ (T : SmoothCcTensor g₀ 0 2),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R₀) →
        ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) ≤ Λ₁ ^ 2 := by
  classical
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g₀ 0 (2 + 1)
  set w : ℕ := Module.finrank ℝ E / 2 + 2 with hw
  refine ⟨Real.sqrt (C ^ 2 * (w : ℝ) * R₀ ^ 2), Real.sqrt_nonneg _, ?_⟩
  intro T hjet x
  rw [Real.sq_sqrt (by positivity)]
  refine le_trans (hC (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T) x) ?_
  have hterm : ∀ j ∈ Finset.range w,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + 1) j
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T)‖ ^ 2 ≤ R₀ ^ 2 := by
    intro j hj
    rw [DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs
      (I := I) (M := M) g₀ (r := 0) 2 1 j T]
    have hjw : j < w := Finset.mem_range.mp hj
    have hle : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (1 + j) T‖ ≤ R₀ :=
      hjet (1 + j) (by rw [hw] at hjw; omega)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsum : (∑ j ∈ Finset.range w,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + 1) j
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T)‖ ^ 2) ≤ (w : ℝ) * R₀ ^ 2 := by
    calc
      (∑ j ∈ Finset.range w,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + 1) j
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T)‖ ^ 2)
          ≤ ∑ _j ∈ Finset.range w, R₀ ^ 2 := Finset.sum_le_sum hterm
      _ = (w : ℝ) * R₀ ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    C ^ 2 * ∑ j ∈ Finset.range w,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + 1) j
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T)‖ ^ 2
        ≤ C ^ 2 * ((w : ℝ) * R₀ ^ 2) := mul_le_mul_of_nonneg_left hsum (sq_nonneg C)
    _ = C ^ 2 * (w : ℝ) * R₀ ^ 2 := by ring

end Pointwise
end CovariantDerivative
end Embedding
end Sobolev
end Analysis
end DifferentialGeometry
