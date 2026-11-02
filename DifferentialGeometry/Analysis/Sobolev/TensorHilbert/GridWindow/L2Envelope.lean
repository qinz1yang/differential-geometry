import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Envelope
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricSlotCoefficient

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem exists_l2JetWindow_of_pointwise_gridWindow (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (r c i : ℕ) (V : SmoothCcTensor g₀ r c) (C : ℝ), 0 ≤ C →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
            ((iteratedCovGrad (I := I) g₀ r c i V).toSection x) ≤
          C * Combinatorics.antidiagonalTupleGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2)) →
        ‖iteratedCovGrad (I := I) g₀ r c i V‖ ^ 2 ≤
          (C * ∑ k ∈ Finset.range (i + 2), K k) *
            (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨K, hK_nn, hK⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha hR
  refine ⟨K, hK_nn, ?_⟩
  intro P hPball r c i V C hC hpoint
  let F : ℕ → M → ℝ := fun k x =>
    Combinatorics.antidiagonalTupleGrid
      (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) k
  have hF_each : ∀ k, MeasureTheory.Integrable (F k)
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    fun k => (hK P hPball k).1
  have hF_int : MeasureTheory.Integrable
      (fun x => C * ∑ k ∈ Finset.range (i + 2), F k x)
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (MeasureTheory.integrable_finsetSum _
      (fun k _ => hF_each k)).const_mul C
  have hpoint' : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
        ((iteratedCovGrad (I := I) g₀ r c i V).toSection x) ≤
      C * ∑ k ∈ Finset.range (i + 2), F k x := by
    intro x
    exact hpoint x
  have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ r (c + i)
    (iteratedCovGrad (I := I) g₀ r c i V)
    (fun x => C * ∑ k ∈ Finset.range (i + 2), F k x)
    hF_int hpoint'
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun k _ => hF_each k)]
  have hsum_le : ∑ k ∈ Finset.range (i + 2),
        (∫ x, F k x ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
      (∑ k ∈ Finset.range (i + 2), K k) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun k hk => ?_)
    refine le_trans (hK P hPball k).2 ?_
    refine mul_le_mul_of_nonneg_left ?_ (hK_nn k)
    have hsub : ∑ j ∈ Finset.range (k + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
        ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
      rw [Finset.mem_range] at hk
      omega
    exact add_le_add (le_refl (1 : ℝ)) hsub
  exact le_trans (mul_le_mul_of_nonneg_left hsum_le hC)
    (le_of_eq (mul_assoc _ _ _).symm)

end Sobolev
end Analysis
end DifferentialGeometry

end
