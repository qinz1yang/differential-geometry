import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.PerOrderEnvelopes
import DifferentialGeometry.Analysis.Sobolev.OperatorField.Composition

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

noncomputable section

namespace DifferentialGeometry.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped ContDiff _root_.Manifold _root_.Topology BigOperators ENNReal
open MeasureTheory
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem operatorFieldComposition_hn_sup_bound (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (n : ℕ) (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) (A B : ℝ),
        0 ≤ A → 0 ≤ B →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g r c x
          (Φ.toSection x) ≤ A ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g p r x
          (W.toSection x) ≤ B ^ 2) →
        (∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g p c j
              (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) ≤
          C n * (B ^ 2 * ∑ j ∈ Finset.range (n + 1),
                ‖iteratedCovGrad (I := I) g r c j Φ‖ ^ 2 +
              A ^ 2 * ∑ j ∈ Finset.range (n + 1),
                ‖iteratedCovGrad (I := I) g p r j W‖ ^ 2) :=
  exists_sobolev_norm_comp_le_of_fiber_norm_le (I := I) (M := M) g p r c

theorem operatorFieldComposition_jet_mul (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (n : ℕ), Module.finrank ℝ E / 2 + 1 ≤ n →
        ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r),
          (∑ j ∈ Finset.range (n + 1),
              ‖iteratedCovGrad (I := I) g p c j
                (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) ≤
            C n * (∑ j ∈ Finset.range (n + 1),
                ‖iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) *
              ∑ j ∈ Finset.range (n + 1),
                ‖iteratedCovGrad (I := I) g p r j W‖ ^ 2 :=
  exists_sobolev_norm_comp_le (I := I) (M := M) g p r c

theorem operatorFieldComposition_hn_hn_to_hn_bound (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (n : ℕ), 2 ≤ n →
        ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) (A B : ℝ),
          0 ≤ A → 0 ≤ B →
          (∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
          (∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g p r j W‖ ^ 2) ≤ B ^ 2 →
          (∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g p c j
              (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) ≤ (C n * A * B) ^ 2 := by
  classical
  obtain ⟨K, hK, hKle⟩ := operatorFieldComposition_jet_mul (I := I) (M := M) g p r c
  refine ⟨fun n => Real.sqrt (K n), fun n => Real.sqrt_nonneg _, ?_⟩
  intro n hn Φ W A B hA hB hΦ hW
  have hgate : Module.finrank ℝ E / 2 + 1 ≤ n := by rw [hDim]; omega
  have hSΦ_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (n + 1),
      ‖iteratedCovGrad (I := I) g r c j Φ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : Real.sqrt (K n) ^ 2 = K n := Real.sq_sqrt (hK n)
  calc (∑ j ∈ Finset.range (n + 1),
          ‖iteratedCovGrad (I := I) g p c j
            (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2)
      ≤ K n * (∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) *
          ∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g p r j W‖ ^ 2 := hKle n hgate Φ W
    _ ≤ K n * A ^ 2 * B ^ 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hΦ (hK n)) hW
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (hK n) (sq_nonneg A))
    _ = (Real.sqrt (K n) * A * B) ^ 2 := by
        rw [mul_pow, mul_pow, hsq]

end DifferentialGeometry.RicciFlow.IntrinsicSpectral
