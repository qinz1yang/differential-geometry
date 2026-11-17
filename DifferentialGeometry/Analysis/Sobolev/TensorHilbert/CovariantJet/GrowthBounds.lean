module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.Marked

@[expose] public section

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def HasCovariantJetGrowthBound (g : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g 0 2) {r c : ℕ} (X : SmoothCcTensor g r c)
    (u : ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ (i : ℕ) (x : M),
    riemannianFiberNormSq (I := I) (M := M) g r (c + i) x
        ((iteratedCovGrad (I := I) g r c i X).toSection x) ≤
      K i * Combinatorics.markGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g P x) u i

omit [BoundarylessManifold I M] in
theorem iteratedCovGrad_norm_sq_le_of_jetGrowthBound (g : SmoothRiemannianMetric I M) :
    ∃ K0 : ℕ → ℝ, (∀ n, 0 ≤ K0 n) ∧
      ∀ (P : SmoothCcTensor g 0 2) {Λ₀ Λ₁ : ℝ}, 0 ≤ Λ₀ → Λ₀ ≤ 1 → 0 ≤ Λ₁ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 (2 + 1) x
          ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x) ≤ Λ₁ ^ 2) →
        ∀ {r c : ℕ} (X : SmoothCcTensor g r c) {K : ℕ → ℝ}, (∀ i, 0 ≤ K i) →
          HasCovariantJetGrowthBound (I := I) (M := M) g P X 2 K →
          ∀ n : ℕ,
            ‖iteratedCovGrad (I := I) g r c n X‖ ^ 2 ≤
              K n * (K0 n * (1 + Λ₁ ^ 2)) *
                (1 + ∑ j ∈ Finset.range (n + 2),
                  ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) := by
  exact markedGridWindow_jet_bound (I := I) (M := M) g

end DifferentialGeometry.Analysis.Sobolev
