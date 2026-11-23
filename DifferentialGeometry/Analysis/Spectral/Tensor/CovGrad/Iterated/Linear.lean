module

public import DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Cm
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Defs

@[expose] public section

noncomputable section

open DifferentialGeometry.Analysis.Sobolev
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad_neg (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : Integral.L2.SmoothCcTensor g r s) :
    covGrad g r s (-w) = -covGrad g r s w := by
  rw [← neg_one_smul ℝ w, covGrad_smul, neg_one_smul]

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad_sub (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w₁ w₂ : Integral.L2.SmoothCcTensor g r s) :
    covGrad g r s (w₁ - w₂) = covGrad g r s w₁ - covGrad g r s w₂ := by
  rw [sub_eq_add_neg, covGrad_add, covGrad_neg, sub_eq_add_neg]

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem iteratedCovGrad_add (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (w₁ w₂ : Integral.L2.SmoothCcTensor g r s) :
    iteratedCovGrad g r s j (w₁ + w₂)
      = iteratedCovGrad g r s j w₁ + iteratedCovGrad g r s j w₂ := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih =>
    rw [iteratedCovGrad_succ, iteratedCovGrad_succ, iteratedCovGrad_succ, ih, covGrad_add]

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem iteratedCovGrad_smul (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (c : ℝ) (w : Integral.L2.SmoothCcTensor g r s) :
    iteratedCovGrad g r s j (c • w) = c • iteratedCovGrad g r s j w := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih =>
    rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih, covGrad_smul]

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem iteratedCovGrad_neg (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (w : Integral.L2.SmoothCcTensor g r s) :
    iteratedCovGrad g r s j (-w) = -iteratedCovGrad g r s j w := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih =>
    rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih, covGrad_neg]

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem iteratedCovGrad_sub (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (w₁ w₂ : Integral.L2.SmoothCcTensor g r s) :
    iteratedCovGrad g r s j (w₁ - w₂)
      = iteratedCovGrad g r s j w₁ - iteratedCovGrad g r s j w₂ := by
  rw [sub_eq_add_neg, iteratedCovGrad_add, iteratedCovGrad_neg, sub_eq_add_neg]

end Spectral
end Analysis
end DifferentialGeometry

end

section

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem exists_proportional_recCurvDiffOp
    (g : SmoothRiemannianMetric I M)
    (op : ∀ (p r : ℕ), SmoothCcTensor g 0 r → SmoothCcTensor g 0 (r + p))
    (kappa0 : ℕ → ℝ) (hkappa0_nn : ∀ r, 0 ≤ kappa0 r)
    (hbase0 : ∀ (r : ℕ) (W : SmoothCcTensor g 0 r) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 (r + 0) x ((op 0 r W).toSection x) ≤
        kappa0 r * riemannianFiberNormSq (I := I) (M := M) g 0 r x (W.toSection x))
    (kappaHigh : ℕ → ℕ → ℝ) (hkappaHigh_nn : ∀ p r, 0 ≤ kappaHigh p r)
    (hhigh : ∀ (p r : ℕ) (W : SmoothCcTensor g 0 r) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 (r + (p + 1)) x
          ((op (p + 1) r W).toSection x) ≤
        kappaHigh p r * ∑ q ∈ Finset.range (p + 2),
          riemannianFiberNormSq (I := I) (M := M) g 0 (r + q) x
            ((iteratedCovGrad g 0 r q W).toSection x)) :
    ∃ kappa : ℕ → ℕ → ℝ, (∀ p r, 0 ≤ kappa p r) ∧
      ∀ (p r : ℕ) (W : SmoothCcTensor g 0 r) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 (r + p) x ((op p r W).toSection x) ≤
          kappa p r * ∑ q ∈ Finset.range (p + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 (r + q) x
              ((iteratedCovGrad g 0 r q W).toSection x) := by
  classical
  refine ⟨fun p r => match p with | 0 => kappa0 r | (p' + 1) => kappaHigh p' r,
    fun p r => ?_, fun p r W x => ?_⟩
  · cases p with
    | zero => exact hkappa0_nn r
    | succ p' => exact hkappaHigh_nn p' r
  · cases p with
    | zero =>
        rw [show (fun p r => match p with
            | 0 => kappa0 r | (p' + 1) => kappaHigh p' r) 0 r = kappa0 r from rfl]
        rw [Finset.sum_range_one]
        exact hbase0 r W x
    | succ p' =>
        rw [show (fun p r => match p with
            | 0 => kappa0 r | (p'' + 1) => kappaHigh p'' r) (p' + 1) r = kappaHigh p' r from rfl]
        rw [show (p' + 1) + 1 = p' + 2 from rfl]
        exact hhigh p' r W x

end Spectral
end Analysis
end DifferentialGeometry

end
end
