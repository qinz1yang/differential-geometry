module

public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_zero)
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance tensorRSRiemannianNormedAddCommGroup_localDefs
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

def castRankCc (g : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ} (h : a = b)
    (Y : SmoothCcTensor g r a) : SmoothCcTensor g r b :=
  h ▸ Y

structure ParallelTensorProduct (g : SmoothRiemannianMetric I M) (r₁ s₁ r₂ s₂ r₀ s₀ : ℕ) where
  prod : ∀ {a b : ℕ}, SmoothCcTensor g r₁ (s₁ + a) → SmoothCcTensor g r₂ (s₂ + b) →
    SmoothCcTensor g r₀ (s₀ + a + b)
  opNorm : ℝ
  opNorm_nonneg : 0 ≤ opNorm
  riemannianFiberNormSq_prod_le : ∀ {a b : ℕ} (S : SmoothCcTensor g r₁ (s₁ + a)) (T : SmoothCcTensor g r₂ (s₂ + b))
    (x : M),
    riemannianFiberNormSq (I := I) (M := M) g r₀ (s₀ + a + b) x ((prod S T).toSection x) ≤
      opNorm * riemannianFiberNormSq (I := I) (M := M) g r₁ (s₁ + a) x (S.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g r₂ (s₂ + b) x (T.toSection x)
  covGrad_prod : ∀ {a b : ℕ} (S : SmoothCcTensor g r₁ (s₁ + a)) (T : SmoothCcTensor g r₂ (s₂ + b)),
    covGrad g r₀ (s₀ + a + b) (prod S T) =
      castRankCc g r₀ (by omega : s₀ + (a + 1) + b = s₀ + a + b + 1)
          (prod (a := a + 1) (b := b) (covGrad g r₁ (s₁ + a) S) T) +
        prod (a := a) (b := b + 1) S (covGrad g r₂ (s₂ + b) T)

end Spectral
end Analysis
end DifferentialGeometry

end
