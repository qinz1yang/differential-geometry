module

public import DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Cm
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.SingleSlotFiberNorm
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Bilinear.Defs
public import DifferentialGeometry.Geometry.Connection.RicciIdentity.MixedComponents

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_zero)
open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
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

private local instance tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem covGrad_heq_congr (g : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ} (h : a = b)
    {Y : SmoothCcTensor g r a} {Z : SmoothCcTensor g r b} (hYZ : HEq Y Z) :
    HEq (covGrad g r a Y) (covGrad g r b Z) := by
  subst h
  rw [eq_of_heq hYZ]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem iteratedCovGrad_covGrad_comm_heq (g : SmoothRiemannianMetric I M) (r s m : ℕ)
    (X : SmoothCcTensor g r s) :
    HEq (iteratedCovGrad g r (s + 1) m (covGrad g r s X))
      (iteratedCovGrad g r s (m + 1) X) := by
  induction m with
  | zero =>
      rw [iteratedCovGrad_zero, iteratedCovGrad_succ, iteratedCovGrad_zero]
      exact HEq.rfl
  | succ k ih =>
      rw [iteratedCovGrad_succ (g := g) (r := r) (s := s + 1) (j := k) (covGrad g r s X)]
      rw [iteratedCovGrad_succ (g := g) (r := r) (s := s) (j := k + 1) X]
      exact covGrad_heq_congr g r (by omega : (s + 1) + k = s + (k + 1)) ih

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem norm_toSection_heq_congr (g : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ}
    (h : a = b) {Y : SmoothCcTensor g r a} {Z : SmoothCcTensor g r b} (hYZ : HEq Y Z) (x : M) :
    ‖Y.toSection x‖ = ‖Z.toSection x‖ := by
  subst h
  rw [eq_of_heq hYZ]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem norm_toSection_iteratedCovGrad_covGrad_comm (g : SmoothRiemannianMetric I M)
    (r s m : ℕ) (X : SmoothCcTensor g r s) (x : M) :
    ‖(iteratedCovGrad g r (s + 1) m (covGrad g r s X)).toSection x‖ =
      ‖(iteratedCovGrad g r s (m + 1) X).toSection x‖ :=
  norm_toSection_heq_congr g r (by omega : (s + 1) + m = s + (m + 1))
    (iteratedCovGrad_covGrad_comm_heq (g := g) (r := r) (s := s) (m := m) X) x

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem norm_toSection_iteratedCovGrad_castRankCc (g : SmoothRiemannianMetric I M) (r : ℕ)
    {a b : ℕ} (h : a = b) (Y : SmoothCcTensor g r a) (j : ℕ) (x : M) :
    ‖(iteratedCovGrad g r b j (castRankCc g r h Y)).toSection x‖ =
      ‖(iteratedCovGrad g r a j Y).toSection x‖ := by
  cases h
  rfl

namespace ParallelTensorProduct

variable {g : SmoothRiemannianMetric I M} {r₁ s₁ r₂ s₂ r₀ s₀ : ℕ}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem eq_zero_of_riemannianFiberNormSq_eq_zero (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (x : M) (z : DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I x)
    (hz : riemannianFiberNormSq (I := I) (M := M) g r s x z = 0) : z = 0 := by
  let : Bundle.RiemannianBundle (fun b : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
  have hnorm_sq : ‖z‖ ^ 2 = 0 :=
    (riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g r s x z).symm.trans hz
  have hnorm : ‖z‖ = 0 := by nlinarith [norm_nonneg z, hnorm_sq]
  exact norm_eq_zero.mp hnorm

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem prod_zero_left (Φ : ParallelTensorProduct g r₁ s₁ r₂ s₂ r₀ s₀) {a b : ℕ}
    (T : SmoothCcTensor g r₂ (s₂ + b)) :
    Φ.prod (0 : SmoothCcTensor g r₁ (s₁ + a)) T = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  have hle := Φ.riemannianFiberNormSq_prod_le (0 : SmoothCcTensor g r₁ (s₁ + a)) T x
  have hzero : ((0 : SmoothCcTensor g r₁ (s₁ + a)).toSection x) = 0 := by
    rw [SmoothCcTensor.toSection_zero, ContMDiffSection.coe_zero]; rfl
  rw [hzero, riemannianFiberNormSq_zero, mul_zero, zero_mul] at hle
  have hval : (Φ.prod (0 : SmoothCcTensor g r₁ (s₁ + a)) T).toSection x = 0 :=
    eq_zero_of_riemannianFiberNormSq_eq_zero (I := I) g r₀ (s₀ + a + b) x _
      (le_antisymm hle (riemannianFiberNormSq_nonneg (I := I) (M := M) g r₀ (s₀ + a + b) x _))
  rw [show ((0 : SmoothCcTensor g r₀ (s₀ + a + b)).toSection x) = 0 from by
    rw [SmoothCcTensor.toSection_zero, ContMDiffSection.coe_zero]; rfl]
  exact hval

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem prod_zero_right (Φ : ParallelTensorProduct g r₁ s₁ r₂ s₂ r₀ s₀) {a b : ℕ}
    (S : SmoothCcTensor g r₁ (s₁ + a)) :
    Φ.prod S (0 : SmoothCcTensor g r₂ (s₂ + b)) = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  have hle := Φ.riemannianFiberNormSq_prod_le S (0 : SmoothCcTensor g r₂ (s₂ + b)) x
  have hzero : ((0 : SmoothCcTensor g r₂ (s₂ + b)).toSection x) = 0 := by
    rw [SmoothCcTensor.toSection_zero, ContMDiffSection.coe_zero]; rfl
  rw [hzero, riemannianFiberNormSq_zero, mul_zero] at hle
  have hval : (Φ.prod S (0 : SmoothCcTensor g r₂ (s₂ + b))).toSection x = 0 :=
    eq_zero_of_riemannianFiberNormSq_eq_zero (I := I) g r₀ (s₀ + a + b) x _
      (le_antisymm hle (riemannianFiberNormSq_nonneg (I := I) (M := M) g r₀ (s₀ + a + b) x _))
  rw [show ((0 : SmoothCcTensor g r₀ (s₀ + a + b)).toSection x) = 0 from by
    rw [SmoothCcTensor.toSection_zero, ContMDiffSection.coe_zero]; rfl]
  exact hval

end ParallelTensorProduct

end Spectral
end Analysis
end DifferentialGeometry

end
