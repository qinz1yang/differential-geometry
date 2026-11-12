module

public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Defs

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology Metric DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

section NormedSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local instance Cm.tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ Tensor0SBundle.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (Tensor0SBundle.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

noncomputable def iteratedCovGrad
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∀ j : ℕ, SmoothCcTensor g r s → SmoothCcTensor g r (s + j)
  | 0 => fun T => T
  | (j + 1) => fun T =>
      covGrad (I := I) (M := M) g r (s + j)
        (iteratedCovGrad g r s j T)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] lemma iteratedCovGrad_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    iteratedCovGrad g r s 0 T = T := rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] lemma iteratedCovGrad_succ
    (g : SmoothRiemannianMetric I M) (r s j : ℕ) (T : SmoothCcTensor g r s) :
    iteratedCovGrad g r s (j + 1) T =
      covGrad (I := I) (M := M) g r (s + j)
        (iteratedCovGrad g r s j T) := rfl

end NormedSpaceModel

end DifferentialGeometry.Analysis.Sobolev

end
