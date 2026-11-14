module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.ContinuousOn
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.CovDerivPointwise
public import DifferentialGeometry.Geometry.Connection.CovariantDerivativeSupport
public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Defs

@[expose] public section

open DifferentialGeometry.TensorMetric
  (tensorInnerPointwise_zero_left)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma tensorCovDerivPointwiseInner_eq_zero_off_tsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) {x : M} (hx : x ∉ tsupport S.toFun) :
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T x = 0 := by
  unfold tensorCovDerivPointwiseInner
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hSi : tensorCovDerivAt (I := I) (M := M) g r s S x
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) = 0 :=
    tensorCovDerivAt_eq_zero_off_tsupport (I := I) (M := M) g r s S
      hx ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
  rw [hSi, TensorRSSpace.toModel_zero, tensorInnerPointwise_zero_left]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem tensorCovDerivPointwiseInner_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    HasCompactSupport
      (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T) := by
  refine IsCompact.of_isClosed_subset S.hasCompactSupport (isClosed_tsupport _) ?_
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hx_notsupp
  exact hx (tensorCovDerivPointwiseInner_eq_zero_off_tsupport
    (I := I) (M := M) g r s S T hx_notsupp)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem tensorCovDerivPointwiseInner_tsupport_subset_left
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    tsupport (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T) ⊆
      tsupport S.toFun := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hx_notsupp
  exact hx (tensorCovDerivPointwiseInner_eq_zero_off_tsupport
    (I := I) (M := M) g r s S T hx_notsupp)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem tensorCovDerivPointwiseInner_tsupport_subset_right
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    tsupport (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T) ⊆
      tsupport T.toFun := by
  have hswap : tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T =
      tensorCovDerivPointwiseInner (I := I) (M := M) g r s T S := by
    funext x
    exact tensorCovDerivPointwiseInner_symm (I := I) (M := M) g r s S T x
  rw [hswap]
  exact tensorCovDerivPointwiseInner_tsupport_subset_left
    (I := I) (M := M) g r s T S

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
