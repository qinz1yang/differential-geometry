module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.FiberOperators
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.CometricTraceFrame
public import DifferentialGeometry.Geometry.Operator.Tensor.CoefficientReindexing
public import DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Sobolev (cometricDoubleTraceSmoothCcTensor)
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace (cometricDoubleTraceFib)
open DifferentialGeometry.Geometry.Operator.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE_traceOperator : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZero_traceStep_fiber (g₀ g₁ : SmoothRiemannianMetric I M) (p : ℕ)
    (σ : Equiv.Perm (Fin (p + 2))) (x : M) :
    (show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ (p + 2) p
        (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ p) σ).toSection x) =
    lieCorrectionZeroTraceStep (I := I) g₁ p σ x := by
  apply ContinuousLinearMap.ext
  intro D
  rw [show ((show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ (p + 2) p
        (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ p) σ).toSection x) D) =
      reindexCoefficientInputSlotsFiber (I := I) (p + 2) p σ x
        (show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
          (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ p).toSection x) D from rfl]
  rw [reindexCoefficientInputSlotsFiber_apply (I := I) (p + 2) p σ x _ D]
  rw [show ((show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
      (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ p).toSection x)
      (Tensor0SSpace.ofModel (ContinuousMultilinearMap.domDomCongr σ
        (Tensor0SSpace.toModel D)))) =
      cometricDoubleTraceFib (I := I) g₁ p x
        (Tensor0SSpace.ofModel (ContinuousMultilinearMap.domDomCongr σ
          (Tensor0SSpace.toModel D))) from rfl]
  rw [lieCorrectionZeroTraceStep, ContinuousLinearMap.comp_apply]
  congr 1

@[expose]
noncomputable def lieCorrectionZeroTr (g₀ g₁ : SmoothRiemannianMetric I M) (p : ℕ)
    (σ : Equiv.Perm (Fin (p + 2))) : SmoothCcTensor g₀ (p + 2) p :=
  reindexCoefficientInputSlots (I := I) (M := M) g₀ (p + 2) p (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ p) σ

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZeroTr_fiber_apply (g₀ g₁ : SmoothRiemannianMetric I M) (p : ℕ)
    (σ : Equiv.Perm (Fin (p + 2))) (x : M) (D : Tensor0SSpace (p + 2) I x) :
    (show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
      (lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ p σ).toSection x) D =
    lieCorrectionZeroTraceStep (I := I) g₁ p σ x D := by
  exact congrFun (congrArg DFunLike.coe
    (lieCorrectionZero_traceStep_fiber (I := I) (M := M) g₀ g₁ p σ x)) D

end DifferentialGeometry.Analysis.Spectral
