module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Geometry.TensorField.Algebra.Contraction

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [CompactSpace M]
  [I.Boundaryless] [SigmaCompactSpace M] in
noncomputable def modelRankCast {m n : ℕ} (h : m = n) :
    Tensor0SBundle.Tensor0SModel m ℝ E →L[ℝ] Tensor0SBundle.Tensor0SModel n ℝ E :=
  (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
    (finCongr h)).toContinuousLinearEquiv.toContinuousLinearMap

noncomputable def cometricLmodel (g₀ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SBundle.Tensor0SModel 1 ℝ E →L[ℝ] E :=
  (inverseMetricSharpFib (I := I) g₀ x).comp
    (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (𝕜 := ℝ) (I := I) 1
      x).symm.toContinuousLinearMap

noncomputable def modelDoubleTrace (s : ℕ) (L : Tensor0SBundle.Tensor0SModel 1 ℝ E →L[ℝ] E) :
    Tensor0SBundle.Tensor0SModel (s + 2) ℝ E →L[ℝ] Tensor0SBundle.Tensor0SModel s ℝ E :=
  ∑ k : Fin (Module.finrank ℝ E),
    (Tensor0SBundle.modelInteriorProduct (𝕜 := ℝ) (E := E) s ((Module.finBasis ℝ E) k)).comp
      (Tensor0SBundle.modelInteriorProduct (𝕜 := ℝ) (E := E) (s + 1)
        (L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis k))))

noncomputable def ricciCometricDoubleTraceFib (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (x : M) :
    Tensor0SBundle.Tensor0SSpace (4 + a) I x →L[ℝ] Tensor0SBundle.Tensor0SSpace (2 + a) I x :=
  (-2 : ℝ) •
    (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) (2 + a)
      x).symm.toContinuousLinearMap.comp
      ((modelDoubleTrace (E := E) (2 + a) (cometricLmodel (I := I) g₀ x)).comp
        ((modelRankCast (E := E) (by omega : (4 + a) = (2 + a) + 2)).comp
          (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) (4 + a)
            x).toContinuousLinearMap))

noncomputable def raiseSlot0ModelL (s : ℕ) (L : Tensor0SBundle.Tensor0SModel 1 ℝ E →L[ℝ] E) :
    Tensor0SBundle.Tensor0SModel (s + 2) ℝ E →L[ℝ] Tensor0SBundle.TensorRSModel 1 (s + 1) ℝ E :=
  ContinuousLinearMap.flip
    ((Tensor0SBundle.modelInteriorBilinear ℝ E (s + 1)).comp L)

noncomputable def cometricRaiseSlot0Fib (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M) :
    Tensor0SBundle.Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SBundle.TensorRSSpace 1 (s + 1) I x :=
  (Tensor0SBundle.tensorRSSpaceContinuousLinearEquiv (I := I) 1 (s + 1)
    x).symm.toContinuousLinearMap.comp
    ((raiseSlot0ModelL (E := E) s (cometricLmodel (I := I) g₀ x)).comp
      (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) (s + 2) x).toContinuousLinearMap)

noncomputable def cometricDoubleTraceFib (g₀ : SmoothRiemannianMetric I M) (p : ℕ) (x : M) :
    Tensor0SBundle.Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SBundle.Tensor0SSpace p I x :=
  (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) p x).symm.toContinuousLinearMap.comp
    ((modelDoubleTrace (E := E) p (cometricLmodel (I := I) g₀ x)).comp
      ((modelRankCast (E := E) (rfl : (p + 2) = p + 2)).comp
        (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) (p + 2)
          x).toContinuousLinearMap))

end DeTurck
end Spectral
end Analysis
end DifferentialGeometry
