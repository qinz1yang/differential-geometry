module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.PairTrace

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def pairTraceKernel (g₀ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 6 2 :=
  CurvatureCoefficientDifferenceJetTower.phiDtPair (I := I) (M := M) g₀

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
lemma phiDtPair_covGrad_zero (g₀ : SmoothRiemannianMetric I M) :
    covGrad (I := I) (M := M) g₀ 6 2 (pairTraceKernel (I := I) (M := M) g₀) = 0 := by
  unfold pairTraceKernel
  exact CurvatureCoefficientDifferenceJetTower.phiDtPair_covGrad_zero
    (I := I) (M := M) g₀

def pairTraceKernelSlotPerm : Equiv.Perm (Fin 6) :=
  CurvatureCoefficientDifferenceJetTower.pairTraceSlotPermutation

set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem mixedCoeff_backgroundDifference_eq_pairTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (pairTraceKernel (I := I) (M := M) g₀)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTraceKernelSlotPerm
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))) := by
  unfold pairTraceKernel pairTraceKernelSlotPerm
  exact CurvatureCoefficientDifferenceJetTower.mixedCoeff_backgroundDifference_eq_pairTrace
    (I := I) (M := M) g₀ g₁

end Spectral
end Analysis
end DifferentialGeometry
end
