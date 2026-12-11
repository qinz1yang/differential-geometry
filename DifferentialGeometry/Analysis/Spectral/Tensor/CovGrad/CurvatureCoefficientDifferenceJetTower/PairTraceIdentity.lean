module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.PairTrace

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


def pairTraceKernel (g₀ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 6 2 :=
  Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.phiDtPair (I := I) (M := M) g₀

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
lemma phiDtPair_covGrad_zero (g₀ : SmoothRiemannianMetric I M) :
    covGrad (I := I) (M := M) g₀ 6 2 (pairTraceKernel (I := I) (M := M) g₀) = 0 := by
  unfold pairTraceKernel
  exact Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.phiDtPair_covGrad_zero
    (I := I) (M := M) g₀

def pairTraceKernelSlotPerm : Equiv.Perm (Fin 6) :=
  TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation

set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem mixedCoeff_backgroundDifference_eq_pairTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁ -
        Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ =
      (2 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (pairTraceKernel (I := I) (M := M) g₀)
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTraceKernelSlotPerm
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))) := by
  unfold pairTraceKernel pairTraceKernelSlotPerm
  exact Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.mixedCoeff_backgroundDifference_eq_pairTrace
    (I := I) (M := M) g₀ g₁

end Spectral
end Analysis
end DifferentialGeometry
end
