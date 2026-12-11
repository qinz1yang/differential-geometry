module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.AtZero
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.PathIntegral
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.Polarization
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.PathIntegral
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.CoefficientIntegral
public import DifferentialGeometry.Analysis.Integration.L2.Parametric.CoefficientFieldPairing
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.ConnectionLaplacian
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.PathIntegral
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.LowOrderPathIntegral
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [SigmaCompactSpace M] in
theorem lowerScaleZerothSecondOrderTerms_eq_raw_commutator_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) delta) :
    let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
      hdelta_lt hdelta hdelta_lt hdeltaZ
    let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
      hdelta_lt hdelta hdelta_lt hdeltaZ
    let R0 := Intrinsic.DeTurck.RHS.Decomposition.rhsDecomposition0Int (I := I) (M := M) g g_bg T
      hdelta_lt hdelta hdeltaZ
    let Q := fun U : SmoothCcTensor g 0 2 =>
      Intrinsic.DeTurck.Pairing.TopOrder.ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T U hdelta_lt
        hdelta hdeltaZ Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPermutations Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPairedPermutations Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps
    let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
    let B02 :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
        (oneMinusConnLapSmooth (I := I) g 0 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 P2
              (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T)) -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 P2
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 LT))
    let PairComm :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T) -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
    let RawComm :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 R0 T) + PairComm
    let TopComm :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 P2
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T)) -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 P2
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 LT)
    B02 =
      RawComm + TopComm +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T := by
  classical
  dsimp only
  rw [Intrinsic.DeTurck.RHS.Decomposition.low_order_path_integral_eq_decomposition_add_edge_pairing (I := I) (M := M) g g_bg T hTsymm
    hdelta_lt hdelta hdeltaZ]
  rw [oneMinusConn_add (I := I) (M := M) g 0 2]
  module
end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

end
