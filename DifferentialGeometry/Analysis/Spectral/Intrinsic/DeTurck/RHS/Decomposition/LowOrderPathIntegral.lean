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
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

public section

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
omit [SigmaCompactSpace M] in
theorem low_order_path_integral_eq_decomposition_add_edge_pairing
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
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (DeTurckCoefficients.RHS.ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
          hdelta_lt hdelta hdelta_lt hdeltaZ) T =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (rhsDecomposition0Int (I := I) (M := M) g g_bg T
            hdelta_lt hdelta hdeltaZ) T +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (Pairing.TopOrder.ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T T hdelta_lt
            hdelta hdeltaZ ricciDecompositionPermutations ricciDecompositionPairedPermutations
              lieDecompositionQ lieDecompositionEps) T := by
  classical
  let S : Set Real := metricPerturbationPathDomain (δ := delta) (δ' := delta)
  have hS : IsOpen S := metricPerturbationPathDomain_isOpen
  have hSI : Set.uIcc (0 : Real) 1 ⊆ S := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt
  let A : Real → SmoothCcTensor g 2 2 := fun s =>
    ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g g_bg T 0 hdelta hdeltaZ s
  let R : Real → SmoothCcTensor g 2 2 :=
    rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ
  let Q : Real → SmoothCcTensor g 2 2 :=
    Pairing.TopOrder.ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T T hdelta hdeltaZ
      ricciDecompositionPermutations ricciDecompositionPairedPermutations lieDecompositionQ lieDecompositionEps
  have hA : RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 2 A
      (δ := delta) (δ' := delta) := by
    simpa only [A] using ricciDeTurckRemainderZeroOrderCoefficient_path_joint (I := I) (M := M)
      g g_bg T 0 hdelta hdeltaZ
  have hR : RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 2 R
      (δ := delta) (δ' := delta) := by
    simpa only [R] using rhsDecomposition0_joint (I := I) (M := M)
      g g_bg T hdelta hdeltaZ
  have hQ : RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 2 Q
      (δ := delta) (δ' := delta) := by
    rw [RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness]
    exact Pairing.TopOrder.ricciDeTurckTopOrderPairingCoefficient_joint_contDiff (I := I) (M := M)
      g T T hdelta hdeltaZ ricciDecompositionPermutations ricciDecompositionPairedPermutations
        lieDecompositionQ lieDecompositionEps
  have hcA : ∀ x : M, ContinuousOn (fun t : Real =>
      TensorRSSpace.toModel ((A t).toSection x)) S := fun x =>
    jointContMDiff_toModel_continuous_slice (I := I) g 2 2 A S hA x
  have hcR : ∀ x : M, ContinuousOn (fun t : Real =>
      TensorRSSpace.toModel ((R t).toSection x)) S := fun x =>
    jointContMDiff_toModel_continuous_slice (I := I) g 2 2 R S hR x
  have hcQ : ∀ x : M, ContinuousOn (fun t : Real =>
      TensorRSSpace.toModel ((Q t).toSection x)) S := fun x =>
    jointContMDiff_toModel_continuous_slice (I := I) g 2 2 Q S hQ x
  have hPiA :
      DeTurckCoefficients.RHS.ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
          hdelta_lt hdelta hdelta_lt hdeltaZ =
        pathIntegralCoeffField (I := I) (M := M) g 2 2
          A S hS hSI hA := rfl
  have hPiR :
      rhsDecomposition0Int (I := I) (M := M) g g_bg T
          hdelta_lt hdelta hdeltaZ =
        pathIntegralCoeffField (I := I) (M := M) g 2 2
          R S hS hSI hR := rfl
  have hPiQ :
      Pairing.TopOrder.ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T T hdelta_lt
          hdelta hdeltaZ ricciDecompositionPermutations ricciDecompositionPairedPermutations
            lieDecompositionQ lieDecompositionEps =
        pathIntegralCoeffField (I := I) (M := M) g 2 2
          Q S hS hSI hQ := rfl
  apply Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  rw [unitModel_add_app, hPiA, hPiR, hPiQ]
  rw [pathIntegralCoeffField_operatorFieldApplication_eq
      (I := I) (M := M) g 2 2 A T S hS hSI hA hcA x v,
    pathIntegralCoeffField_operatorFieldApplication_eq
      (I := I) (M := M) g 2 2 R T S hS hSI hR hcR x v,
    pathIntegralCoeffField_operatorFieldApplication_eq
      (I := I) (M := M) g 2 2 Q T S hS hSI hQ hcQ x v]
  have hIR : IntervalIntegrable (fun s : Real =>
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (R s) T) x v)
      volume 0 1 :=
    coeffApp_integrable (I := I) (M := M) g 2 2 R T S hSI hcR x v
  have hIQ : IntervalIntegrable (fun s : Real =>
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q s) T) x v)
      volume 0 1 :=
    coeffApp_integrable (I := I) (M := M) g 2 2 Q T S hSI hcQ x v
  rw [← intervalIntegral.integral_add hIR hIQ]
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  have hsI : s ∈ Set.Icc (0 : Real) 1 := by
    simpa only [Set.uIcc_of_le zero_le_one] using hs
  have hdiag :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q s) T =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
          (rhsDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ s)
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) := by
    change OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (ricciDeTurckTopOrderPairingCoefficient (I := I) (M := M) g T hdelta hdeltaZ
          ricciDecompositionPermutations ricciDecompositionPairedPermutations lieDecompositionQ lieDecompositionEps s) T = _
    simpa only [rhsDecomposition2, ricciDecomposition2, lieDecomposition2] using
      ricciDeTurckTopOrderPairingCoefficient_apply (I := I) (M := M) g T hdelta hdeltaZ
        ricciDecompositionPermutations ricciDecompositionPairedPermutations lieDecompositionQ lieDecompositionEps s
  have hpoint :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (A s) T =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (R s) T +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q s) T := by
    rw [hdiag]
    have hcoeff :
        ricciDeTurckRemainderZeroOrderCoefficient
            (I := I) (M := M) g g_bg T 0 hdelta hdeltaZ s =
          DeTurckCoefficients.RHS.LowCoefficient.ricciDeTurckRemainderZeroOrderCoefficient
            (I := I) (M := M) g g_bg T 0 hdelta hdeltaZ s := by
      with_unfolding_all rfl
    dsimp only [A, R]
    rw [hcoeff]
    exact rhsLow0_decomposition (I := I) (M := M)
      g g_bg T hTsymm hdelta_lt hdelta hdeltaZ hsI
  simpa only [unitModel_add_app] using congrArg
    (fun W => Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 W x v) hpoint

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition
