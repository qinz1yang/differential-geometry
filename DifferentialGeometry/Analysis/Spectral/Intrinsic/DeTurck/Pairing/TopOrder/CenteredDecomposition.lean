module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Commutation.OperatorFieldApplication
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.Polarization
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.AtZero

@[expose] public section

noncomputable section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open Bundle Manifold Set
open scoped Manifold ContDiff RealInnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
      [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace Real E

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciDeTurckTopOrderBilinearPairingCoefficient_eq_six_term_sum
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) delta)
    (s : Real) :
    let gm := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
    let G := CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 U
    ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
        RHS.Decomposition.ricciDecompositionPermutations RHS.Decomposition.ricciDecompositionPairedPermutations RHS.Decomposition.lieDecompositionQ RHS.Decomposition.lieDecompositionEps s =
      (s / 2) •
        (topOrderPairingCoefficient (I := I) (M := M) g gm G (RHS.Decomposition.ricciDecompositionPermutations 1) +
          topOrderPairingCoefficient (I := I) (M := M) g gm G (RHS.Decomposition.ricciDecompositionPairedPermutations 1) -
          topOrderPairingCoefficient (I := I) (M := M) g gm G (RHS.Decomposition.ricciDecompositionPermutations 3) -
          topOrderPairingCoefficient (I := I) (M := M) g gm G (RHS.Decomposition.ricciDecompositionPairedPermutations 3) -
          topOrderPairingCoefficient (I := I) (M := M) g gm G (RHS.Decomposition.lieDecompositionQ 1) -
          topOrderPairingCoefficient (I := I) (M := M) g gm G
            ((RHS.Decomposition.lieDecompositionQ 1).trans (Equiv.swap (0 : Fin 4) 1))) := by
  classical
  have hB0 : RHS.Decomposition.ricciDecompositionPairedPermutations 0 = RHS.Decomposition.lieDecompositionQ 0 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  have hA0 : RHS.Decomposition.ricciDecompositionPermutations 0 =
      (RHS.Decomposition.lieDecompositionQ 0).trans (Equiv.swap (0 : Fin 4) 1) := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  have hA2 : RHS.Decomposition.ricciDecompositionPermutations 2 = RHS.Decomposition.lieDecompositionQ 2 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  have hB2 : RHS.Decomposition.ricciDecompositionPairedPermutations 2 =
      (RHS.Decomposition.lieDecompositionQ 2).trans (Equiv.swap (0 : Fin 4) 1) := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  simp only [ricciDeTurckTopOrderBilinearPairingCoefficient, ricciDeTurckTopOrderPairingCoefficientForJet, riemannTopOrderPairingCoefficient, Fin.sum_univ_three]
  rw [hB0, hA0, hA2, hB2]
  simp [RHS.Decomposition.lieDecompositionEps]
  module

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem ricciDeTurckTopOrderPairingCoefficientForJet_apply_eq_secondOrderDecomposition
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (G : SmoothCcTensor g 0 4) {delta : Real}
    (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) delta)
    (s : Real) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (ricciDeTurckTopOrderPairingCoefficientForJet (I := I) (M := M) g T G hdelta hdeltaZ
          RHS.Decomposition.ricciDecompositionPermutations RHS.Decomposition.ricciDecompositionPairedPermutations RHS.Decomposition.lieDecompositionQ RHS.Decomposition.lieDecompositionEps s) T =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
        (RHS.Decomposition.rhsDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ s) G := by
  simpa only [RHS.Decomposition.rhsDecomposition2, RHS.Decomposition.ricciDecomposition2, RHS.Decomposition.lieDecomposition2] using
    ricciDeTurckTopOrderPairingCoefficientForJet_apply (I := I) (M := M) g T G hdelta hdeltaZ
      RHS.Decomposition.ricciDecompositionPermutations RHS.Decomposition.ricciDecompositionPairedPermutations RHS.Decomposition.lieDecompositionQ RHS.Decomposition.lieDecompositionEps s

omit [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem ricciDeTurckTopOrderPairingCoefficientForJet_connLaplacian_identity
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) :
    ricciDeTurckTopOrderPairingCoefficientForJet (I := I) (M := M) g T
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 4
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 U))
        hdelta hdeltaZ qA qB q epsilon s =
      ricciDeTurckTopOrderPairingCoefficientForJet (I := I) (M := M) g T
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 U) +
          CovariantGradient.covGrad (I := I) (M := M) g 0 3
            (pointwiseTensorCurv (I := I) (M := M) g 2 U) +
          pointwiseTensorCurv (I := I) (M := M) g 3
            (CovariantGradient.covGrad (I := I) (M := M) g 0 2 U))
        hdelta hdeltaZ qA qB q epsilon s := by
  rw [rawConnLap_iteratedCovGrad_two_comm (I := I) (M := M) g 2 U]

omit [SigmaCompactSpace M] in
theorem deTurckMetricPrincipalDefect_cometricDoubleTrace_commutator
    (g₀ g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) :
    let Φd : SmoothCcTensor g₀ 4 2 :=
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g -
        Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g
    let K : SmoothCcTensor g₀ 2 2 :=
      metricPrincipalDefectCurvCoeff (I := I) g₀ g
    oneMinusConnLapSmooth (I := I) g₀ 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φd
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S)) -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φd
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
            (oneMinusConnLapSmooth (I := I) g₀ 0 2 S)) =
      oneMinusConnLapSmooth (I := I) g₀ 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 K S) -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 K
          (oneMinusConnLapSmooth (I := I) g₀ 0 2 S) := by
  dsimp only
  have hS :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g -
            Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
          (metricPrincipalDefectCurvCoeff (I := I) g₀ g)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 S) :=
    metricPrincipalDefect_curvature_contraction (I := I) (M := M) g₀ g S
  have hLS :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g -
            Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
            (oneMinusConnLapSmooth (I := I) g₀ 0 2 S)) =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
          (metricPrincipalDefectCurvCoeff (I := I) g₀ g)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
            (oneMinusConnLapSmooth (I := I) g₀ 0 2 S)) :=
    metricPrincipalDefect_curvature_contraction (I := I) (M := M) g₀ g
      (oneMinusConnLapSmooth (I := I) g₀ 0 2 S)
  rw [hS, hLS]
  simp only [CovariantGradient.iteratedCovGrad_zero]

omit [SigmaCompactSpace M] in
theorem ricciDeTurck_remainder_centered_operator_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) delta)
    (s : Real) (hs : s ∈ Set.Icc (0 : Real) 1) :
    let gs : SmoothRiemannianMetric I M :=
      metricPerturbationPathFromZero (I := I) (M := M) g T hdelta s
    let R0 : SmoothCcTensor g 2 2 :=
      RHS.Decomposition.rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ s
    let K0 : SmoothCcTensor g 2 2 := metricPrincipalDefectCurvCoeff (I := I) g g
    let Ks : SmoothCcTensor g 2 2 := metricPrincipalDefectCurvCoeff (I := I) g gs
    let E0 : SmoothCcTensor g 2 2 := backgroundZeroOrderCoefficient (I := I) (M := M) g g_bg +
      metricDependentZeroOrderCoefficient (I := I) (M := M) g gs g_bg
    let Ds : SmoothCcTensor g 0 2 → SmoothCcTensor g 0 2 := fun W =>
      deTurckPrincipalCometricTerm (I := I) (M := M) g gs W
    let LT : SmoothCcTensor g 0 2 := oneMinusConnLapSmooth (I := I) g 0 2 T
    let Q : SmoothCcTensor g 0 2 → SmoothCcTensor g 2 2 := fun U =>
      ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
        RHS.Decomposition.ricciDecompositionPermutations RHS.Decomposition.ricciDecompositionPairedPermutations RHS.Decomposition.lieDecompositionQ RHS.Decomposition.lieDecompositionEps s
    let Z : SmoothCcTensor g 0 2 := OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
    let Cross : SmoothCcTensor g 0 2 :=
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT
    let PairComm : SmoothCcTensor g 0 2 :=
      oneMinusConnLapSmooth (I := I) g 0 2 Z -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT + Z
    let C : SmoothCcTensor g 4 2 :=
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
    let J : SmoothCcTensor g 0 2 :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
        PairComm +
        (oneMinusConnLapSmooth (I := I) g 0 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
              (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T)) -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 LT)) - Z
    J =
      oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 E0 T) +
        (oneMinusConnLapSmooth (I := I) g 0 2 (Ds T) - Ds LT) -
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Ks - K0) LT - Cross := by
  classical
  intro gs R0 K0 Ks E0 Ds LT Q Z Cross PairComm C J
  let A0 : SmoothCcTensor g 2 2 := DeTurckCoefficients.RHS.LowCoefficient.ricciDeTurckRemainderZeroOrderCoefficient
    (I := I) (M := M) g g_bg T 0 hdelta hdeltaZ s
  have hQdiag :
      Z = OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
        (RHS.Decomposition.rhsDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ s)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) := by
    dsimp only [Z, Q]
    change OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (ricciDeTurckTopOrderPairingCoefficient (I := I) (M := M) g T hdelta hdeltaZ
          RHS.Decomposition.ricciDecompositionPermutations RHS.Decomposition.ricciDecompositionPairedPermutations RHS.Decomposition.lieDecompositionQ RHS.Decomposition.lieDecompositionEps s) T = _
    simpa only [RHS.Decomposition.rhsDecomposition2, RHS.Decomposition.ricciDecomposition2, RHS.Decomposition.lieDecomposition2] using
      ricciDeTurckTopOrderPairingCoefficient_apply (I := I) (M := M) g T hdelta hdeltaZ
        RHS.Decomposition.ricciDecompositionPermutations RHS.Decomposition.ricciDecompositionPairedPermutations RHS.Decomposition.lieDecompositionQ RHS.Decomposition.lieDecompositionEps s
  have hdecomposition :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 A0 T =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 R0 T + Z := by
    dsimp only [A0, R0]
    rw [hQdiag]
    exact RHS.Decomposition.rhsLow0_decomposition (I := I) (M := M) g g_bg T hTsymm
      hdelta_lt hdelta hdeltaZ hs
  have hlow : A0 + Ks = E0 := by
    have hmetric := metricComparisonEndomorphism_pairing_balance (I := I) (M := M) g T
      hdelta_lt hdelta hdeltaZ hs
    dsimp only [A0, Ks, E0, gs]
    rw [hmetric]
    simpa only [DeTurckCoefficients.RHS.LowCoefficient.ricciDeTurckRemainderZeroOrderCoefficient,
      Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0Coeff] using
        lowOrderZeroCoefficient_eq_background_add_metricDependent (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) g_bg
  have htop (W : SmoothCcTensor g 0 2) :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W) =
        Ds W + OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Ks - K0) W := by
    have hgs := principalCoefficientAction_decomposition (I := I) (M := M) g gs W
    have hg := principalCoefficientAction_decomposition (I := I) (M := M) g g W
    simp only [deTurckPrincipalCometricTerm,
      deTurckPrincipalCometricCoeff, sub_self, OperatorField.Basic.Spectral.operatorFieldApplication_zero_left, add_zero] at hg
    dsimp only [C, Ds, Ks, K0]
    change OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
        (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs -
          deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W) =
      deTurckPrincipalCometricTerm (I := I) (M := M) g gs W +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (metricPrincipalDefectCurvCoeff (I := I) g gs -
            metricPrincipalDefectCurvCoeff (I := I) g g) W
    rw [OperatorField.Basic.Spectral.operatorFieldApplication_sub_left, hgs, hg, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left]
    module
  have hlowApp := congrArg
    (fun F : SmoothCcTensor g 2 2 =>
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 F T) hlow
  simp only [OperatorField.Basic.Spectral.operatorFieldApplication_add_left] at hlowApp
  change OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 A0 T =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 R0 T + Z at hdecomposition
  change OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 A0 T +
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 Ks T =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 E0 T at hlowApp
  have hinside :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T + Z +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 E0 T + Ds T := by
    rw [htop T]
    simp only [OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left]
    rw [← hlowApp, hdecomposition]
    module
  dsimp only [J, PairComm]
  calc
    oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
        (oneMinusConnLapSmooth (I := I) g 0 2 Z -
            OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
            OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT + Z) +
        (oneMinusConnLapSmooth (I := I) g 0 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
              (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T)) -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 LT)) - Z =
      (oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
        oneMinusConnLapSmooth (I := I) g 0 2 Z +
        oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T))) -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 LT) - Cross := by
            dsimp only [Cross]
            module
    _ = oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T + Z +
            OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
              (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T)) -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 LT) - Cross := by
            rw [oneMinusConn_add (I := I) (M := M) g 0 2,
              oneMinusConn_add (I := I) (M := M) g 0 2]
    _ = oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 E0 T + Ds T) -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 LT) - Cross := by
            rw [hinside]
    _ = oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 E0 T + Ds T) -
        (Ds LT + OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Ks - K0) LT) -
        Cross := by
            rw [htop LT]
    _ = oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 E0 T) +
        (oneMinusConnLapSmooth (I := I) g 0 2 (Ds T) - Ds LT) -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Ks - K0) LT - Cross := by
            rw [oneMinusConn_add (I := I) (M := M) g 0 2]
            module

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder

end
