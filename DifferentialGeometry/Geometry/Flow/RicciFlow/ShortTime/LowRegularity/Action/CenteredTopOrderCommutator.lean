module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Commutation.OperatorFieldApplication
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff RealInnerProductSpace BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Action

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
      [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace Real E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem centered_commutator_finish
    {g : SmoothRiemannianMetric I M}
    (J LA LB BH CH BC BG P20 P11L P11R Cross : SmoothCcTensor g 0 2)
    (hJ : J = LA + LB - CH - Cross)
    (hLtop : LB = BH - BG - P20 - P11L - P11R)
    (hsub : BC = BH - CH) :
    J = LA + BC - BG - P20 - P11L - P11R - Cross := by
  rw [hJ, hLtop, hsub]
  module

omit [SigmaCompactSpace M] in
theorem ricciDeTurck_remainder_centered_commutator_decomposition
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
      Intrinsic.DeTurck.RHS.Decomposition.rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ s
    let K0 : SmoothCcTensor g 2 2 := metricPrincipalDefectCurvCoeff (I := I) g g
    let LT : SmoothCcTensor g 0 2 := oneMinusConnLapSmooth (I := I) g 0 2 T
    let HT : SmoothCcTensor g 0 4 := iteratedCovGrad (I := I) g 0 2 2 T
    let HLT : SmoothCcTensor g 0 4 := iteratedCovGrad (I := I) g 0 2 2 LT
    let Q : SmoothCcTensor g 0 2 → SmoothCcTensor g 2 2 := fun U =>
      Intrinsic.DeTurck.Pairing.TopOrder.ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
        Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPermutations Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPairedPermutations Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps s
    let Z : SmoothCcTensor g 0 2 :=
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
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
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HT) -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HLT) - Z
    let A : SmoothCcTensor g 2 2 :=
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand
          (I := I) (M := M) g g_bg T hdelta hdeltaZ s + K0
    let B : SmoothCcTensor g 4 2 :=
      Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ s + C +
        (-2 * s : Real) • DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
          (I := I) (M := M) g gs T
    let G : SmoothCcTensor g 0 4 :=
      covGrad (I := I) (M := M) g 0 3
          (pointwiseTensorCurv (I := I) (M := M) g 2 T) +
        pointwiseTensorCurv (I := I) (M := M) g 3
          (covGrad (I := I) (M := M) g 0 2 T)
    let Tr : SmoothCcTensor g 4 2 :=
      DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g 2
    let P20 : SmoothCcTensor g 0 2 :=
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 Tr
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 4
          (covGrad (I := I) (M := M) g 4 3
            (covGrad (I := I) (M := M) g 4 2 B)) HT)
    let P11L : SmoothCcTensor g 0 2 :=
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 Tr
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 5 4
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 3
            (covGrad (I := I) (M := M) g 4 2 B))
          (covGrad (I := I) (M := M) g 0 4 HT))
    let P11R : SmoothCcTensor g 0 2 :=
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 Tr
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 5 4
          (covGrad (I := I) (M := M) g 5 3
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 2 B))
          (covGrad (I := I) (M := M) g 0 4 HT))
    J =
      oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 A T) +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 (B - C) HLT -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B G -
        P20 - P11L - P11R - Cross := by
  classical
  let gs : SmoothRiemannianMetric I M :=
    metricPerturbationPathFromZero (I := I) (M := M) g T hdelta s
  let R0 : SmoothCcTensor g 2 2 :=
    Intrinsic.DeTurck.RHS.Decomposition.rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ s
  let K0 : SmoothCcTensor g 2 2 := metricPrincipalDefectCurvCoeff (I := I) g g
  let LT : SmoothCcTensor g 0 2 := oneMinusConnLapSmooth (I := I) g 0 2 T
  let HT : SmoothCcTensor g 0 4 := iteratedCovGrad (I := I) g 0 2 2 T
  let HLT : SmoothCcTensor g 0 4 := iteratedCovGrad (I := I) g 0 2 2 LT
  let Q : SmoothCcTensor g 0 2 → SmoothCcTensor g 2 2 := fun U =>
    Intrinsic.DeTurck.Pairing.TopOrder.ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
      Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPermutations Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPairedPermutations Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps s
  let Z : SmoothCcTensor g 0 2 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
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
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HT) -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HLT) - Z
  let A : SmoothCcTensor g 2 2 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand
        (I := I) (M := M) g g_bg T hdelta hdeltaZ s + K0
  let B : SmoothCcTensor g 4 2 :=
    Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ s + C +
      (-2 * s : Real) • DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
        (I := I) (M := M) g gs T
  let G : SmoothCcTensor g 0 4 :=
    covGrad (I := I) (M := M) g 0 3
        (pointwiseTensorCurv (I := I) (M := M) g 2 T) +
      pointwiseTensorCurv (I := I) (M := M) g 3
        (covGrad (I := I) (M := M) g 0 2 T)
  let Tr : SmoothCcTensor g 4 2 :=
    DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g 2
  let P20 : SmoothCcTensor g 0 2 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 4
        (covGrad (I := I) (M := M) g 4 3
          (covGrad (I := I) (M := M) g 4 2 B)) HT)
  let P11L : SmoothCcTensor g 0 2 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 5 4
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 3
          (covGrad (I := I) (M := M) g 4 2 B))
        (covGrad (I := I) (M := M) g 0 4 HT))
  let P11R : SmoothCcTensor g 0 2 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 5 4
        (covGrad (I := I) (M := M) g 5 3
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 2 B))
        (covGrad (I := I) (M := M) g 0 4 HT))
  have hself :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 R0 T =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand
              (I := I) (M := M) g g_bg T hdelta hdeltaZ s) T +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient
              (I := I) (M := M) g T hdelta hdeltaZ s) HT := by
    dsimp only [R0, HT]
    exact DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.self_remainder_decomposition
      (I := I) (M := M) g g_bg T hTsymm
        hdelta_lt hdelta hdeltaZ hs
  have hQ :
      Z = OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
        (Intrinsic.DeTurck.RHS.Decomposition.rhsDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ s) HT := by
    dsimp only [Z, Q, HT]
    rw [Intrinsic.DeTurck.Pairing.TopOrder.ricciDeTurckTopOrderBilinearPairingCoefficient_eq_coefficientForJet]
    simpa only [Intrinsic.DeTurck.RHS.Decomposition.rhsDecomposition2, Intrinsic.DeTurck.RHS.Decomposition.ricciDecomposition2, Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2] using
      Intrinsic.DeTurck.Pairing.TopOrder.ricciDeTurckTopOrderPairingCoefficientForJet_apply (I := I) (M := M) g T
        (iteratedCovGrad (I := I) g 0 2 2 T) hdelta hdeltaZ
          Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPermutations Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPairedPermutations Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps s
  have hB :
      Intrinsic.DeTurck.RHS.Decomposition.rhsDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ s +
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient
            (I := I) (M := M) g T hdelta hdeltaZ s + C = B := by
    have hmetric := metricComparisonEndomorphism_pairing_balance (I := I) (M := M) g T
      hdelta_lt hdelta hdeltaZ hs
    have hkernel := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.topKernel_eq
      (I := I) (M := M) g T hdelta hdeltaZ s
    dsimp only [B, C, gs]
    rw [hmetric]
    dsimp only at hkernel
    rw [← hkernel]
    simp only [Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop]
    module
  have hBapp := congrArg
    (fun F : SmoothCcTensor g 4 2 =>
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 F HT) hB
  simp only [OperatorField.Basic.Spectral.operatorFieldApplication_add_left] at hBapp
  have hinside :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T + Z +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HT =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 A T +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B HT := by
    dsimp only [A]
    simp only [OperatorField.Basic.Spectral.operatorFieldApplication_add_left]
    have hself' :
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 R0 T =
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
                g g_bg T hdelta hdeltaZ s) T +
            OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M)
                g T hdelta hdeltaZ s) HT := hself
    rw [hself', hQ]
    rw [← hBapp]
    module
  have hJ :
      J =
        oneMinusConnLapSmooth (I := I) g 0 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 A T) +
          oneMinusConnLapSmooth (I := I) g 0 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B HT) -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HLT - Cross := by
    dsimp only [J, PairComm]
    calc
      oneMinusConnLapSmooth (I := I) g 0 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
          (oneMinusConnLapSmooth (I := I) g 0 2 Z -
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT + Z) +
          (oneMinusConnLapSmooth (I := I) g 0 2
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HT) -
            OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HLT) - Z =
        (oneMinusConnLapSmooth (I := I) g 0 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
          oneMinusConnLapSmooth (I := I) g 0 2 Z +
          oneMinusConnLapSmooth (I := I) g 0 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HT)) -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HLT - Cross := by
            dsimp only [Cross]
            module
      _ = oneMinusConnLapSmooth (I := I) g 0 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T + Z +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HT) -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HLT - Cross := by
            rw [oneMinusConn_add (I := I) (M := M) g 0 2,
              oneMinusConn_add (I := I) (M := M) g 0 2]
      _ = oneMinusConnLapSmooth (I := I) g 0 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 A T +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B HT) -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HLT - Cross := by
            rw [hinside]
      _ = oneMinusConnLapSmooth (I := I) g 0 2
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 A T) +
            oneMinusConnLapSmooth (I := I) g 0 2
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B HT) -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HLT - Cross := by
            rw [oneMinusConn_add (I := I) (M := M) g 0 2]
  have hHLT :
      HLT = HT - iteratedCovGrad (I := I) g 0 2 2
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T) := by
    dsimp only [HLT, HT, LT, oneMinusConnLapSmooth]
    rw [iteratedCovGrad_sub]
  have hprod := rawTensorConnLap_operatorFieldApplication_comm_of_rank
    (I := I) (M := M) g 4 2 B HT
  have harg := rawConnLap_iteratedCovGrad_two_comm
    (I := I) (M := M) g 2 T
  have hLtop :
      oneMinusConnLapSmooth (I := I) g 0 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B HT) =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B HLT -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B G -
          P20 - P11L - P11R := by
    dsimp only [oneMinusConnLapSmooth]
    rw [hprod, harg]
    simp only [OperatorField.Basic.Spectral.operatorFieldApplication_add_right]
    rw [hHLT, OperatorField.Basic.Spectral.operatorFieldApplication_sub_right]
    dsimp only [G, P20, P11L, P11R, Tr]
    simp only [OperatorField.Basic.Spectral.operatorFieldApplication_add_right]
    module
  have hsub :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 (B - C) HLT =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B HLT -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HLT :=
    OperatorField.Basic.Spectral.operatorFieldApplication_sub_left (I := I) (M := M) g 4 2 B C HLT
  have hfinal := centered_commutator_finish J
    (oneMinusConnLapSmooth (I := I) g 0 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 A T))
    (oneMinusConnLapSmooth (I := I) g 0 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B HT))
    (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B HLT)
    (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C HLT)
    (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 (B - C) HLT)
    (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B G)
    P20 P11L P11R Cross hJ hLtop hsub
  simpa only [gs, R0, K0, LT, HT, HLT, Q, Z, Cross, PairComm, C, J,
    A, B, G, Tr, P20, P11L, P11R] using hfinal

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Action

end
