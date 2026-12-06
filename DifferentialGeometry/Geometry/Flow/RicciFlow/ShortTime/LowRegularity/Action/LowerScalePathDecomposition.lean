module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.PathIntegral

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem lowerScaleActionCoefficients_sum_eq_path_integral_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    let hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
    let A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T hδ_lt hδ hδZ
    A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T =
      operatorFieldApply (I := I) (M := M) g 2 2
          (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
              hδ_lt hδ hδ_lt hδZ +
            metricPrincipalDefectCurvCoeff (I := I) g g) T +
        operatorFieldApply (I := I) (M := M) g 3 2
          (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g g_bg T 0
            hδ_lt hδ hδ_lt hδZ)
          (iteratedCovGrad (I := I) g 0 2 1 T) +
        operatorFieldApply (I := I) (M := M) g 4 2
          (rhsTopPathIntegral (I := I) (M := M) g T 0
              hδ_lt hδ hδ_lt hδZ -
            deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)
          (iteratedCovGrad (I := I) g 0 2 2 T) := by
  classical
  let hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T hδ_lt hδ hδZ
  obtain ⟨_, _, hsplit⟩ := lowData_split (I := I) (M := M) g g_bg
  have hsplitT := (hsplit T hTsymm hδ_le hδ0 hδ hδZ).1
  change A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T = _
  rw [← hsplitT]
  change
    (deTurckRHSAtMetricPerturbation (I := I) g g_bg T hδ_lt hδ -
        rawTensorConnLapSmooth (I := I) g 0 2 T) -
      (deTurckRHSAtMetricPerturbation (I := I) g g_bg (0 : SmoothCcTensor g 0 2)
          hδ_lt hδZ -
        rawTensorConnLapSmooth (I := I) g 0 2
          (0 : SmoothCcTensor g 0 2)) = _
  have hlap0 : rawTensorConnLapSmooth (I := I) g 0 2
      (0 : SmoothCcTensor g 0 2) = 0 := by
    have hzero := rawTensorConnLapSmooth_sub
      (I := I) (M := M) g 0 2 T T
    rwa [sub_self, sub_self] at hzero
  rw [hlap0, sub_zero]
  rw [show
      (deTurckRHSAtMetricPerturbation (I := I) g g_bg T hδ_lt hδ -
          rawTensorConnLapSmooth (I := I) g 0 2 T) -
        deTurckRHSAtMetricPerturbation (I := I) g g_bg (0 : SmoothCcTensor g 0 2)
          hδ_lt hδZ =
      (deTurckRHSAtMetricPerturbation (I := I) g g_bg T hδ_lt hδ -
          deTurckRHSAtMetricPerturbation (I := I) g g_bg (0 : SmoothCcTensor g 0 2)
            hδ_lt hδZ) -
        rawTensorConnLapSmooth (I := I) g 0 2 T by abel]
  rw [de_turck_rhs_at_metric_perturbation_sub_eq_path_integrals (I := I) (M := M) g g_bg T 0
    hTsymm (smoothCcTensorBilinForm_zero_symm (I := I) (M := M) g)
    hδ_lt hδ hδ_lt hδZ]
  simp only [sub_zero, iteratedCovGrad_zero]
  have htop := principalCoefficientAction_decomposition (I := I) (M := M) g g T
  simp only [deTurckPrincipalCometricTerm, deTurckPrincipalCometricCoeff,
    sub_self, operatorFieldApplication_zero_left, add_zero] at htop
  have hlap : rawTensorConnLapSmooth (I := I) g 0 2 T =
      operatorFieldApply (I := I) (M := M) g 4 2
          (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)
          (iteratedCovGrad (I := I) g 0 2 2 T) -
        operatorFieldApply (I := I) (M := M) g 2 2
          (metricPrincipalDefectCurvCoeff (I := I) g g) T := by
    exact (eq_sub_iff_add_eq).2 htop.symm
  rw [hlap]
  simp only [operatorFieldApplication_add_left, operatorFieldApplication_sub_left]
  module

theorem oneMinusConnectionLaplacian_lowerScaleActionCoefficients_eq_path_terms
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    let hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
    let A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T hδ_lt hδ hδZ
    let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
      hδ_lt hδ hδ_lt hδZ
    let P1 := ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g g_bg T 0
      hδ_lt hδ hδ_lt hδZ
    let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
      hδ_lt hδ hδ_lt hδZ
    let Φ0 := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
    let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
    let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
    let B02 :=
      oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
        (oneMinusConnLapSmooth (I := I) g 0 2
            (operatorFieldApply (I := I) (M := M) g 4 2 P2
              (iteratedCovGrad (I := I) g 0 2 2 T)) -
          operatorFieldApply (I := I) (M := M) g 4 2 P2
            (iteratedCovGrad (I := I) g 0 2 2 LT))
    oneMinusConnLapSmooth (I := I) g 0 2
          (A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T) -
        operatorFieldApply (I := I) (M := M) g 4 2 (P2 - Φ0)
          (iteratedCovGrad (I := I) g 0 2 2 LT) =
      B02 +
        oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 3 2 P1
            (iteratedCovGrad (I := I) g 0 2 1 T)) +
        operatorFieldApply (I := I) (M := M) g 2 2 K0 LT := by
  classical
  let hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T hδ_lt hδ hδZ
  let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g g_bg T 0
    hδ_lt hδ hδ_lt hδZ
  let P1 := ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g g_bg T 0
    hδ_lt hδ hδ_lt hδZ
  let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
    hδ_lt hδ hδ_lt hδZ
  let Φ0 := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
  let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
  let B02 :=
    oneMinusConnLapSmooth (I := I) g 0 2
        (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
      (oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 4 2 P2
            (iteratedCovGrad (I := I) g 0 2 2 T)) -
        operatorFieldApply (I := I) (M := M) g 4 2 P2
          (iteratedCovGrad (I := I) g 0 2 2 LT))
  dsimp only
  have hpath := lowerScaleActionCoefficients_sum_eq_path_integral_decomposition (I := I) (M := M) g g_bg T hTsymm
    hδ_le hδ0 hδ hδZ
  dsimp only at hpath
  have hlap0 : rawTensorConnLapSmooth (I := I) g 0 2
      (0 : SmoothCcTensor g 0 2) = 0 := by
    have h := rawTensorConnLapSmooth_sub (I := I) (M := M) g 0 2 T T
    simpa only [sub_self] using h
  have hlap_neg (X : SmoothCcTensor g 0 2) :
      rawTensorConnLapSmooth (I := I) g 0 2 (-X) =
        -rawTensorConnLapSmooth (I := I) g 0 2 X := by
    have h := rawTensorConnLapSmooth_sub (I := I) (M := M) g 0 2
      (0 : SmoothCcTensor g 0 2) X
    simpa only [zero_sub, hlap0] using h
  have hlap_add (X Y : SmoothCcTensor g 0 2) :
      rawTensorConnLapSmooth (I := I) g 0 2 (X + Y) =
        rawTensorConnLapSmooth (I := I) g 0 2 X +
          rawTensorConnLapSmooth (I := I) g 0 2 Y := by
    have h := rawTensorConnLapSmooth_sub (I := I) (M := M) g 0 2 X (-Y)
    simpa only [sub_neg_eq_add, hlap_neg] using h
  have hL_add (X Y : SmoothCcTensor g 0 2) :
      oneMinusConnLapSmooth (I := I) g 0 2 (X + Y) =
        oneMinusConnLapSmooth (I := I) g 0 2 X +
          oneMinusConnLapSmooth (I := I) g 0 2 Y := by
    unfold oneMinusConnLapSmooth
    rw [hlap_add]
    abel
  have hL_sub (X Y : SmoothCcTensor g 0 2) :
      oneMinusConnLapSmooth (I := I) g 0 2 (X - Y) =
        oneMinusConnLapSmooth (I := I) g 0 2 X -
          oneMinusConnLapSmooth (I := I) g 0 2 Y := by
    unfold oneMinusConnLapSmooth
    rw [rawTensorConnLapSmooth_sub]
    abel
  have hL_lap :
      oneMinusConnLapSmooth (I := I) g 0 2
          (rawTensorConnLapSmooth (I := I) g 0 2 T) =
        rawTensorConnLapSmooth (I := I) g 0 2 LT := by
    simp only [LT, oneMinusConnLapSmooth,
      rawTensorConnLapSmooth_sub]
  have htopT := principalCoefficientAction_decomposition (I := I) (M := M) g g T
  have htopLT := principalCoefficientAction_decomposition (I := I) (M := M) g g LT
  simp only [deTurckPrincipalCometricTerm, deTurckPrincipalCometricCoeff,
    sub_self, operatorFieldApplication_zero_left, add_zero] at htopT htopLT
  have hinside :
      operatorFieldApply (I := I) (M := M) g 2 2 (P0 + K0) T +
          operatorFieldApply (I := I) (M := M) g 3 2 P1
            (iteratedCovGrad (I := I) g 0 2 1 T) +
          operatorFieldApply (I := I) (M := M) g 4 2 (P2 - Φ0)
            (iteratedCovGrad (I := I) g 0 2 2 T) =
        (operatorFieldApply (I := I) (M := M) g 2 2 P0 T +
            operatorFieldApply (I := I) (M := M) g 3 2 P1
              (iteratedCovGrad (I := I) g 0 2 1 T) +
            operatorFieldApply (I := I) (M := M) g 4 2 P2
              (iteratedCovGrad (I := I) g 0 2 2 T)) -
          rawTensorConnLapSmooth (I := I) g 0 2 T := by
    rw [operatorFieldApplication_add_left, operatorFieldApplication_sub_left, htopT]
    module
  rw [hpath, hinside, hL_sub, hL_add, hL_add, operatorFieldApplication_sub_left,
    hL_lap, htopLT]
  module

end DifferentialGeometry.RicciFlow.IntrinsicSpectral

end
