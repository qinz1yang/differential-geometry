module

public import DifferentialGeometry.Analysis.Integration.L2.Parametric.CoefficientFieldPairing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.LowerScalePathDecomposition
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredPathIntegration
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopOrderH5Bounds
public import DifferentialGeometry.Analysis.Integration.Integral.IntervalAverage

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter intervalIntegral
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Connection.CovariantGradient (iteratedCovGrad)
open DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral (operatorFieldApply)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet (ccTensorToHs)
open DifferentialGeometry.Analysis.Spectral (deTurckMetricPrincipalDefectTotal oneMinusConnLapSmooth metricPrincipalDefectCurvCoeff)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem ricciDeTurck_remainder_path_pairing_h5_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta2 R2 : ℝ,
        0 < delta2 ∧ delta2 ≤ 1 / 3 ∧ 0 < R2 ∧ R2 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ (T : SmoothCcTensor g 0 2)
              (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
                ccTensorBilin (I := I) g T x u v =
                  ccTensorBilin (I := I) g T x v u)
              {delta : ℝ}, delta ≤ delta2 → 0 ≤ delta →
              ∀ (hdelta_lt : delta < 1)
                (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g T) delta)
                (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g
                    (0 : SmoothCcTensor g 0 2)) delta)
                {R : ℝ}, 0 ≤ R → R ≤ R2 →
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
              let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g gBase T 0
                hdelta_lt hdelta hdelta_lt hdeltaZ
              let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
                hdelta_lt hdelta hdelta_lt hdeltaZ
              let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
              let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
              let HT := iteratedCovGrad (I := I) g 0 2 2 T
              let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
              let B02 :=
                oneMinusConnLapSmooth (I := I) g 0 2
                    (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
                  (oneMinusConnLapSmooth (I := I) g 0 2
                      (operatorFieldApply (I := I) (M := M) g 4 2 P2 HT) -
                    operatorFieldApply (I := I) (M := M) g 4 2 P2 HLT)
              let V := oneMinusConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmooth (I := I) g 0 2 LT)
              2 * |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT).toFun| ≤
                eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
                  G *
                    (‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
                        ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  obtain ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, hpoint⟩ :=
    ricciDeTurck_remainder_pairing_h5_uniform_bound (I := I) (M := M) hDim gBase hΛ heta
  refine ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, ?_⟩
  intro g hEq hjet
  obtain ⟨G, hG, hpointG⟩ := hpoint g hEq hjet
  refine ⟨G, hG, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta_lt hdelta hdeltaZ R hR hRle hT2
  let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g gBase T 0
    hdelta_lt hdelta hdelta_lt hdeltaZ
  let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
    hdelta_lt hdelta hdelta_lt hdeltaZ
  let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
  let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
  let HT := iteratedCovGrad (I := I) g 0 2 2 T
  let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
  let B02 :=
    oneMinusConnLapSmooth (I := I) g 0 2
        (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
      (oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 4 2 P2 HT) -
        operatorFieldApply (I := I) (M := M) g 4 2 P2 HLT)
  let V := oneMinusConnLapSmooth (I := I) g 0 2
    (oneMinusConnLapSmooth (I := I) g 0 2 LT)
  let Js := fun s : ℝ =>
    let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
    let R0s := Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.rhsDecomposition0 (I := I) (M := M) g gBase T hdelta hdeltaZ s
    let Qs := fun U : SmoothCcTensor g 0 2 =>
      Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
        Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPermutations Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPairedPermutations Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps s
    let Zs := operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) T
    let PairComms := oneMinusConnLapSmooth (I := I) g 0 2 Zs -
      operatorFieldApply (I := I) (M := M) g 2 2 (Qs LT) T -
      operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) LT + Zs
    let Cs := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
    oneMinusConnLapSmooth (I := I) g 0 2
        (operatorFieldApply (I := I) (M := M) g 2 2 (R0s + K0) T) +
      PairComms +
      (oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 4 2 Cs HT) -
        operatorFieldApply (I := I) (M := M) g 4 2 Cs HLT) - Zs
  let Crosss := fun s : ℝ =>
    let Qs := fun U : SmoothCcTensor g 0 2 =>
      Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
        Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPermutations Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPairedPermutations Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps s
    operatorFieldApply (I := I) (M := M) g 2 2 (Qs LT) T +
      operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) LT
  let f : ℝ → ℝ := fun s => Inner.inner ℝ V (Js s + Crosss s)
  let Cb : ℝ :=
    eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
      G *
        (‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
            ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4)
  obtain ⟨hpair, hfInt⟩ :=
    Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.centeredPathPairing_eq_intervalIntegral_and_intervalIntegrable
      (I := I) (M := M) g gBase T V hTsymm hdelta_lt hdelta hdeltaZ
  have hfInt' : IntervalIntegrable f volume 0 1 := by
    simpa only [f, Js, Crosss, V, LT, HT, HLT, K0] using hfInt
  have hpointwise : ∀ s ∈ Set.Icc (0 : ℝ) 1, 2 * |f s| ≤ Cb := by
    intro s hs
    simpa only [f, Cb, Js, Crosss, V, LT, HT, HLT, K0,
      SmoothCcTensor.inner_def] using
      hpointG T hTsymm hdelta_le hdelta0 hdelta hdeltaZ hs hR hRle hT2
  have hmain : 2 * |∫ s in (0 : ℝ)..1, f s| ≤ Cb :=
    DifferentialGeometry.Analysis.Integration.Integral.two_mul_abs_intervalIntegral_le_of_pointwise_bound hfInt' hpointwise
  change 2 * |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
      (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT).toFun| ≤ Cb
  calc
    2 * |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
        (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT).toFun| =
        2 * |∫ s in (0 : ℝ)..1, f s| := by
      rw [← SmoothCcTensor.inner_def]
      generalize hleft : Inner.inner ℝ V
        (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT) = lhs
        at hpair ⊢
      generalize hright : (∫ s in (0 : ℝ)..1, f s) = rhs at hpair ⊢
      exact congrArg (fun z : ℝ => 2 * |z|) hpair
    _ ≤ Cb := hmain

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing

end
