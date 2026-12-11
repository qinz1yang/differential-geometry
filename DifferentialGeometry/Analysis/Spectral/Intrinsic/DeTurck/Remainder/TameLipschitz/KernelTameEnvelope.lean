module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.TameEstimates
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.OrderZeroTopTerm
import all DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.CorrectionFields

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_zero)

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature (chartRiemannTensor)
open DifferentialGeometry.Geometry.Operator
  (extChartAt_target_subset_interior_of_boundaryless)
open DifferentialGeometry.Geometry.Connection.CovariantGradient (covGrad)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel (unitModel unitTensor)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck (smoothCcTensor_ext_of_unitModel domDomCongrSection riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric (pathIntegralCoeffField pathIntegralCoeffField_operatorFieldApplication_eq pathIntegralCoeffField_toSection)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition (linearizedRicciCovariantJetJointSmoothness linearizedRicciCovariantJetJointSmoothness_zero linearizedRicciSecondOrderFieldLichnerowicz linearizedRicciOrderZeroBaseCoeff linearizedRicciFirstOrderBaseCoeff traceHessianCoeff ricciFirstOrderKoszulCoeff unitModel_eq_ccTensorBilin_local)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField (linearizedRicciCovariantJetJointContinuity exists_linearizedRicciOrder1DivCoeff ricciTensor_realize_sub_eq_covariantJet_operatorFieldApply linearizedRicciOrderZeroField linearizedRicciFirstOrderField linearizedRicciOrderZeroCorrectionField linearizedRicciFirstOrderCorrectionField linearizedRicci_orderZeroField_jointSmooth linearizedRicci_firstOrderField_jointSmooth linearizedRicci_secondOrderFieldLichnerowicz_jointSmooth exists_firstOrderKoszul_metricPerturbationPath_riemannianFiberNormSq_ballUniform continuousBilinearMap_basis_expand unitModel_basis_expand_two)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (ricciDeTurckPrincipalCoefficient ccTensor02Symm ccTensor02Symm_sub smoothCcTensorBilinForm_ccTensor02Symm iteratedCovGrad_ccTensor02Symm_eq)
open DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral (operatorFieldApplication_zero_left)

open DifferentialGeometry.Geometry.Metric.DeTurck (deTurckVF)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (metricPerturbationPathDomain metricPerturbationPathDomain_isOpen Icc_subset_metricPerturbationPathDomain linearizedRicciAt
  ricciTensor_realized_sub_eq_integral_linearizedRicci linearizedRicciAt_eq_deriv_chartSum_on_Ioo
  realizedRicciChartSum
  hasDerivAt_realizedRicciChartSum metricPerturbationPath)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (symmAbsorbedCoeff symmAbsorbedCoeff_operatorFieldApplication_eq)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck (exists_iteratedCovGrad_unitModel_domDomCongrSection)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation (symmAbsorbedCoeff_riemannianFiberNormSq_le symmAbsorbedCoeff_jet_le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE_tame : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace (cometricLmodel)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (lieDeTurckChartSlope deriv_metricPerturbationPath_chartLieDeTurckComp_eq_chartSlope)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie (deTurckLieSecondOrderPrincipalCoeff deTurckLieFirstOrderCoeff deTurckLieSecondOrderPrincipalCoeff_metricPerturbationPath_jointSmooth)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (deTurckLieCoeffField)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck (deTurckLieFirstOrderCoeff_metricPerturbationPath_jointSmooth deTurckLieCoeffField_metricPerturbationPath_jointSmooth)
open DifferentialGeometry.Geometry.Operator.Tensor (reindexCoefficientInputSlots reindexCoefficientInputSlotsFiber reindexCoefficientInputSlotsFiber_apply reindexCoefficientInputSlots_toSection)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie (deTurckLieTraceCoeff deTurckLieTraceCoeff_toSection deTurckLieTraceFib domDomCongrFibPerm_apply deTurckLieSecondOrderDivSlotPermA deTurckLieSecondOrderDivSlotPermATranspose)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition (traceHessianFib domDomCongrFib_apply traceHessianSlotPerm traceHessianCoeff_toSection)




open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

private theorem
    linearizedRicciConnectionDifferenceOrder0RiemannHalfComb_perOrder_l2_topTerm_tameEnvelope_highOrder
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀half : δ₀ ≤ 1 / 2) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∃ ε : ℝ, 0 ≤ ε ∧
      27 * Real.sqrt (Module.finrank ℝ E) * (1 - δ₀) * ε ≤
        2 * (32 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 3 -
          28 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 2) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), a < i →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
                  (I := I) (M := M) g₀ g₁
                + (1 / 2 : ℝ) •
                  DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
                    (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) +
              ε ^ 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 := by
  classical
  obtain ⟨ε, hε_nn, hε_cap, C, hC_nn, hC⟩ :=
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.exists_linearizedRicci_orderZero_topTerm_bound
      (I := I) (M := M) g₀ hδ₀ hδ₀half
  obtain ⟨Kflat, hKflat_nn, hKflat⟩ :=
    boundedFactorGridWindow_integral_ballUniform_flat_allOrders
      (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => C i * Kflat i, fun i => mul_nonneg (hC_nn i) (hKflat_nn i),
    ε, hε_nn, hε_cap, ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hi
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    obtain ⟨hWint, hWbound⟩ := hKflat P hPball i
    have hbint : MeasureTheory.Integrable
        (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
      DifferentialGeometry.Analysis.Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
        (I := I) (M := M) g₀ 0 (2 + (i + 2)) (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P)
    have hF_int : MeasureTheory.Integrable
        (fun x => ε ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)
          + C i * Sobolev.boundedFactorGridWindow
              (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
      MeasureTheory.Integrable.add (hbint.const_mul (ε ^ 2)) (hWint.const_mul (C i))
    have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 2 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) •
            DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
              (I := I) (M := M) g₀ g₁))
      (fun x => ε ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)
        + C i * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3))
      hF_int
      (fun x => hC g₁ P htie hδ_le hδ0 hδ i x)
    refine le_trans key ?_
    rw [MeasureTheory.integral_add (hbint.const_mul (ε ^ 2)) (hWint.const_mul (C i)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hPtop : (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) =
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def (I := I) (M := M) (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P),
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 0
          (2 + (i + 2)) (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P)]
    rw [hPtop]
    have h2 : C i * (∫ x, Sobolev.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        (C i * Kflat i) * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      calc C i * (∫ x, Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
          ≤ C i * (Kflat i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hWbound (hC_nn i)
        _ = (C i * Kflat i) * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by ring
    linarith
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) •
            DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
              (I := I) (M := M) g₀ g₁)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, Integration.L2.Pairing.tensorL2Norm_def, Integration.L2.Pairing.tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    rw [hz]
    have hwin_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hK_nn : (0 : ℝ) ≤ C i * Kflat i := mul_nonneg (hC_nn i) (hKflat_nn i)
    have h1 : (0 : ℝ) ≤ (C i * Kflat i) * (1 + ∑ j ∈ Finset.range (i + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) :=
      mul_nonneg hK_nn (by linarith)
    have h2 : (0 : ℝ) ≤ ε ^ 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 :=
      mul_nonneg (sq_nonneg ε) (sq_nonneg _)
    nlinarith

theorem linearizedRicciOrderZeroCorrectionField_path_tame_bound_of_high_order
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀half : δ₀ ≤ 1 / 2) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∃ ε : ℝ, 0 ≤ ε ∧
      27 * Real.sqrt (Module.finrank ℝ E) * (1 - δ₀) * ε ≤
        2 * (32 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 3 -
          28 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 2) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), a < i → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0Coeff
                  (I := I) g₀ T T' hδ hδ' s
                - linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s
                + (3 / 2 : ℝ) •
                  DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
                    (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
                - DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroCurvCoeff
                    (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
              ε ^ 2 * (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) := by
  classical
  obtain ⟨K, hK_nn, ε, hε_nn, hε_cap, hK⟩ :=
    linearizedRicciConnectionDifferenceOrder0RiemannHalfComb_perOrder_l2_topTerm_tameEnvelope_highOrder
      (I := I) (M := M) g₀ a ha_super hR hδ₀ hδ₀half
  refine ⟨K, hK_nn, ε, hε_nn, hε_cap, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
      ((1 - s) * δ' + s * δ) :=
    convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1
  have hδP_le : (1 - s) * δ' + s * δ ≤ δ₀ := by
    have e1 : (1 - s) * δ' ≤ (1 - s) * δ₀ := mul_le_mul_of_nonneg_left hδ'_le h1ms
    have e2 : s * δ ≤ s * δ₀ := mul_le_mul_of_nonneg_left hδ_le hs0
    have e3 : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
    linarith [e1, e2, e3]
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
    fun y v w =>
      metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
  have hnorm_le : ∀ j : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤
        (1 - s) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
          + s * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
    intro j
    have heq : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul, iteratedCovGrad_smul]
    rw [heq]
    calc ‖(1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    calc ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖
        ≤ (1 - s) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := hnorm_le j
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := by ring
  have hwin_ineq : ∀ j : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 := by
    intro j
    have hnorm := hnorm_le j
    have hy_nn : 0 ≤ (1 - s) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
        + s * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ :=
      add_nonneg (mul_nonneg h1ms (norm_nonneg _)) (mul_nonneg hs0 (norm_nonneg _))
    nlinarith [mul_le_mul hnorm hnorm (norm_nonneg
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s))) hy_nn,
      mul_nonneg (mul_nonneg hs0 h1ms)
        (sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ -
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖)),
      mul_nonneg h1ms (sq_nonneg ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖),
      mul_nonneg hs0 (sq_nonneg ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖)]
  rw
    [Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.correctionTerm0Combination_eq_order0_add_halfRiemann
    (I := I) (M := M) g₀ T T' hδ hδ' s]
  have hmain := hK (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i hi
  have hwinsum : ∑ j ∈ Finset.range (i + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
      ∑ j ∈ Finset.range (i + 2),
        (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
    Finset.sum_le_sum (fun j _ => hwin_ineq j)
  have h1 : K i * (1 + ∑ j ∈ Finset.range (i + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤
      K i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (hK_nn i)
  have h2 : ε ^ 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2)
        (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
      ε ^ 2 * (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hwin_ineq (i + 2)) (sq_nonneg ε)
  linarith

theorem linearizedRicciOrderZeroCorrectionField_allOrder_tameEnvelope_interface
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀half : δ₀ ≤ 1 / 2) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∃ ε : ℝ, 0 ≤ ε ∧
      27 * Real.sqrt (Module.finrank ℝ E) * (1 - δ₀) * ε ≤
        2 * (32 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 3 -
          28 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 2) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciOrderZeroCorrectionField (I := I) g₀ T T' hδ hδ' s
                + (3 / 2 : ℝ) •
                  DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
                    (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
                - DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroCurvCoeff
                    (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
              ε ^ 2 * (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) := by
  classical
  obtain ⟨Kle, hKle_nn, hKle⟩ :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.exists_correctionTerm0Field_metricPerturbationPath_jetL2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Kgt, hKgt_nn, ε, hε_nn, hε_cap, hKgt⟩ :=
    linearizedRicciOrderZeroCorrectionField_path_tame_bound_of_high_order
      (I := I) (M := M) g₀ a ha_super hR hδ₀ hδ₀half
  refine ⟨fun i => Kle i + Kgt i, fun i => add_nonneg (hKle_nn i) (hKgt_nn i),
    ε, hε_nn, hε_cap, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
  have hid :=
    (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.exists_correctionFieldChristoffelConst
      (I := I) g₀ T T' hδ hδ').choose_spec.choose_spec.2.2.2.2.1
  rw [show linearizedRicciOrderZeroCorrectionField (I := I) g₀ T T' hδ hδ' s =
      DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0Coeff
          (I := I) g₀ T T' hδ hδ' s
        - linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s from hid s]
  have hwin_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
      (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
    Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have htop_nn : (0 : ℝ) ≤ ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdist : (Kle i + Kgt i) * (1 + ∑ j ∈ Finset.range (i + 2),
      (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) =
      Kle i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
      Kgt i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := add_mul _ _ _
  rcases le_or_gt i a with hia | hia
  · have hb := hKle T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hia s hs
    have h1 : (0 : ℝ) ≤ Kgt i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) :=
      mul_nonneg (hKgt_nn i) (by linarith)
    have h2 : (0 : ℝ) ≤ ε ^ 2 * (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) :=
      mul_nonneg (sq_nonneg ε) htop_nn
    linarith
  · have hb := hKgt T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hia s hs
    have h1 : (0 : ℝ) ≤ Kle i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) :=
      mul_nonneg (hKle_nn i) (by linarith)
    linarith

theorem exists_riemannPalatini_curvatureDecomposition_with_bounds
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀_half : δ₀ ≤ 1 / 2) :
    ∃ Λra : ℝ, 0 ≤ Λra ∧ ∃ Kra : ℕ → ℝ, (∀ i, 0 ≤ Kra i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x w v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∃ (C0ra : ℝ → SmoothCcTensor g₀ 2 2) (C2ra : ℝ → SmoothCcTensor g₀ 4 2),
          linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2 C0ra (δ := δ) (δ' := δ) ∧
          linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 4 C2ra (δ := δ) (δ' := δ) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1,
            OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
                (DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
                  (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 T) =
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 (C0ra s)
                  (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 T) +
                OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 (C2ra s)
                  (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T)) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x ((C0ra s).toSection x) ≤
              Λra ^ 2) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
              ((DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
                (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x) ≤ Λra ^ 2) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x ((C2ra s).toSection x) ≤
              (max (8 * deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ))) 0) ^ 2) ∧
          (∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i (C0ra s)‖ ^ 2 ≤
              Kra i * (1 + ∑ j ∈ Finset.range (i + 2),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2)) ∧
          (∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (C2ra s)‖ ^ 2 ≤
              Kra i * (1 + ∑ j ∈ Finset.range (i + 2),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2)) :=
  by
    classical
    obtain ⟨Λid, hΛid_nn, Kid, hKid_nn, qA, qB, hqAB, hID⟩ :=
      DifferentialGeometry.Analysis.Parabolic.exists_riemannPalatiniDecomposition
        (I := I) (M := M) g₀ a ha_super hR hδ₀
    obtain ⟨Λrm, hΛrm_nn, hRm⟩ :=
      exists_ricciOrderZeroRiemannCoeff_metricPerturbationPath_riemannianFiberNormSq_ballUniform_sq
        (I := I) (M := M) g₀ a ha_super hR hδ₀
    obtain ⟨Kwin, hKwin_nn, hWin⟩ :=
      Parabolic.RicciLinearization.PalatiniDecomposition.exists_riemannPalatiniDecompositionC2Family_l2JetWindow
        (I := I) (M := M) g₀ a ha_super hR hδ₀ qA qB hqAB
    have hsum_nn : (0 : ℝ) ≤ Λid ^ 2 + Λrm ^ 2 := by positivity
    refine ⟨Real.sqrt (Λid ^ 2 + Λrm ^ 2), Real.sqrt_nonneg _,
      fun i => Kid i + Kwin i,
      fun i => by
        have h1 := hKid_nn i
        have h2 := hKwin_nn i
        linarith, ?_⟩
    intro T hTsymm δ hδ_le hδ hδZ hTjets
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hδ_half : δ ≤ 1 / 2 := hδ_le.trans hδ₀_half
    obtain ⟨C0ra, hjC0, hidRA, hsupC0, henvC0⟩ := hID T hTsymm hδ_le hδ hδZ hTjets
    obtain ⟨-, henvC2⟩ := hWin T hδ_le hδ_half hδ hδZ hTjets
    refine ⟨C0ra,
      fun s => (2 : ℝ) •
        DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family
          (I := I) (M := M) g₀ T hδ hδZ qA qB s,
      hjC0,
      Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness_smul (I := I) (M := M) g₀ 4 (2 : ℝ) _
        (Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family_covariantJetJointSmoothness
          (I := I) (M := M) g₀ T hδ hδZ qA qB),
      hidRA, ?_, ?_,
      Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family_riemannianFiberNormSq_le
        (I := I) (M := M) g₀ T hδ_lt hδ_half hδ hδZ qA qB hqAB,
      ?_, ?_⟩
    · intro s hs x
      have h := hsupC0 s hs x
      have h2 := sq_nonneg Λrm
      rw [Real.sq_sqrt hsum_nn]
      linarith
    · intro s hs x
      have h := hRm T hδ_le hδ hδZ hTjets s hs x
      have h1 := sq_nonneg Λid
      rw [Real.sq_sqrt hsum_nn]
      linarith
    · intro i s hs
      dsimp only
      have h := henvC0 i s hs
      have hX : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
      nlinarith [mul_nonneg (hKwin_nn i) hX]
    · intro i s hs
      dsimp only
      have h := henvC2 i s hs
      have hX : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
      nlinarith [mul_nonneg (hKid_nn i) hX]

end DifferentialGeometry.Analysis.Spectral

end
