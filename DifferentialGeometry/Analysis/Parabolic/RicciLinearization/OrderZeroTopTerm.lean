module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.BackgroundBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.KernelTopOrderBounds

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization

open DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_zero)

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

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
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow

theorem exists_linearizedRicci_orderZero_topTerm_bound
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀half : δ₀ ≤ 1 / 2) :
    ∃ ε : ℝ, 0 ≤ ε ∧
      27 * Real.sqrt (Module.finrank ℝ E) * (1 - δ₀) * ε ≤
        2 * (32 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 3 -
          28 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 2) ∧
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
                  (I := I) (M := M) g₀ g₁
                + (1 / 2 : ℝ) •
                  DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
                    (I := I) (M := M) g₀ g₁)).toSection x) ≤
          ε ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)
            + C i * Sobolev.boundedFactorGridWindow
                (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
  by_cases hn1 : Module.finrank ℝ E = 1
  · refine ⟨0, le_refl 0, ?_, fun _ => 0, fun _ => le_refl 0, ?_⟩
    · rw [mul_zero]
      rw [de_turck_term_fibre_const_eq_one_of_finrank_eq_one hn1]
      norm_num
    · intro g₁ P htie δ hδ_le hδ0 hbound i x
      have hS :
        Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) •
            DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
              (I := I) (M := M) g₀ g₁ = (0 : SmoothCcTensor g₀ 2 2) := by
        rw [dim1_linearizedRicciConnectionDifferenceOrder0CoeffField_eq_zero (I := I) (M := M) hn1 g₀ g₁,
          dim1_ricciOrderZeroRiemannCoeff_eq_zero (I := I) (M := M) hn1 g₀ g₁]
        rw [smul_zero, add_zero]
      rw [hS]
      rw [DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_zero_section (I := I) g₀ 2 2 i]
      rw [DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_zero_apply (I := I) g₀
        (r := 2) (s := 2 + i) x]
      rw [riemannianFiberNormSq_zero (I := I) (M := M) g₀ 2 (2 + i) x]
      rw [show ((0 : ℝ)) ^ 2 = 0 from by norm_num, zero_mul, zero_mul, add_zero]
  · have hn2 : 2 ≤ Module.finrank ℝ E := by
      have h1 : Module.finrank ℝ E ≠ 0 := NeZero.ne _
      omega
    obtain ⟨KC, hKC_nn, hKC⟩ :=
      linearizedRicciConnectionDifferenceOrder0CoeffField_fiberNormSq_le
      (I := I) (M := M) g₀ hδ₀
    obtain ⟨KR, hKR_nn, hKR⟩ :=
      riemannianFiberNormSq_iteratedCovGrad_decompositionKernelContractionField_le
      (I := I) (M := M) g₀ hδ₀
    obtain ⟨KA, hKA_nn, hKA⟩ :=
      exists_ricciOrderZeroCommutatorCoefficientField_fiberNormSq_jet_le_gridWindow
        (I := I) (M := M) g₀ hδ₀
    obtain ⟨KB, hKB_nn, hKB⟩ :=
      riemannianFiberNormSq_iteratedCovGrad_bgRDiffDecompositionRemainderField_boundedFactorGridWindow_le
      (I := I) (M := M) g₀ hδ₀
    obtain ⟨KM, hKM_nn, hKM⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ 2 2
      ((1 / 2 : ℝ) •
        DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
          (I := I) (M := M) g₀ g₀)
    refine ⟨(804 / 125 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2,
      by positivity,
      background_coefficient_le_deTurckTermFibreConst_polynomial (Module.finrank ℝ E) hn2 hδ₀ hδ₀half
        (by norm_num) (by norm_num),
      fun i => 505 * (KC i + KR i + KA i + KB i + KM i),
      fun i => by
        have h1 := hKC_nn i
        have h2 := hKR_nn i
        have h3 := hKA_nn i
        have h4 := hKB_nn i
        have h5 := hKM_nn i
        positivity, ?_⟩
    intro g₁ P htie δ hδ_le hδ0 hbound i x
    have hQsymm : ∀ (y : M) (v w : TangentSpace I y),
        Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y v w =
        Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y w v := by
      intro y v w
      rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y v w,
        smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y w v,
        ccTensorBilinSymm_apply, ccTensorBilinSymm_apply]
      congr 1
      exact add_comm _ _
    have htie' : ∀ (y : M) (v w : TangentSpace I y),
        g₁.inner y v w = g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y v w := by
      intro y v w
      rw [show ccTensorBilinSymm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y v w =
          (1 / 2 : ℝ) * (Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P)
            y v w
            + Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y w v)
              from by
        rw [ccTensorBilinSymm_apply]]
      rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y v w,
        smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y w v,
        ccTensorBilinSymm_apply, ccTensorBilinSymm_apply, htie y v w,
        ccTensorBilinSymm_apply]
      ring
    have hhalf := ResidualCoefficient.halfRiemannBackgroundDifference_eq_residualFieldSum_add_kernelContraction
      (I := I) (M := M) g₀ g₁ (ccTensor02Symm (I := I) (M := M) g₀ P) htie' hQsymm
    have hdec :
      DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
          (I := I) (M := M) g₀ g₁
        + (1 / 2 : ℝ) •
          DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
            (I := I) (M := M) g₀ g₁ =
        (((Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g₀ g₁
          + DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.ricciOrderZeroConnectionDifferenceCommutatorCoefficientField
              (I := I) (M := M) g₀ g₁)
          + Parabolic.RicciLinearization.ResidualCoefficient.backgroundRicciCommutatorDiffDecompositionRemainderField
              (I := I) (M := M) g₀ g₁)
          + DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionField
              (I := I) (M := M) g₀ g₁
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1)
          + (1 / 2 : ℝ) •
            DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
              (I := I) (M := M) g₀ g₀ := by
      simpa only [smul_sub, add_assoc, sub_add_cancel] using
        congrArg (fun S : SmoothCcTensor g₀ 2 2 =>
          Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
              (I := I) (M := M) g₀ g₁ + S
            + (1 / 2 : ℝ) •
              DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
                (I := I) (M := M) g₀ g₀) hhalf
    rw [hdec]
    rw [iteratedCovGrad_add (I := I) g₀ 2 2 i, iteratedCovGrad_add (I := I) g₀ 2 2 i,
      iteratedCovGrad_add (I := I) g₀ 2 2 i, iteratedCovGrad_add (I := I) g₀ 2 2 i]
    rw [DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_add_apply (I := I) (M := M) g₀
        (r := 2) (s := 2 + i),
      DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_add_apply (I := I) (M := M) g₀
        (r := 2) (s := 2 + i),
      DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_add_apply (I := I) (M := M) g₀
        (r := 2) (s := 2 + i),
      DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_add_apply (I := I) (M := M) g₀
        (r := 2) (s := 2 + i)]
    have hb_nn : ∀ l, (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) :=
      fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
    have hw_nn : (0 : ℝ) ≤ Sobolev.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) :=
      Sobolev.boundedFactorGridWindow_nonneg _ hb_nn (i + 1) (i + 3)
    have hw_one : (1 : ℝ) ≤ Sobolev.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) :=
      Sobolev.one_le_boundedFactorGridWindow _ hb_nn (by omega)
    have hL0b := hKC g₁ P htie hδ_le hδ0 hbound i x
    have hRb := hKR g₁ P htie hδ_le hδ0 hbound i x
    have hAb := hKA g₁ P htie hδ_le hδ0 hbound i x
    have hBb := hKB g₁ P htie hδ_le hδ0 hbound i x
    have hMb : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          ((1 / 2 : ℝ) •
            DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
              (I := I) (M := M) g₀ g₀)).toSection x) ≤
        KM i * Sobolev.boundedFactorGridWindow
          (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
      refine le_trans (hKM i x) ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hw_one (hKM_nn i)
    set T1 : TensorRSSpace 2 (2 + i) I x := (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
        (I := I) (M := M) g₀ g₁)).toSection x with hT1_def
    set T2 : TensorRSSpace 2 (2 + i) I x := (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.ricciOrderZeroConnectionDifferenceCommutatorCoefficientField
        (I := I) (M := M) g₀ g₁)).toSection x with hT2_def
    set T3 : TensorRSSpace 2 (2 + i) I x := (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (Parabolic.RicciLinearization.ResidualCoefficient.backgroundRicciCommutatorDiffDecompositionRemainderField
        (I := I) (M := M) g₀ g₁)).toSection x with hT3_def
    set T4 : TensorRSSpace 2 (2 + i) I x := (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionField
        (I := I) (M := M) g₀ g₁
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
        (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
        (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1)).toSection x with hT4_def
    set T5 : TensorRSSpace 2 (2 + i) I x := (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      ((1 / 2 : ℝ) •
        DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
          (I := I) (M := M) g₀ g₀)).toSection x with hT5_def
    set btop : ℝ := riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x) with hbtop_def
    set w : ℝ := Sobolev.boundedFactorGridWindow
      (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) with hw_def
    have hsq_chain : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((((T1 + T2) + T3) + T4) + T5)) ≤
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T1)
        + Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T2)
        + Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T3)
        + Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T4)
        + Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T5) := by
      have h4 := DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.sqrt_riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x
        (((T1 + T2) + T3) + T4) T5
      have h3 := DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.sqrt_riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x
        ((T1 + T2) + T3) T4
      have h2 := DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.sqrt_riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x (T1 + T2) T3
      have h1 := DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.sqrt_riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x T1 T2
      linarith only [h1, h2, h3, h4]
    have hsp1 : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T1) ≤
        ((21 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) * Real.sqrt btop
        + Real.sqrt (KC i * w) :=
      DifferentialGeometry.Analysis.sqrt_le_mul_sqrt_add_sqrt_of_le (by positivity) (hb_nn (i + 2)) (hKC_nn i) hw_nn hL0b
    have hsp4 : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T4) ≤
        ((23 / 20 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) * Real.sqrt btop
        + Real.sqrt (KR i * w) :=
      DifferentialGeometry.Analysis.sqrt_le_mul_sqrt_add_sqrt_of_le (by positivity) (hb_nn (i + 2)) (hKR_nn i) hw_nn hRb
    have hsp2 : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T2) ≤
        Real.sqrt (KA i * w) := Real.sqrt_le_sqrt hAb
    have hsp3 : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T3) ≤
        Real.sqrt (KB i * w) := Real.sqrt_le_sqrt hBb
    have hsp5 : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T5) ≤
        Real.sqrt (KM i * w) := Real.sqrt_le_sqrt hMb
    have hTsum : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((((T1 + T2) + T3) + T4) + T5)) ≤
        (((23 / 20 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2)
          + ((21 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2)) * Real.sqrt btop
        + (Real.sqrt (KC i * w) + Real.sqrt (KR i * w) + Real.sqrt (KA i * w)
          + Real.sqrt (KB i * w) + Real.sqrt (KM i * w)) := by
      have hexp : (((23 / 20 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2)
          + ((21 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2)) * Real.sqrt btop =
          ((23 / 20 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) * Real.sqrt btop
          + ((21 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) * Real.sqrt btop := by
        exact add_mul _ _ _
      rw [hexp]
      linarith only [hsq_chain, hsp1, hsp2, hsp3, hsp4, hsp5]
    have hfin := DifferentialGeometry.Analysis.five_term_young_bound (hb_nn (i + 2)) hw_nn
      (hKC_nn i) (hKR_nn i) (hKA_nn i) (hKB_nn i) (hKM_nn i)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + i) x
        ((((T1 + T2) + T3) + T4) + T5)) hTsum
    have hEamp : (((201 : ℝ) / 200) *
        (((23 / 20 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2)
          + ((21 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2))) ^ 2 =
        ((804 / 125 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) ^ 2 := by
      congr 1
      ring
    rw [hEamp] at hfin
    exact hfin

end DifferentialGeometry.Analysis.Parabolic.RicciLinearization
