module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.CurvatureContraction
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Deviation
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.InverseMetricDifference
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Defs
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.CorrectionFields

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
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
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition (linearizedRicciCovariantJetJointSmoothness linearizedRicciCovariantJetJointSmoothness_zero linearizedRicciCovariantJetJointSmoothness_smul_add linearizedRicciSecondOrderFieldLichnerowicz linearizedRicciOrderZeroBaseCoeff linearizedRicciFirstOrderBaseCoeff traceHessianCoeff ricciFirstOrderKoszulCoeff unitModel_eq_ccTensorBilin_local)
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

theorem deTurckPhiTotPathIntegral_deviation_fibreWeighted_jetL2_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀_nn : 0 ≤ δ₀) :
    ∃ c Γd : ℝ, 0 ≤ c ∧ 0 ≤ Γd ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
        {βT βT' : ℝ} (_hβT_nn : 0 ≤ βT) (_hβT'_nn : 0 ≤ βT')
        (_hβT : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) βT)
        (_hβT' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
          βT'),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
            ((deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T T'
                (lt_of_le_of_lt hδ_le hδ₀) hδ (lt_of_le_of_lt hδ'_le hδ₀) hδ'
              - deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x) ≤
          (c * max βT βT') ^ 2) ∧
        (∑ i ∈ Finset.range (a + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T T'
                (lt_of_le_of_lt hδ_le hδ₀) hδ (lt_of_le_of_lt hδ'_le hδ₀) hδ'
              - deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)‖ ^ 2) ≤ Γd ^ 2 := by
  classical
  obtain ⟨CTH, hCTH_nn, hCTH⟩ :=
    traceHessianCoeff_sub_jet_norm_sq_le (I := I)
      (M := M) g₀
  obtain ⟨CR, hCR_nn, hCR⟩ :=
    DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.exists_ricciDeTurckPrincipalCoefficient_sub_pointwise_jet_bound
      (I := I) (M := M) g₀
  obtain ⟨DTH, hDTH_nn, hDTH⟩ :=
    traceHessianCoeff_metricPerturbationPath_sub_background_jetL2_perOrder_ballUniform (I := I) (M := M) g₀
      a ha_super hR hδ₀
  obtain ⟨DR, hDR_nn, hDR⟩ :=
    ricciDeTurckPrincipalCoefficient_metricPerturbationPath_sub_background_jetL2_perOrder_ballUniform
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  set dim : ℝ := (Module.finrank ℝ E : ℝ) with hdim_def
  have hdim_nn : (0 : ℝ) ≤ dim := Nat.cast_nonneg _
  have h1δ₀ : (0 : ℝ) < 1 - δ₀ := sub_pos.mpr hδ₀
  set Sco : ℝ := 8 * CTH 0 + 8 * CR 0 with hSco_def
  have hSco_nn : 0 ≤ Sco := by
    rw [hSco_def]
    exact add_nonneg (mul_nonneg (by norm_num) (hCTH_nn 0))
      (mul_nonneg (by norm_num) (hCR_nn 0))
  set Γsq : ℝ := 8 * (∑ i ∈ Finset.range (a + 1), DTH i)
    + 8 * (∑ i ∈ Finset.range (a + 1), DR i) with hΓsq_def
  have hΓsq_nn : 0 ≤ Γsq := by
    have h1 : 0 ≤ ∑ i ∈ Finset.range (a + 1), DTH i :=
      Finset.sum_nonneg fun i _ => hDTH_nn i
    have h2 : 0 ≤ ∑ i ∈ Finset.range (a + 1), DR i :=
      Finset.sum_nonneg fun i _ => hDR_nn i
    rw [hΓsq_def]
    exact add_nonneg (mul_nonneg (by norm_num) h1) (mul_nonneg (by norm_num) h2)
  refine ⟨Real.sqrt Sco * (dim / (1 - δ₀)), Real.sqrt Γsq,
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hdim_nn (le_of_lt h1δ₀)),
    Real.sqrt_nonneg _, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' βT βT' hβT_nn hβT'_nn hβT hβT' hTball hT'ball
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ) (δ' := δ') := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt
  have hSopen : IsOpen (metricPerturbationPathDomain (δ := δ) (δ' := δ')) := metricPerturbationPathDomain_isOpen
  set ρA : Equiv.Perm (Fin 4) := traceHessianSlotPerm⁻¹ * deTurckLieSecondOrderDivSlotPermA with hρA_def
  set ρAT : Equiv.Perm (Fin 4) := traceHessianSlotPerm⁻¹ * deTurckLieSecondOrderDivSlotPermATranspose
    with hρAT_def
  set Ψdev : ℝ → SmoothCcTensor g₀ 4 2 := fun s =>
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      - deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀ with hΨdev_def
  have hdev_eq : ∀ s : ℝ, Ψdev s =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
          (traceHessianCoeff (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            - traceHessianCoeff (I := I) (M := M) g₀ g₀) ρA
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
          (traceHessianCoeff (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            - traceHessianCoeff (I := I) (M := M) g₀ g₀) ρAT
        - ((ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)
          + (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)) := by
    intro s
    simp only [hΨdev_def]
    rw [deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s),
      deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g₀ g₀,
      reindexCoefficientInputSlots_sub (I := I) (M := M) g₀ _ _ ρA,
      reindexCoefficientInputSlots_sub (I := I) (M := M) g₀ _ _ ρAT]
    abel
  have hj2 : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 4
      (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)) (δ := δ) (δ' := δ') :=
    DifferentialGeometry.Analysis.Spectral.deTurckMetricPrincipalDefectTotal_metricPerturbationPath_jointSmooth (I := I) (M := M) g₀ T T' hδ hδ'
  have hjdev : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 4 Ψdev
      (δ := δ) (δ' := δ') := by
    have hconst : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I z) p.1
          ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection p.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
      (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection.contMDiff.comp_contMDiffOn
        contMDiffOn_fst
    have hj2' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I z) p.1
          ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)).toSection p.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
      have h := hj2
      rw [linearizedRicciCovariantJetJointSmoothness] at h
      exact h
    have hsub := jointTotalSpaceRS_sub (I := I) (r := 4) (s := 2)
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
      (fun p : M × ℝ => (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)).toSection p.1)
      (fun p : M × ℝ => (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection p.1)
      hj2' hconst
    refine hsub.congr (fun p _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)
      (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I z) p.1 t) ?_
    simp only [hΨdev_def]
    rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  set Pdev : SmoothCcTensor g₀ 4 2 := pathIntegralCoeffField (I := I) (M := M) g₀ 4 2 Ψdev
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjdev with hPdev_def
  have hc2tot : ∀ x : M, ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
        ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t)).toSection x))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    intro x
    have h := hj2
    rw [linearizedRicciCovariantJetJointSmoothness] at h
    exact jointContMDiff_toModel_continuous_slice (I := I) g₀ 4 2
      (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) h x
  have hcdev : ∀ x : M, ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Ψdev t).toSection x))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) := fun x =>
    jointContMDiff_toModel_continuous_slice (I := I) g₀ 4 2 Ψdev
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hjdev x
  have heq : deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T T'
      (lt_of_le_of_lt hδ_le hδ₀) hδ (lt_of_le_of_lt hδ'_le hδ₀) hδ'
      - deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀ = Pdev := by
    have hPeq : deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T T'
        (lt_of_le_of_lt hδ_le hδ₀) hδ (lt_of_le_of_lt hδ'_le hδ₀) hδ' =
        pathIntegralCoeffField (I := I) (M := M) g₀ 4 2
          (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj2 := rfl
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    have hsub : ∀ a b : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x,
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (a - b) =
          DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel a -
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel b :=
      fun a b => (tensorRSSpaceContinuousLinearEquiv (I := I) 4 2 x).map_sub a b
    apply (show Function.Injective (fun T : TensorRSSpace _ _ I _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective)
    change DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
        ((deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T T'
          (lt_of_le_of_lt hδ_le hδ₀) hδ (lt_of_le_of_lt hδ'_le hδ₀) hδ'
        - deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x) =
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Pdev.toSection x)
    rw [show (deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T T'
          (lt_of_le_of_lt hδ_le hδ₀) hδ (lt_of_le_of_lt hδ'_le hδ₀) hδ'
        - deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x =
        (deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T T'
          (lt_of_le_of_lt hδ_le hδ₀) hδ (lt_of_le_of_lt hδ'_le hδ₀) hδ').toSection x
        - (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x from by
      rw [SmoothCcTensor.toSection_sub]; rfl]
    rw [hsub, hPeq, hPdev_def,
      DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.pathIntegralCoeffField_toModel
        (I := I) (M := M) g₀ 4 2
          (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj2 x,
      DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.pathIntegralCoeffField_toModel
        (I := I) (M := M) g₀ 4 2 Ψdev
          (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjdev x]
    have hint : IntervalIntegrable (fun t : ℝ =>
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
          ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t)).toSection x))
        MeasureTheory.volume 0 1 :=
      ((hc2tot x).mono hSI).intervalIntegrable
    rw [show (∫ t in (0:ℝ)..1, DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Ψdev t).toSection x)) =
        ∫ t in (0:ℝ)..1,
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
            ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t)).toSection x)
          - DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
            ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x)) from
      intervalIntegral.integral_congr (fun t _ => by
        simp only [hΨdev_def]
        rw [show ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t))
            - deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x =
            (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t)).toSection x
            - (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x from by
          rw [SmoothCcTensor.toSection_sub]; rfl]
        rw [hsub])]
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
  refine ⟨?_, ?_⟩
  · intro x
    rw [heq, hPdev_def]
    have hmaxβ_nn : (0 : ℝ) ≤ max βT βT' := le_trans hβT_nn (le_max_left _ _)
    have hcb_nn : (0 : ℝ) ≤ Real.sqrt Sco * (dim / (1 - δ₀)) * max βT βT' :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (div_nonneg hdim_nn (le_of_lt h1δ₀))) hmaxβ_nn
    have hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x ((Ψdev t).toSection x)) ≤
          Real.sqrt Sco * (dim / (1 - δ₀)) * max βT βT' := by
      intro t ht
      set g₁ := metricPerturbationPath (I := I) g₀ T T' hδ hδ' t with hg₁_def
      have hTH0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((traceHessianCoeff (I := I) (M := M) g₀ g₁
            - traceHessianCoeff (I := I) (M := M) g₀ g₀).toSection x) ≤
          CTH 0 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁).toSection x) := by
        have h := hCTH g₁ 0 x
        simpa only [Nat.zero_add, Nat.add_zero, Finset.sum_range_one, CovariantGradient.iteratedCovGrad_zero] using h
      have hR0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
            - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀).toSection x) ≤
          CR 0 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁).toSection x) := by
        have h := hCR g₁ 0 x
        simpa only [Nat.zero_add, Nat.add_zero, Finset.sum_range_one, CovariantGradient.iteratedCovGrad_zero] using h
      have hdev := deTurckMetricPrincipalDefectTotal_deviation_riemannianFiberNormSq_le
        (I := I) (M := M) g₀ g₁ (CTH 0) (CR 0) x hTH0 hR0
      have hslot := metricPerturbationPath_inverseMetricDifferenceSlotCoefficient_riemannianFiberNormSq_le
        (I := I) (M := M) g₀ hδ₀ hδ₀_nn T T' hδ_le hδ hδ'_le hδ'
          hβT_nn hβT'_nn hβT hβT' t ht x
      have hdev' : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((Ψdev t).toSection x) ≤
          Sco * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁).toSection x) := by
        simpa only [hΨdev_def, hSco_def] using hdev
      have hmul := mul_le_mul_of_nonneg_left hslot hSco_nn
      have hc2 : (Real.sqrt Sco * (dim / (1 - δ₀)) * max βT βT') ^ 2 =
          Sco * ((Module.finrank ℝ E : ℝ) * (max βT βT' / (1 - δ₀))) ^ 2 := by
        rw [show (Real.sqrt Sco * (dim / (1 - δ₀)) * max βT βT') ^ 2 =
            Real.sqrt Sco ^ 2 *
              ((Module.finrank ℝ E : ℝ) * (max βT βT' / (1 - δ₀))) ^ 2 from by
              rw [hdim_def]
              ring,
          Real.sq_sqrt hSco_nn]
      have hbound : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((Ψdev t).toSection x) ≤
          (Real.sqrt Sco * (dim / (1 - δ₀)) * max βT βT') ^ 2 :=
        hdev'.trans (hmul.trans_eq hc2.symm)
      calc Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
            ((Ψdev t).toSection x))
          ≤ Real.sqrt ((Real.sqrt Sco * (dim / (1 - δ₀)) * max βT βT') ^ 2) :=
            Real.sqrt_le_sqrt hbound
        _ = Real.sqrt Sco * (dim / (1 - δ₀)) * max βT βT' := Real.sqrt_sq hcb_nn
    exact Tensor.CovGrad.Parametric.riemannianFiberNormSq_pathIntegralCoeffField_le_sq (I := I) (M := M) g₀ 4 2 Ψdev
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjdev x
      (Real.sqrt Sco * (dim / (1 - δ₀)) * max βT βT')
      ((hcdev x).mono (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)) hsup
  · rw [heq, hPdev_def]
    have hjet : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (Ψdev s)‖ ^ 2) ≤
          Real.sqrt Γsq ^ 2 := by
      intro s hs
      rw [Real.sq_sqrt hΓsq_nn]
      set g₁ := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s with hg₁_def
      set DTHs : SmoothCcTensor g₀ 4 2 :=
        traceHessianCoeff (I := I) (M := M) g₀ g₁
          - traceHessianCoeff (I := I) (M := M) g₀ g₀ with hDTHs_def
      set DRs : SmoothCcTensor g₀ 4 2 :=
        ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
          - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀ with hDRs_def
      have hs1 : (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (Ψdev s)‖ ^ 2) ≤
          2 * (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA
              + reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT)‖ ^ 2)
          + 2 * (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (DRs + DRs)‖ ^ 2) := by
        have h := Finset.sum_le_sum (f := fun i => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (Ψdev s)‖ ^ 2)
          (g := fun i => 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
              (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA
                + reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT)‖ ^ 2
            + 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (DRs + DRs)‖ ^ 2)
          (s := Finset.range (a + 1)) (fun i _ => by
            rw [hdev_eq s, iteratedCovGrad_sub]
            exact norm_sq_sub_le _ _)
        calc (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (Ψdev s)‖ ^ 2)
            ≤ ∑ i ∈ Finset.range (a + 1),
              (2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
                  (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA
                    + reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT)‖ ^ 2
                + 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (DRs + DRs)‖ ^ 2) := h
          _ = 2 * (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
                (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA
                  + reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT)‖ ^ 2)
              + 2 * (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
                (DRs + DRs)‖ ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      have hAB := jetTowerSum_add_le (I := I) g₀ 4 2 (a + 1)
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA)
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT)
      have hCC := jetTowerSum_add_le (I := I) g₀ 4 2 (a + 1) DRs DRs
      have hAeq : (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA)‖ ^ 2) =
          ∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DTHs‖ ^ 2 :=
        Finset.sum_congr rfl (fun i _ => norm_sq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 2 DTHs ρA i)
      have hATeq : (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT)‖ ^ 2) =
          ∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DTHs‖ ^ 2 :=
        Finset.sum_congr rfl (fun i _ => norm_sq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 2 DTHs ρAT i)
      have hDTHsum : (∑ i ∈ Finset.range (a + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DTHs‖ ^ 2) ≤
          ∑ i ∈ Finset.range (a + 1), DTH i :=
        Finset.sum_le_sum (fun i hi => by
          rw [hDTHs_def, hg₁_def]
          exact hDTH T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) s hs)
      have hDRsum : (∑ i ∈ Finset.range (a + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DRs‖ ^ 2) ≤
          ∑ i ∈ Finset.range (a + 1), DR i :=
        Finset.sum_le_sum (fun i hi => by
          rw [hDRs_def, hg₁_def]
          exact hDR T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) s hs)
      rw [hAeq, hATeq] at hAB
      rw [hΓsq_def]
      linarith only [hs1, hAB, hCC, hDTHsum, hDRsum]
    exact pathIntegralCoeffField_jetL2_tower_le (I := I) g₀ 4 a Ψdev hSI hSopen hjdev
      hjet

theorem deTurckSmoothRemainderDiff_covariantJet_coeffC0_jetL2_fibreWeighted_ballUniform_of_symm
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀_nn : 0 ≤ δ₀) :
    ∃ ΛC Γ : ℝ, 0 ≤ ΛC ∧ 0 ≤ Γ ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x w
            v)
        {βT βT' : ℝ} (_hβT_nn : 0 ≤ βT) (_hβT'_nn : 0 ≤ βT')
        (_hβT : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) βT)
        (_hβT' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
          βT'),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∃ (C₀ : SmoothCcTensor g₀ 2 2) (C₁ : SmoothCcTensor g₀ 3 2) (C₂ : SmoothCcTensor g₀ 4 2),
          (deTurckSmoothRemainder (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ -
              deTurckSmoothRemainder (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ') =
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 C₀
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 C₁
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T')) +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 C₂
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x (C₀.toSection x) ≤ ΛC ^ 2) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x (C₁.toSection x) ≤ ΛC ^ 2) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (C₂.toSection x) ≤
            (ΛC * max βT βT') ^ 2) ∧
          (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ^ 2) ≤ Γ ^ 2 ∧
          (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i C₁‖ ^ 2) ≤ Γ ^ 2 ∧
          (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i C₂‖ ^ 2) ≤ Γ ^ 2 := by
  classical
  obtain ⟨K₀, hK₀fold⟩ :=
    exists_deTurckMetricPrincipalDefectTotal_background_curvatureContraction_of_symm (I := I) (M := M) g₀
  obtain ⟨ΛA, ΓA, hΛA_nn, hΓA_nn, harm⟩ :=
    deTurckRHSCovariantTermDifference_covariantJet_canonicalTop_coeffC0_jetL2_ballUniform_of_symm
      (I := I) g₀ g_bg a ha_super hR hδ₀
  obtain ⟨cD, ΓD, hcD_nn, hΓD_nn, hdev⟩ :=
    deTurckPhiTotPathIntegral_deviation_fibreWeighted_jetL2_ballUniform
      (I := I) g₀ a ha_super hR hδ₀ hδ₀_nn
  obtain ⟨ΛK, hΛK_nn, hΛK⟩ :=
    Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 2 K₀
  set ΓK : ℝ := Real.sqrt (∑ i ∈ Finset.range (a + 1),
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i K₀‖ ^ 2) with hΓK_def
  have hΓK_nn : 0 ≤ ΓK := Real.sqrt_nonneg _
  have hΓKjet : (∑ i ∈ Finset.range (a + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i K₀‖ ^ 2) ≤ ΓK ^ 2 := by
    rw [hΓK_def, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have hsq_mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → s ^ 2 ≤ t ^ 2 := by
    intro s t hs hst
    nlinarith
  refine ⟨max (Real.sqrt (2 * ΛA ^ 2 + 2 * Real.sqrt ΛK ^ 2)) (max ΛA cD),
    max (Real.sqrt (2 * ΓA ^ 2 + 2 * ΓK ^ 2)) (max ΓA ΓD),
    le_trans (Real.sqrt_nonneg _) (le_max_left _ _),
    le_trans (Real.sqrt_nonneg _) (le_max_left _ _), ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTsymm hT'symm βT βT' hβT_nn hβT'_nn hβT hβT'
    hTball hT'ball
  obtain ⟨C₀, C₁, hidTerm, hC₀sup, hC₁sup, hC₀jet, hC₁jet⟩ :=
    harm T T' hδ_le hδ hδ'_le hδ' hTsymm hT'symm hTball hT'ball
  obtain ⟨hdevsup, hdevjet⟩ :=
    hdev T T' hδ_le hδ hδ'_le hδ' hβT_nn hβT'_nn hβT hβT' hTball hT'ball
  have hSsymm : ∀ (x : M) (v w : TangentSpace I x),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (T - T') x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀
        (T - T') x w v := by
    intro x v w
    rw [Intrinsic.MetricRealization.Perturbation.ccTensorBilin_sub, Intrinsic.MetricRealization.Perturbation.ccTensorBilin_sub, hTsymm x v w, hT'symm x v w]
  have hKfold := hK₀fold (T - T') hSsymm
  have hKfold' : OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T')) -
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient
          (I := I) (M := M) g₀ g₀)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T')) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 K₀
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) := by
    rw [← OperatorField.Basic.Spectral.operatorFieldApplication_sub_left]
    exact hKfold
  have hlift : DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (T - T') =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient
          (I := I) (M := M) g₀ g₀)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T')) := by
    apply smoothCcTensor_ext_of_unitModel
    intro x
    apply ContinuousMultilinearMap.ext
    intro v
    exact
      Tensor.CovGrad.Metric.rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace
        (I := I) (M := M) g₀ (T - T') x v
  refine ⟨C₀ + K₀, C₁,
    deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T T'
        (lt_of_le_of_lt hδ_le hδ₀) hδ (lt_of_le_of_lt hδ'_le hδ₀) hδ'
      - deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [deTurckSmoothRemainderDiff_eq_termDiff_sub_connLapDiff (I := I) g₀ g_bg T T'
      (lt_of_le_of_lt hδ_le hδ₀) hδ (lt_of_le_of_lt hδ'_le hδ₀) hδ', hidTerm, hlift,
      OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left, ← hKfold']
    abel
  · intro x
    have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x (K₀.toSection x) ≤
        Real.sqrt ΛK ^ 2 := by
      rw [Real.sq_sqrt hΛK_nn]
      exact hΛK x
    exact (covariantJetCoeffSum_riemannianFiberNormSq_le (I := I) g₀ C₀ K₀ ΛA (Real.sqrt ΛK) x (hC₀sup x) h1).trans
      (hsq_mono _ _ (Real.sqrt_nonneg _) (le_max_left _ _))
  · intro x
    exact (hC₁sup x).trans
      (hsq_mono _ _ hΛA_nn (le_trans (le_max_left ΛA cD) (le_max_right _ _)))
  · intro x
    have hm_nn : 0 ≤ max βT βT' := le_trans hβT_nn (le_max_left _ _)
    refine (hdevsup x).trans (hsq_mono _ _ (mul_nonneg hcD_nn hm_nn) ?_)
    exact mul_le_mul_of_nonneg_right
      (le_trans (le_max_right ΛA cD) (le_max_right _ _)) hm_nn
  · calc (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i (C₀ + K₀)‖ ^ 2)
        ≤ 2 * (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ^ 2) +
            2 * (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i K₀‖ ^ 2) :=
          jetTowerSum_add_le (I := I) g₀ 2 2 (a + 1) C₀ K₀
      _ ≤ 2 * ΓA ^ 2 + 2 * ΓK ^ 2 := by linarith [hC₀jet, hΓKjet]
      _ ≤ (max (Real.sqrt (2 * ΓA ^ 2 + 2 * ΓK ^ 2)) (max ΓA ΓD)) ^ 2 := by
          have hs : Real.sqrt (2 * ΓA ^ 2 + 2 * ΓK ^ 2) ^ 2 = 2 * ΓA ^ 2 + 2 * ΓK ^ 2 :=
            Real.sq_sqrt (by positivity)
          have hle : Real.sqrt (2 * ΓA ^ 2 + 2 * ΓK ^ 2) ≤
              max (Real.sqrt (2 * ΓA ^ 2 + 2 * ΓK ^ 2)) (max ΓA ΓD) := le_max_left _ _
          nlinarith only [hs, hle, Real.sqrt_nonneg (2 * ΓA ^ 2 + 2 * ΓK ^ 2)]
  · exact hC₁jet.trans
      (hsq_mono _ _ hΓA_nn (le_trans (le_max_left ΓA ΓD) (le_max_right _ _)))
  · exact hdevjet.trans
      (hsq_mono _ _ hΓD_nn (le_trans (le_max_right ΓA ΓD) (le_max_right _ _)))

theorem deTurckPhiZero_jointSmooth (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => (-2 : ℝ) • linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' s
        + (deTurckLieCoeffField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
          + lieCorrectionZeroField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)) (δ := δ) (δ' := δ') :=
  linearizedRicciCovariantJetJointSmoothness_smul_add (I := I) (M := M) g₀ 2 (-2 : ℝ) _ _
    (linearizedRicci_orderZeroField_jointSmooth (I := I) g₀ T T' hδ hδ')
    (deTurckLieCoeffField_add_deTurckLieRemainderField_metricPerturbationPath_jointSmooth (I := I) g₀ T T' hδ
      hδ' g_bg)

theorem deTurckPhiOne_jointSmooth (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 3
      (fun s => (-2 : ℝ) • linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' s
        + deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) (δ := δ) (δ' := δ') :=
  linearizedRicciCovariantJetJointSmoothness_smul_add (I := I) (M := M) g₀ 3 (-2 : ℝ) _ _
    (linearizedRicci_firstOrderField_jointSmooth (I := I) g₀ T T' hδ hδ')
    (deTurckLieFirstOrderCoeff_metricPerturbationPath_jointSmooth (I := I) g₀ T T' hδ hδ' g_bg)

noncomputable def deTurckPhiZeroPathIntegral (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    SmoothCcTensor g₀ 2 2 :=
  pathIntegralCoeffField (I := I) (M := M) g₀ 2 2
    (fun s => (-2 : ℝ) • linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' s
      + (deTurckLieCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
        + lieCorrectionZeroField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg))
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) metricPerturbationPathDomain_isOpen
    (by rw [Set.uIcc_of_le zero_le_one]; exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)
    (deTurckPhiZero_jointSmooth (I := I) (M := M) g₀ g_bg T T' hδ hδ')

noncomputable def deTurckPhiOnePathIntegral (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    SmoothCcTensor g₀ 3 2 :=
  pathIntegralCoeffField (I := I) (M := M) g₀ 3 2
    (fun s => (-2 : ℝ) • linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' s
      + deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) metricPerturbationPathDomain_isOpen
    (by rw [Set.uIcc_of_le zero_le_one]; exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)
    (deTurckPhiOne_jointSmooth (I := I) (M := M) g₀ g_bg T T' hδ hδ')

theorem deTurckRHSCovariantTermDifference_eq_pathIntegralCoeff_triple_of_symm
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x w v)
    (hT'symm : ∀ (x : M) (v w : TangentSpace I x),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x w v) :
    deTurckRHSTerm (I := I) g₀ g_bg T hδ_lt hδ -
        deTurckRHSTerm (I := I) g₀ g_bg T' hδ'_lt hδ' =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
          (deTurckPhiZeroPathIntegral (I := I) (M := M) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ')
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
          (deTurckPhiOnePathIntegral (I := I) (M := M) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ')
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T')) +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T T' hδ_lt hδ hδ'_lt hδ')
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T')) := by
  classical
  have hSsymm : ∀ (x : M) (v w : TangentSpace I x),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (T - T') x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀
        (T - T') x w v := by
    intro x v w
    rw [Intrinsic.MetricRealization.Perturbation.ccTensorBilin_sub (I := I) (M := M) g₀ T T' x v w,
      Intrinsic.MetricRealization.Perturbation.ccTensorBilin_sub (I := I) (M := M) g₀ T T' x w v, hTsymm x v w, hT'symm x v w]
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ) (δ' := δ') := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt
  have hSopen : IsOpen (metricPerturbationPathDomain (δ := δ) (δ' := δ')) := metricPerturbationPathDomain_isOpen
  set Ψ₀ : ℝ → SmoothCcTensor g₀ 2 2 := fun s =>
    (-2 : ℝ) • linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' s
      + (deTurckLieCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
        + lieCorrectionZeroField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) with hΨ₀def
  set Ψ₁ : ℝ → SmoothCcTensor g₀ 3 2 := fun s =>
    (-2 : ℝ) • linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' s
      + deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg with hΨ₁def
  set Ψ₂ : ℝ → SmoothCcTensor g₀ 4 2 := fun s =>
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) with hΨ₂def
  have hj0 : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2 Ψ₀ (δ := δ) (δ' := δ') := by
    rw [hΨ₀def]
    exact linearizedRicciCovariantJetJointSmoothness_smul_add (I := I) (M := M) g₀ 2 (-2 : ℝ) _ _
      (linearizedRicci_orderZeroField_jointSmooth (I := I) g₀ T T' hδ hδ')
      (deTurckLieCoeffField_add_deTurckLieRemainderField_metricPerturbationPath_jointSmooth (I := I) g₀ T T' hδ
        hδ' g_bg)
  have hj1 : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 3 Ψ₁ (δ := δ) (δ' := δ') := by
    rw [hΨ₁def]
    exact linearizedRicciCovariantJetJointSmoothness_smul_add (I := I) (M := M) g₀ 3 (-2 : ℝ) _ _
      (linearizedRicci_firstOrderField_jointSmooth (I := I) g₀ T T' hδ hδ')
      (deTurckLieFirstOrderCoeff_metricPerturbationPath_jointSmooth (I := I) g₀ T T' hδ hδ' g_bg)
  have hj2 : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 4 Ψ₂ (δ := δ) (δ' := δ') := by
    rw [hΨ₂def]
    exact DifferentialGeometry.Analysis.Spectral.deTurckMetricPrincipalDefectTotal_metricPerturbationPath_jointSmooth (I := I) (M := M) g₀ T T' hδ hδ'
  have hc0 : ∀ x : M, ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Ψ₀ t).toSection x))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) := fun x =>
    jointContMDiff_toModel_continuous_slice (I := I) g₀ 2 2 Ψ₀
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hj0 x
  have hc1 : ∀ x : M, ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Ψ₁ t).toSection x))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) := fun x =>
    jointContMDiff_toModel_continuous_slice (I := I) g₀ 3 2 Ψ₁
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hj1 x
  have hc2 : ∀ x : M, ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Ψ₂ t).toSection x))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) := fun x =>
    jointContMDiff_toModel_continuous_slice (I := I) g₀ 4 2 Ψ₂
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hj2 x
  have hPi0 : deTurckPhiZeroPathIntegral (I := I) (M := M) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' =
      pathIntegralCoeffField (I := I) (M := M) g₀ 2 2 Ψ₀
        (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj0 := rfl
  have hPi1 : deTurckPhiOnePathIntegral (I := I) (M := M) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' =
      pathIntegralCoeffField (I := I) (M := M) g₀ 3 2 Ψ₁
        (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj1 := rfl
  have hPitop : deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T T' hδ_lt hδ hδ'_lt hδ' =
      pathIntegralCoeffField (I := I) (M := M) g₀ 4 2 Ψ₂
        (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj2 := rfl
  rw [hPi0, hPi1, hPitop]
  apply smoothCcTensor_ext_of_unitModel
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  let vt : Fin 2 → TangentSpace I x := fun i =>
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)
  set g₁ := tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ with hg₁
  set g₁' := tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ' with hg₁'
  rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_sub (I := I) g₀ 2 _ _ x, sub_apply]
  rw [show (unitModel (I := I) (M := M) g₀ 2
        (deTurckRHSTerm (I := I) g₀ g_bg T hδ_lt hδ) x) v =
      Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg g₁ x (vt 0) (vt 1) from
    unitModel_of_deTurckRHSSection_realize (I := I) g₀ g_bg T hδ_lt hδ
      (deTurckRHSTerm (I := I) g₀ g_bg T hδ_lt hδ) rfl x v]
  rw [show (unitModel (I := I) (M := M) g₀ 2
        (deTurckRHSTerm (I := I) g₀ g_bg T' hδ'_lt hδ') x) v =
      Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg g₁' x (vt 0) (vt 1) from
    unitModel_of_deTurckRHSSection_realize (I := I) g₀ g_bg T' hδ'_lt hδ'
      (deTurckRHSTerm (I := I) g₀ g_bg T' hδ'_lt hδ') rfl x v]
  have hsplit : ∀ (g : SmoothRiemannianMetric I M),
      Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg g x (vt 0) (vt 1) =
        ((-2 : ℝ) • ricciTensor (I := I) g x (vt 0) (vt 1)) +
          Parabolic.DeTurckRicci.RHS.lieDerivMetricClm (I := I) g
            (deTurckVF (I := I) (Parabolic.DeTurckRicci.RHS.smoothRiemannianMetricToInfty (I := I) g)
              (Parabolic.DeTurckRicci.RHS.smoothRiemannianMetricToInfty (I := I) g_bg)) x (vt 0) (vt 1) := by
    intro g
    rw [Parabolic.DeTurckRicci.RHS.deTurckRicciRHS, add_apply, add_apply,
      smul_apply, smul_apply]
    rfl
  rw [hsplit g₁, hsplit g₁']
  rw [show ((-2 : ℝ) • ricciTensor (I := I) g₁ x (vt 0) (vt 1) +
          Parabolic.DeTurckRicci.RHS.lieDerivMetricClm (I := I) g₁
            (deTurckVF (I := I) (Parabolic.DeTurckRicci.RHS.smoothRiemannianMetricToInfty (I := I) g₁)
              (Parabolic.DeTurckRicci.RHS.smoothRiemannianMetricToInfty (I := I) g_bg)) x (vt 0) (vt 1)) -
        ((-2 : ℝ) • ricciTensor (I := I) g₁' x (vt 0) (vt 1) +
          Parabolic.DeTurckRicci.RHS.lieDerivMetricClm (I := I) g₁'
            (deTurckVF (I := I) (Parabolic.DeTurckRicci.RHS.smoothRiemannianMetricToInfty (I := I) g₁')
              (Parabolic.DeTurckRicci.RHS.smoothRiemannianMetricToInfty (I := I) g_bg)) x (vt 0) (vt 1)) =
      ((-2 : ℝ) • (ricciTensor (I := I) g₁ x (vt 0) (vt 1) -
          ricciTensor (I := I) g₁' x (vt 0) (vt 1))) +
        (Parabolic.DeTurckRicci.RHS.lieDerivMetricClm (I := I) g₁
            (deTurckVF (I := I) (Parabolic.DeTurckRicci.RHS.smoothRiemannianMetricToInfty (I := I) g₁)
              (Parabolic.DeTurckRicci.RHS.smoothRiemannianMetricToInfty (I := I) g_bg)) x (vt 0) (vt 1) -
          Parabolic.DeTurckRicci.RHS.lieDerivMetricClm (I := I) g₁'
            (deTurckVF (I := I) (Parabolic.DeTurckRicci.RHS.smoothRiemannianMetricToInfty (I := I) g₁')
              (Parabolic.DeTurckRicci.RHS.smoothRiemannianMetricToInfty (I := I) g_bg)) x (vt 0) (vt 1)) from by
    simp only [smul_sub]; ring]
  rw [hg₁, hg₁']
  rw [ricciTensor_realized_sub_eq_integral_linearizedRicci (I := I) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' x (vt 0) (vt 1)]
  rw [lieDerivMetricClm_realized_sub_eq_integral_linearizedDeTurckLie (I := I) g₀ g_bg T T'
    hδ_lt hδ hδ'_lt hδ' x (vt 0) (vt 1)]
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add
      ((DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.linearizedRicciAt_intervalIntegrable
      (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (vt 0) (vt 1)).const_mul (-2 : ℝ))
    (linearizedDeTurckLieAt_intervalIntegrable (I := I) g₀ g_bg T T'
      hδ_lt hδ hδ'_lt hδ' x (vt 0) (vt 1))]
  have hintegrand : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc (0 : ℝ) 1 →
      (-2 : ℝ) * linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (vt 0) (vt 1) s
        + linearizedDeTurckLieAt (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x (vt 0) (vt 1) s =
      unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 (Ψ₀ s)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))) x v
        + unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 (Ψ₁ s)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))) x v
        + unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 (Ψ₂ s)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x v := by
    rw [MeasureTheory.ae_iff]
    have hnull : MeasureTheory.volume ({1} : Set ℝ) = 0 := by simp
    refine MeasureTheory.measure_mono_null (fun s hs => ?_) hnull
    rw [Set.mem_ofPred_eq, Classical.not_imp] at hs
    obtain ⟨hsmem, hsneq⟩ := hs
    rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hsmem
    rw [Set.mem_singleton_iff]
    by_contra hne
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hsmem.1, lt_of_le_of_ne hsmem.2 hne⟩
    refine hsneq ?_
    have hRid : linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (vt 0) (vt 1) s =
        unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
              (linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' s)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))
            + OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
              (linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' s)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))
            + OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
              (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x v := by
      obtain ⟨_, _, _, hident, _, _⟩ :=
        (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.exists_correctionFieldChristoffelConst
          (I := I) g₀ T T' hδ hδ').choose_spec.choose_spec
      exact hident hTsymm hT'symm s hsIoo x v hδ_lt hδ'_lt
    have hLid := linearizedDeTurckLieAt_eq_covariantJet_of_symm (I := I) (M := M)
      g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' hSsymm hsIoo x v
    have hRid' : linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (vt 0) (vt 1) s =
        unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
            (linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))) x v
          + unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
            (linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))) x v
          + unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x v := by
      rw [hRid, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply]
    have hLid' : linearizedDeTurckLieAt (I := I) g₀ g_bg T T'
          hδ_lt hδ hδ'_lt hδ' x (vt 0) (vt 1) s =
        unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
            (deTurckLieCoeffField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
              + lieCorrectionZeroField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))) x v
          + unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
            (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))) x v
          + unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (deTurckLieSecondOrderPrincipalCoeff (I := I) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x v := by
      rw [hLid, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply]
    have e0 : unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 (Ψ₀ s)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))) x v =
        (-2 : ℝ) * unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
            (linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))) x v
          + unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
            (deTurckLieCoeffField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
              + lieCorrectionZeroField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))) x v := by
      simp only [hΨ₀def]
      rw [OperatorField.Basic.Spectral.operatorFieldApplication_add_left, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply,
        OperatorField.Basic.Spectral.operatorFieldApplication_smul_left,
        DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_smul, smul_apply,
        smul_eq_mul]
    have e1 : unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 (Ψ₁ s)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))) x v =
        (-2 : ℝ) * unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
            (linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))) x v
          + unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
            (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))) x v := by
      simp only [hΨ₁def]
      rw [OperatorField.Basic.Spectral.operatorFieldApplication_add_left, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply,
        OperatorField.Basic.Spectral.operatorFieldApplication_smul_left,
        DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_smul, smul_apply,
        smul_eq_mul]
    have e2 : unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 (Ψ₂ s)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x v =
        (-2 : ℝ) * unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x v
          + unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (deTurckLieSecondOrderPrincipalCoeff (I := I) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x v := by
      simp only [hΨ₂def]
      rw [deTurckMetricPrincipalDefectTotal_metricPerturbationPath_eq_neg_two_smul (I := I) (M := M)
        g₀ T T' hδ hδ' s]
      rw [OperatorField.Basic.Spectral.operatorFieldApplication_add_left, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply,
        OperatorField.Basic.Spectral.operatorFieldApplication_smul_left,
        DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_smul, smul_apply,
        smul_eq_mul]
    rw [hRid', hLid', e0, e1, e2]
    ring
  rw [intervalIntegral.integral_congr_ae hintegrand]
  have hI0 : IntervalIntegrable (fun s : ℝ => unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 (Ψ₀ s)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))) x v) MeasureTheory.volume 0 1 :=
    covariantJet_unitModel_operatorFieldApplication_intervalIntegrable_tame (I := I) g₀ 2 Ψ₀
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) hSI hc0 x v
  have hI1 : IntervalIntegrable (fun s : ℝ => unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 (Ψ₁ s)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))) x v) MeasureTheory.volume 0 1 :=
    covariantJet_unitModel_operatorFieldApplication_intervalIntegrable_tame (I := I) g₀ 3 Ψ₁
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T')) hSI hc1 x v
  have hI2 : IntervalIntegrable (fun s : ℝ => unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 (Ψ₂ s)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x v) MeasureTheory.volume 0 1 :=
    covariantJet_unitModel_operatorFieldApplication_intervalIntegrable_tame (I := I) g₀ 4 Ψ₂
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T')) hSI hc2 x v
  rw [intervalIntegral.integral_add (hI0.add hI1) hI2, intervalIntegral.integral_add hI0 hI1]
  have he0 := pathIntegralCoeffField_operatorFieldApplication_eq (I := I) (M := M) g₀ 2 2 Ψ₀
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj0 hc0 x v
  have he1 := pathIntegralCoeffField_operatorFieldApplication_eq (I := I) (M := M) g₀ 3 2 Ψ₁
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj1 hc1 x v
  have he2 := pathIntegralCoeffField_operatorFieldApplication_eq (I := I) (M := M) g₀ 4 2 Ψ₂
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj2 hc2 x v
  rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply, he0, he1, he2]

end DifferentialGeometry.Analysis.Spectral

end

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (
  riemannianFiberNormSq riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem ccTensorContract_l2_twoTerm_mixed_orderUniform_le
    (g₀ : SmoothRiemannianMetric I M) (b₀ s₀ a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : ℕ), q ≤ a →
      ∀ (Φ : SmoothCcTensor g₀ b₀ s₀) (W : SmoothCcTensor g₀ 0 b₀) (ΛΦ ΛW : ℝ),
        0 ≤ ΛΦ → 0 ≤ ΛW →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ b₀ s₀ x (Φ.toSection x) ≤ ΛΦ ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 b₀ x (W.toSection x) ≤ ΛW ^ 2) →
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s₀ q
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ s₀ Φ W)‖ ^ 2 ≤
          C * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2
              + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2) := by
  classical
  set Kf : ℕ → ℝ := fun k => (ccTensorContract_topOrder_l2_twoTerm_mixed_le (I := I) g₀ b₀
    s₀ k).choose
    with hKf_def
  have hKf_nn : ∀ k, 0 ≤ Kf k := fun k =>
    (ccTensorContract_topOrder_l2_twoTerm_mixed_le (I := I) g₀ b₀ s₀ k).choose_spec.1
  have hKf_spec : ∀ k, ∀ (Φ : SmoothCcTensor g₀ b₀ s₀) (W : SmoothCcTensor g₀ 0 b₀) (ΛΦ ΛW : ℝ),
        0 ≤ ΛΦ → 0 ≤ ΛW →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ b₀ s₀ x (Φ.toSection x) ≤ ΛΦ ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 b₀ x (W.toSection x) ≤ ΛW ^ 2) →
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s₀ k
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ s₀ Φ W)‖ ^ 2 ≤
          Kf k * (ΛW ^ 2 * ∑ i ∈ Finset.range (k + 1),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2
              + ΛΦ ^ 2 * ∑ l ∈ Finset.range (k + 1),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2) := fun k =>
    (ccTensorContract_topOrder_l2_twoTerm_mixed_le (I := I) g₀ b₀ s₀ k).choose_spec.2
  refine ⟨(Finset.range (a + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero a)) Kf,
    le_trans (hKf_nn 0) (Finset.le_sup' Kf (Finset.mem_range.mpr (Nat.succ_pos a))), ?_⟩
  intro q hq Φ W ΛΦ ΛW hΛΦ hΛW hΦsup hWsup
  have hqmem : q ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
  have hKq_le : Kf q ≤
      (Finset.range (a + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero a)) Kf :=
    Finset.le_sup' Kf hqmem
  refine le_trans (hKf_spec q Φ W ΛΦ ΛW hΛΦ hΛW hΦsup hWsup) ?_
  refine mul_le_mul_of_nonneg_right hKq_le ?_
  have h1 : 0 ≤ ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2 := by positivity
  have h2 : 0 ≤ ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2 := by positivity
  linarith

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
theorem ccTensorBilinSymm_metricCauchySchwarzBound_le_sobolevHsNorm_lossy_order
    (g₀ : SmoothRiemannianMetric I M) (m : ℕ)
    (h_lossy : 2 * Module.finrank ℝ E + 4 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : SmoothCcTensor g₀ 0 2),
      DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
        (C * ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) T‖) := by
  classical
  set kE : ℕ := Module.finrank ℝ E / 2 + 1 with hkE_def
  have hkE_super : 2 * kE > Module.finrank ℝ E + 2 * 0 := by
    rw [hkE_def]; omega
  have h4kEm : (4 * kE : ℕ) ≤ m := by
    rw [hkE_def]; omega
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    DifferentialGeometry.Analysis.Sobolev.tensorPouSobolevHilbert_embedding_Ck_gNorm
      (I := I) (M := M) g₀ 0 2 kE 0 hkE_super
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    tensorPouSobolevHsNorm_le_ccSpectralEmbed (I := I) (M := M) g₀ (2 * kE)
  refine ⟨C₁ * (C₂ + 1), by positivity, fun T => ?_⟩
  let : Bundle.RiemannianBundle
      (fun b : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 2
  have hupper : C₁ * ‖DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.toHs
        (g := g₀) (r := 0) (s := 2) (2 * kE) T‖ ≤
      (C₁ * (C₂ + 1)) * ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) T‖ := by
    have hstep2 : ‖DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.toHs
          (g := g₀) (r := 0) (s := 2) (2 * kE) T‖ =
        (DifferentialGeometry.Analysis.Sobolev.Tensor.tensorPouSobolevHsNorm (I := I) (M := M) g₀
          (2 * kE) T).toReal :=
      DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.tensorPouSobolevHilbert_norm_eq
        (I := I) (M := M) g₀ (2 * kE) T
    have hstep3 : (DifferentialGeometry.Analysis.Sobolev.Tensor.tensorPouSobolevHsNorm (I := I)
      (M := M) g₀ (2 * kE) T).toReal ≤
        C₂ * ‖ccSpectralEmbed (I := I) (M := M) g₀ ((2 * (2 * kE) : ℕ) : ℝ) T‖ := hC₂ T
    have hstep4 : ‖ccSpectralEmbed (I := I) (M := M) g₀ ((2 * (2 * kE) : ℕ) : ℝ) T‖ ≤
        ‖ccSpectralEmbed (I := I) (M := M) g₀ (m : ℝ) T‖ := by
      refine ccSpectralEmbed_norm_mono (I := I) (M := M) g₀ ?_ T
      have : (2 * (2 * kE) : ℕ) ≤ m := by omega
      exact_mod_cast this
    have hembed_eq : ccSpectralEmbed (I := I) (M := M) g₀ (m : ℝ) T =
        smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) T :=
      Tensor.SobolevScale.TensorHs.ext (funext (fun i => rfl))
    set Nm : ℝ := ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) T‖ with hNm_def
    have hNm_nn : 0 ≤ Nm := norm_nonneg _
    have hspec_le : ‖ccSpectralEmbed (I := I) (M := M) g₀ ((2 * (2 * kE) : ℕ) : ℝ) T‖ ≤ Nm := by
      rw [hNm_def, ← hembed_eq]; exact hstep4
    calc C₁ * ‖DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.toHs
            (g := g₀) (r := 0) (s := 2) (2 * kE) T‖
        = C₁ * (DifferentialGeometry.Analysis.Sobolev.Tensor.tensorPouSobolevHsNorm (I := I)
          (M := M) g₀ (2 * kE) T).toReal := by rw [hstep2]
      _ ≤ C₁ * (C₂ * ‖ccSpectralEmbed (I := I) (M := M) g₀ ((2 * (2 * kE) : ℕ) : ℝ) T‖) :=
          mul_le_mul_of_nonneg_left hstep3 hC₁_pos.le
      _ ≤ C₁ * (C₂ * Nm) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hspec_le hC₂_nn) hC₁_pos.le
      _ ≤ (C₁ * (C₂ + 1)) * Nm := by nlinarith [hNm_nn, hC₁_pos.le, hC₂_nn]
  have hfibre := fun x : M => le_trans (hC₁ T x) hupper
  intro x v w
  have hcs := Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_abs_le_fibreNorm_mul_sqrt (I := I) (M := M) g₀ T x
  have hsv_nn : 0 ≤ Real.sqrt (g₀.inner x v v) := Real.sqrt_nonneg _
  have hsw_nn : 0 ≤ Real.sqrt (g₀.inner x w w) := Real.sqrt_nonneg _
  have hmul_nn : 0 ≤ Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) :=
    mul_nonneg hsv_nn hsw_nn
  have hvw := hcs v w
  have hwv := hcs w v
  have hfx := hfibre x
  rw [ccTensorBilinSymm_apply]
  have habs : |(1 / 2 : ℝ) *
      (Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x v w + Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x w v)| ≤
      (1 / 2 : ℝ) * (|Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x v w| +
        |Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x w v|) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
  refine habs.trans ?_
  nlinarith [hvw, hwv, hfx, hsv_nn, hsw_nn, hmul_nn, mul_nonneg hsw_nn hsv_nn,
    mul_le_mul_of_nonneg_right hfx hmul_nn,
    mul_le_mul_of_nonneg_right hfx (mul_nonneg hsw_nn hsv_nn)]

theorem deTurckSmoothRemainderDiff_covariantJet_coeffC0_jetL2_dataWeighted_ballUniform_of_symm
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀_nn : 0 ≤ δ₀) :
    ∃ ΛC Γ : ℝ, 0 ≤ ΛC ∧ 0 ≤ Γ ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x w
            v),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∃ (C₀ : SmoothCcTensor g₀ 2 2) (C₁ : SmoothCcTensor g₀ 3 2) (C₂ : SmoothCcTensor g₀ 4 2),
          (deTurckSmoothRemainder (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ -
              deTurckSmoothRemainder (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ') =
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 C₀
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 C₁
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T')) +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 C₂
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x (C₀.toSection x) ≤ ΛC ^ 2) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x (C₁.toSection x) ≤ ΛC ^ 2) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (C₂.toSection x) ≤
            (ΛC * max ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T‖
                 ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T'‖) ^ 2) ∧
          (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ^ 2) ≤ Γ ^ 2 ∧
          (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i C₁‖ ^ 2) ≤ Γ ^ 2 ∧
          (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i C₂‖ ^ 2) ≤ Γ ^ 2 := by
  classical
  obtain ⟨Ksob, hKsob_pos, hKsob⟩ :=
    ccTensorBilinSymm_metricCauchySchwarzBound_le_sobolevHsNorm_lossy_order (I := I) (M := M) g₀
      (a + 1)
      (by omega)
  obtain ⟨ΛC, Γ, hΛC_nn, hΓ_nn, hfib⟩ :=
    deTurckSmoothRemainderDiff_covariantJet_coeffC0_jetL2_fibreWeighted_ballUniform_of_symm
      (I := I) g₀ g_bg a ha_super hR hδ₀ hδ₀_nn
  refine ⟨ΛC * (Ksob + 1), Γ, by positivity, hΓ_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTsymm hT'symm hTball hT'ball
  set βT : ℝ := Ksob * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a + 1 : ℕ) : ℝ) T‖ with hβT_def
  set βT' : ℝ := Ksob * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a + 1 : ℕ) : ℝ) T'‖ with hβT'_def
  have hβT_nn : 0 ≤ βT := by rw [hβT_def]; positivity
  have hβT'_nn : 0 ≤ βT' := by rw [hβT'_def]; positivity
  have hcastord : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
  have hβTfib : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
    βT := by
    rw [hβT_def]; exact hKsob T
  have hβT'fib : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
    βT' := by
    rw [hβT'_def]; exact hKsob T'
  obtain ⟨C₀, C₁, C₂, hid, hC₀sup, hC₁sup, hC₂sup, hC₀jet, hC₁jet, hC₂jet⟩ :=
    hfib T T' hδ_le hδ hδ'_le hδ' hTsymm hT'symm hβT_nn hβT'_nn hβTfib hβT'fib hTball hT'ball
  set Dm : ℝ := max ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T‖
                    ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T'‖ with hDm_def
  have hDm_nn : 0 ≤ Dm := le_trans (norm_nonneg _) (le_max_left _ _)
  have hΛle : ΛC ^ 2 ≤ (ΛC * (Ksob + 1)) ^ 2 := by
    refine pow_le_pow_left₀ hΛC_nn ?_ 2
    nlinarith only [hΛC_nn, hKsob_pos.le]
  have hβmax_eq : max βT βT' = Ksob * Dm := by
    rw [hβT_def, hβT'_def, hDm_def, hcastord, mul_max_of_nonneg _ _ hKsob_pos.le]
  refine ⟨C₀, C₁, C₂, hid, fun x => le_trans (hC₀sup x) hΛle,
    fun x => le_trans (hC₁sup x) hΛle, ?_, hC₀jet, hC₁jet, hC₂jet⟩
  intro x
  refine le_trans (hC₂sup x) ?_
  rw [hβmax_eq]
  refine pow_le_pow_left₀ (mul_nonneg hΛC_nn (mul_nonneg hKsob_pos.le hDm_nn)) ?_ 2
  nlinarith only [hΛC_nn, hKsob_pos.le, hDm_nn, mul_nonneg hKsob_pos.le hDm_nn]

private lemma sq_mul_sq_add_sq_le_augmented (x y z : ℝ) :
    x ^ 2 * y ^ 2 + z ^ 2 ≤ (x ^ 2 + 1) * (y ^ 2 + z ^ 2 + 1) := by
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z,
    mul_nonneg (sq_nonneg x) (sq_nonneg z)]

private lemma three_term_sqrt_bound {b s t d : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    b * s + b * s + b * (s + d * t) ≤ 3 * b * (d * t + s) := by
  nlinarith [mul_nonneg hb ht, mul_nonneg hd ht,
    mul_nonneg hb (mul_nonneg hd ht)]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private theorem deTurckRemainderDiff_lowTerm_bound
    (g₀ : SmoothRiemannianMetric I M) (a q m : ℕ) (hq : q ≤ a)
    (T T' : SmoothCcTensor g₀ 0 2) (Cm : SmoothCcTensor g₀ (2 + m) 2)
    (Km Kmax Cemb1 Γ ΛC base S₁ : ℝ)
    (hKm_le : Km ≤ Kmax) (hKmax_nn : 0 ≤ Kmax) (hΛC_nn : 0 ≤ ΛC)
    (hS₁_nn : 0 ≤ S₁)
    (hbase_def : base = Kmax * ((Cemb1 ^ 2 + 1) * (Γ ^ 2 + ΛC ^ 2 + 1)))
    (hKm : ∀ (Φ : SmoothCcTensor g₀ (2 + m) 2) (W : SmoothCcTensor g₀ 0 (2 + m))
        (ΛΦ ΛW : ℝ), 0 ≤ ΛΦ → 0 ≤ ΛW →
      (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ (2 + m) 2 x
          (Φ.toSection x) ≤ ΛΦ ^ 2) →
      (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
          (W.toSection x) ≤ ΛW ^ 2) →
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Φ W)‖ ^ 2 ≤
        Km * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ (2 + m) 2 i Φ‖ ^ 2
            + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l W‖ ^ 2))
    (hCmsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ (2 + m) 2 x
      (Cm.toSection x) ≤ ΛC ^ 2)
    (hCmjet : ∑ i ∈ Finset.range (a + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2 ≤ Γ ^ 2)
    (hWsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T')).toSection x) ≤
        (Real.sqrt (Cemb1 ^ 2 * S₁)) ^ 2)
    (hWjet : ∑ l ∈ Finset.range (q + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))‖ ^ 2 ≤ S₁) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Cm
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T')))‖ ≤
      Real.sqrt (base * S₁) := by
  have htame := hKm Cm (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))
    ΛC (Real.sqrt (Cemb1 ^ 2 * S₁)) hΛC_nn (Real.sqrt_nonneg _) hCmsup hWsup
  have hΛWsq : (Real.sqrt (Cemb1 ^ 2 * S₁)) ^ 2 = Cemb1 ^ 2 * S₁ :=
    Real.sq_sqrt (by positivity)
  have hcjet : (∑ i ∈ Finset.range (q + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2) ≤ Γ ^ 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => sq_nonneg _)) hCmjet
  have hsq : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Cm
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T')))‖ ^ 2 ≤ base * S₁ := by
    refine le_trans htame ?_
    rw [hΛWsq]
    have ha1 : (Cemb1 ^ 2 * S₁) * ∑ i ∈ Finset.range (q + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2 ≤
        (Cemb1 ^ 2 * S₁) * Γ ^ 2 :=
      mul_le_mul_of_nonneg_left hcjet (by positivity)
    have ha2 : ΛC ^ 2 * ∑ l ∈ Finset.range (q + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))‖ ^ 2 ≤ ΛC ^ 2 * S₁ :=
      mul_le_mul_of_nonneg_left hWjet (sq_nonneg _)
    have hsum_le : (Cemb1 ^ 2 * S₁) * Γ ^ 2 + ΛC ^ 2 * S₁ ≤
        (Cemb1 ^ 2 + 1) * (Γ ^ 2 + ΛC ^ 2 + 1) * S₁ := by
      rw [show (Cemb1 ^ 2 * S₁) * Γ ^ 2 + ΛC ^ 2 * S₁ =
        (Cemb1 ^ 2 * Γ ^ 2 + ΛC ^ 2) * S₁ by ring]
      exact mul_le_mul_of_nonneg_right
        (sq_mul_sq_add_sq_le_augmented Cemb1 Γ ΛC) hS₁_nn
    have hinner := (add_le_add ha1 ha2).trans hsum_le
    have hinner_nn : 0 ≤ (Cemb1 ^ 2 * S₁) * ∑ i ∈ Finset.range (q + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2
        + ΛC ^ 2 * ∑ l ∈ Finset.range (q + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))‖ ^ 2 :=
      add_nonneg
        (mul_nonneg (mul_nonneg (sq_nonneg Cemb1) hS₁_nn)
          (Finset.sum_nonneg fun i _ => sq_nonneg _))
        (mul_nonneg (sq_nonneg ΛC) (Finset.sum_nonneg fun l _ => sq_nonneg _))
    calc Km * ((Cemb1 ^ 2 * S₁) * ∑ i ∈ Finset.range (q + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2
            + ΛC ^ 2 * ∑ l ∈ Finset.range (q + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))‖ ^ 2)
        ≤ Kmax * ((Cemb1 ^ 2 + 1) * (Γ ^ 2 + ΛC ^ 2 + 1) * S₁) :=
          mul_le_mul hKm_le hinner hinner_nn hKmax_nn
      _ = base * S₁ := by rw [hbase_def]; ring
  rw [show ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Cm
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T')))‖ =
      Real.sqrt (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Cm
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T')))‖ ^ 2) from
    (Real.sqrt_sq (norm_nonneg _)).symm]
  exact Real.sqrt_le_sqrt hsq

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma iteratedCovGrad_comp_norm_sq
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) (m l : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m T)‖ ^ 2 =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + l) T‖ ^ 2 := by
  have hbridgeL : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m T)‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + m) + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m T)).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    rw [SmoothCcTensor.norm_def]
    exact Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq (I := I) (M := M) g₀
      ((2 + m) + l)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m T))
  have hbridgeR : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + l) T‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + l)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + l) T).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    rw [SmoothCcTensor.norm_def]
    exact Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq (I := I) (M := M) g₀
      (2 + (m + l)) (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + l) T)
  rw [hbridgeL, hbridgeR]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simpa only [Nat.add_assoc] using
    Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g₀ 0 2 m l T x

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma iteratedCovGrad_comp_sum_sq_le
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (a q m : ℕ) (hq : q ≤ a) :
    (∑ l ∈ Finset.range (q + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m T)‖ ^ 2) ≤
      ∑ i ∈ Finset.range (a + m + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i T‖ ^ 2 := by
  classical
  rw [show (∑ l ∈ Finset.range (q + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m T)‖ ^ 2) =
      ∑ l ∈ Finset.range (q + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + l) T‖ ^ 2 from
    Finset.sum_congr rfl (fun l _ => iteratedCovGrad_comp_norm_sq g₀ T m l)]
  set f : ℕ → ℝ := fun i => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i T‖ ^ 2
  have himg : (Finset.range (q + 1)).image (fun l => m + l) ⊆ Finset.range (a + m + 1) := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨l, hl, rfl⟩ := hi
    rw [Finset.mem_range] at hl ⊢
    omega
  have hinj : ∀ l₁ ∈ Finset.range (q + 1), ∀ l₂ ∈ Finset.range (q + 1),
      m + l₁ = m + l₂ → l₁ = l₂ := fun l₁ _ l₂ _ h => Nat.add_left_cancel h
  calc (∑ l ∈ Finset.range (q + 1), f (m + l))
      = ∑ i ∈ (Finset.range (q + 1)).image (fun l => m + l), f i :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ Finset.range (a + m + 1), f i :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun i _ _ => sq_nonneg _)

private lemma sqrt_weighted_sq_sum_le {b s t d : ℝ}
    (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    Real.sqrt (b * (s + d ^ 2 * t)) ≤
      Real.sqrt b * (Real.sqrt s + d * Real.sqrt t) := by
  have hrhs_nn : 0 ≤ Real.sqrt b * (Real.sqrt s + d * Real.sqrt t) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hd (Real.sqrt_nonneg _)))
  have hsq_rhs : (Real.sqrt b * (Real.sqrt s + d * Real.sqrt t)) ^ 2 =
      b * (s + d ^ 2 * t + 2 * d * (Real.sqrt s * Real.sqrt t)) := by
    rw [mul_pow, Real.sq_sqrt hb, add_sq, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt ht]
    ring
  have hcross_nn : 0 ≤ 2 * d * (Real.sqrt s * Real.sqrt t) :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hle_sq : b * (s + d ^ 2 * t) ≤
      (Real.sqrt b * (Real.sqrt s + d * Real.sqrt t)) ^ 2 := by
    rw [hsq_rhs]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hcross_nn) hb
  calc Real.sqrt (b * (s + d ^ 2 * t))
      ≤ Real.sqrt ((Real.sqrt b * (Real.sqrt s + d * Real.sqrt t)) ^ 2) :=
        Real.sqrt_le_sqrt hle_sq
    _ = Real.sqrt b * (Real.sqrt s + d * Real.sqrt t) := Real.sqrt_sq hrhs_nn

private lemma augmented_coeff_two_weights_le (c gamma lam d s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (c ^ 2 * s) * gamma ^ 2 + (lam * d) ^ 2 * t ≤
      (c ^ 2 + 1) * (gamma ^ 2 + lam ^ 2 + 1) * (s + d ^ 2 * t) := by
  set B : ℝ := (c ^ 2 + 1) * (gamma ^ 2 + lam ^ 2 + 1) with hB_def
  have hcoeff_le : c ^ 2 * gamma ^ 2 ≤ B := by
    rw [hB_def]
    exact (le_add_of_nonneg_right (sq_nonneg lam)).trans
      (sq_mul_sq_add_sq_le_augmented c gamma lam)
  have hlam_le : lam ^ 2 ≤ B := by
    rw [hB_def]
    exact (le_add_of_nonneg_left (mul_nonneg (sq_nonneg c) (sq_nonneg gamma))).trans
      (sq_mul_sq_add_sq_le_augmented c gamma lam)
  have hterm1 : (c ^ 2 * s) * gamma ^ 2 ≤ B * s := by
    rw [show (c ^ 2 * s) * gamma ^ 2 = (c ^ 2 * gamma ^ 2) * s from
      mul_right_comm _ _ _]
    exact mul_le_mul_of_nonneg_right hcoeff_le hs
  have hterm2 : (lam * d) ^ 2 * t ≤ B * (d ^ 2 * t) := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_right hlam_le (mul_nonneg (sq_nonneg d) ht)
  calc (c ^ 2 * s) * gamma ^ 2 + (lam * d) ^ 2 * t
      ≤ B * s + B * (d ^ 2 * t) := add_le_add hterm1 hterm2
    _ = B * (s + d ^ 2 * t) := by rw [mul_add]

private lemma mixed_two_term_norm_bound
    (x v w Km Kmax c gamma lam d base s t : ℝ)
    (hx_nn : 0 ≤ x) (hv_nn : 0 ≤ v) (hw_nn : 0 ≤ w)
    (hKm_le : Km ≤ Kmax) (hKmax_nn : 0 ≤ Kmax)
    (hd_nn : 0 ≤ d) (hs_nn : 0 ≤ s) (ht_nn : 0 ≤ t)
    (hbase_def : base = Kmax * ((c ^ 2 + 1) * (gamma ^ 2 + lam ^ 2 + 1)))
    (htame : x ^ 2 ≤ Km * ((c ^ 2 * s) * v + (lam * d) ^ 2 * w))
    (hv : v ≤ gamma ^ 2) (hw : w ≤ t) :
    x ≤ Real.sqrt base * (Real.sqrt s + d * Real.sqrt t) := by
  have hinner : (c ^ 2 * s) * v + (lam * d) ^ 2 * w ≤
      (c ^ 2 + 1) * (gamma ^ 2 + lam ^ 2 + 1) * (s + d ^ 2 * t) :=
    (add_le_add (mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg c) hs_nn))
      (mul_le_mul_of_nonneg_left hw (sq_nonneg (lam * d)))).trans
        (augmented_coeff_two_weights_le c gamma lam d s t hs_nn ht_nn)
  have hinner_nn : 0 ≤ (c ^ 2 * s) * v + (lam * d) ^ 2 * w :=
    add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg c) hs_nn) hv_nn)
      (mul_nonneg (sq_nonneg (lam * d)) hw_nn)
  have hsq : x ^ 2 ≤ base * (s + d ^ 2 * t) := by
    refine htame.trans ?_
    calc Km * ((c ^ 2 * s) * v + (lam * d) ^ 2 * w)
        ≤ Kmax * ((c ^ 2 + 1) * (gamma ^ 2 + lam ^ 2 + 1) * (s + d ^ 2 * t)) :=
          mul_le_mul hKm_le hinner hinner_nn hKmax_nn
      _ = base * (s + d ^ 2 * t) := by
        rw [hbase_def]
        exact (mul_assoc _ _ _).symm
  have hbase_nn : 0 ≤ base := by
    rw [hbase_def]
    exact mul_nonneg hKmax_nn (mul_nonneg (add_nonneg (sq_nonneg _) zero_le_one)
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one))
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx_nn).symm
    _ ≤ Real.sqrt (base * (s + d ^ 2 * t)) := Real.sqrt_le_sqrt hsq
    _ ≤ Real.sqrt base * (Real.sqrt s + d * Real.sqrt t) :=
        sqrt_weighted_sq_sum_le hbase_nn hs_nn ht_nn hd_nn

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private theorem deTurckRemainderDiff_topTerm_bound
    (g₀ : SmoothRiemannianMetric I M) (q : ℕ)
    (T : SmoothCcTensor g₀ 0 2) (C₂ : SmoothCcTensor g₀ 4 2)
    (K₂ Kmax Cemb1 Γ ΛC base Dm S₁ S₂ : ℝ)
    (hK₂_le : K₂ ≤ Kmax) (hKmax_nn : 0 ≤ Kmax)
    (hΛC_nn : 0 ≤ ΛC) (hDm_nn : 0 ≤ Dm) (hS₁_nn : 0 ≤ S₁) (hS₂_nn : 0 ≤ S₂)
    (hbase_def : base = Kmax * ((Cemb1 ^ 2 + 1) * (Γ ^ 2 + ΛC ^ 2 + 1)))
    (hK₂ : ∀ (Φ : SmoothCcTensor g₀ 4 2) (W : SmoothCcTensor g₀ 0 4) (ΛΦ ΛW : ℝ),
      0 ≤ ΛΦ → 0 ≤ ΛW →
      (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (Φ.toSection x) ≤ ΛΦ ^ 2) →
      (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x (W.toSection x) ≤ ΛW ^ 2) →
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ W)‖ ^ 2 ≤
        K₂ * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i Φ‖ ^ 2
            + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l W‖ ^ 2))
    (hC₂sup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
      (C₂.toSection x) ≤ (ΛC * Dm) ^ 2)
    (hC₂jet : ∑ i ∈ Finset.range (q + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i C₂‖ ^ 2 ≤ Γ ^ 2)
    (hWsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x) ≤
        (Real.sqrt (Cemb1 ^ 2 * S₁)) ^ 2)
    (hWjet : ∑ l ∈ Finset.range (q + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T)‖ ^ 2 ≤ S₂) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 C₂
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T))‖ ≤
      Real.sqrt base * (Real.sqrt S₁ + Dm * Real.sqrt S₂) := by
  have htame := hK₂ C₂ (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T)
    (ΛC * Dm) (Real.sqrt (Cemb1 ^ 2 * S₁)) (mul_nonneg hΛC_nn hDm_nn)
    (Real.sqrt_nonneg _) hC₂sup hWsup
  have hΛWsq : (Real.sqrt (Cemb1 ^ 2 * S₁)) ^ 2 = Cemb1 ^ 2 * S₁ :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg Cemb1) hS₁_nn)
  rw [hΛWsq] at htame
  exact mixed_two_term_norm_bound
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 C₂
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T))‖
    (∑ i ∈ Finset.range (q + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i C₂‖ ^ 2)
    (∑ l ∈ Finset.range (q + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T)‖ ^ 2)
    K₂ Kmax Cemb1 Γ ΛC Dm base S₁ S₂
    (norm_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    (Finset.sum_nonneg fun l _ => sq_nonneg _)
    hK₂_le hKmax_nn hDm_nn hS₁_nn hS₂_nn hbase_def htame hC₂jet hWjet

theorem deTurckSmoothRemainderDiff_iteratedCovGrad_l2_dataWeighted_ballUniform_of_symm
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x w
            v),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ q : ℕ, q ≤ a →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
              (deTurckSmoothRemainder (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ -
                deTurckSmoothRemainder (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ')‖ ≤
            C * (max ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T‖
                     ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T'‖
                   * Real.sqrt (∑ i ∈ Finset.range (a + 2 + 1),
                       ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (T - T')‖ ^ 2) +
              Real.sqrt (∑ i ∈ Finset.range (a + 1 + 1),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (T - T')‖ ^ 2)) := by
  classical
  by_cases hδ₀_nn : 0 ≤ δ₀
  · obtain ⟨ΛC, Γ, hΛC_nn, hΓ_nn, hcoeff⟩ :=
      deTurckSmoothRemainderDiff_covariantJet_coeffC0_jetL2_dataWeighted_ballUniform_of_symm
        (I := I) g₀ g_bg a ha_super hR hδ₀ hδ₀_nn
    obtain ⟨K₀, hK₀_nn, hK₀⟩ := ccTensorContract_l2_twoTerm_mixed_orderUniform_le (I := I) g₀ 2 2 a
    obtain ⟨K₁, hK₁_nn, hK₁⟩ := ccTensorContract_l2_twoTerm_mixed_orderUniform_le (I := I) g₀ 3 2 a
    obtain ⟨K₂, hK₂_nn, hK₂⟩ := ccTensorContract_l2_twoTerm_mixed_orderUniform_le (I := I) g₀ 4 2 a
    obtain ⟨Cemb1, hCemb1_nn, hemb1⟩ :=
      deTurckSmoothRemainderDiff_supercritical_pointwise_jet_le_fixedWindow (I := I) g₀ a ha_super
    set Kmax : ℝ := max K₀ (max K₁ K₂) with hKmax_def
    have hKmax_nn : 0 ≤ Kmax := le_trans hK₀_nn (le_max_left _ _)
    have hK₀_le : K₀ ≤ Kmax := le_max_left _ _
    have hK₁_le : K₁ ≤ Kmax := le_trans (le_max_left _ _) (le_max_right _ _)
    have hK₂_le : K₂ ≤ Kmax := le_trans (le_max_right _ _) (le_max_right _ _)
    set base : ℝ := Kmax * ((Cemb1 ^ 2 + 1) * (Γ ^ 2 + ΛC ^ 2 + 1)) with hbase_def
    have hbase_nn : 0 ≤ base := by
      rw [hbase_def]
      exact mul_nonneg hKmax_nn (mul_nonneg (add_nonneg (sq_nonneg _) zero_le_one)
        (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one))
    refine ⟨3 * Real.sqrt base, mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
    intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTsymm hT'symm hTball hT'ball q hq
    set Dm : ℝ := max ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T‖
                      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T'‖ with hDm_def
    have hDm_nn : 0 ≤ Dm := le_trans (norm_nonneg _) (le_max_left _ _)
    set S₂ : ℝ := ∑ i ∈ Finset.range (a + 2 + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (T - T')‖ ^ 2 with hS₂_def
    set S₁ : ℝ := ∑ i ∈ Finset.range (a + 1 + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (T - T')‖ ^ 2 with hS₁_def
    have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => sq_nonneg _
    obtain ⟨C₀, C₁, C₂, hid, hC₀sup, hC₁sup, hC₂sup, hC₀jet, hC₁jet, hC₂jet⟩ :=
      hcoeff T T' hδ_le hδ hδ'_le hδ' hTsymm hT'symm hTball hT'ball
    set A₀ := OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 C₀
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) with hA₀
    set A₁ := OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 C₁
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T')) with hA₁
    set A₂ := OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 C₂
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T')) with hA₂
    have hN_split : deTurckSmoothRemainder (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ -
        deTurckSmoothRemainder (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ' =
          A₀ + A₁ + A₂ := by
      rw [hA₀, hA₁, hA₂]; exact hid
    have hWsup1 : ∀ (m : ℕ), m ≤ 2 → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T')).toSection x) ≤
          (Real.sqrt (Cemb1 ^ 2 * S₁)) ^ 2 := by
      intro m hm x
      rw [Real.sq_sqrt (mul_nonneg (sq_nonneg Cemb1) hS₁_nn)]
      have hembx := hemb1 (T - T') x
      rw [hS₁_def]
      have hmem : m ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
      refine le_trans (Finset.single_le_sum
        (f := fun qq => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + qq) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 qq (T - T')).toSection x))
        (fun qq _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + qq) x _) hmem) ?_
      exact hembx
    have hWjet : ∀ (m : ℕ), m ≤ 2 →
        (∑ l ∈ Finset.range (q + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))‖ ^ 2) ≤
          ∑ i ∈ Finset.range (a + m + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (T - T')‖ ^ 2 := by
      intro m hm
      exact iteratedCovGrad_comp_sum_sq_le (I := I) (M := M) g₀ (T - T') a q m hq
    have hcoeffjet_le : ∀ (m : ℕ) (Cm : SmoothCcTensor g₀ (2 + m) 2) (bnd : ℝ),
        0 ≤ bnd →
        (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2) ≤ bnd →
        (∑ i ∈ Finset.range (q + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2) ≤ bnd := by
      intro m Cm bnd hbnd_nn hjet
      refine le_trans ?_ hjet
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => sq_nonneg _)
      exact Finset.range_mono (by omega)
    have harmTop : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q A₂‖ ≤
        Real.sqrt base * (Real.sqrt S₁ + Dm * Real.sqrt S₂) := by
      rw [hA₂]
      refine deTurckRemainderDiff_topTerm_bound
        (I := I) (M := M) g₀ q (T - T') C₂ K₂ Kmax Cemb1 Γ ΛC base Dm S₁ S₂
        hK₂_le hKmax_nn hΛC_nn hDm_nn hS₁_nn hS₂_nn hbase_def (hK₂ q hq) hC₂sup
        (hcoeffjet_le 2 C₂ (Γ ^ 2) (sq_nonneg _) hC₂jet) (hWsup1 2 (by norm_num)) ?_
      rw [hS₂_def]
      exact hWjet 2 (by norm_num)
    have harmLow : ∀ (m : ℕ) (hm : m ≤ 1) (Cm : SmoothCcTensor g₀ (2 + m) 2) (Km : ℝ)
        (hKm_le : Km ≤ Kmax)
        (hKm : ∀ (Φ : SmoothCcTensor g₀ (2 + m) 2) (W : SmoothCcTensor g₀ 0 (2 + m)) (ΛΦ ΛW : ℝ),
          0 ≤ ΛΦ → 0 ≤ ΛW →
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ (2 + m) 2 x (Φ.toSection x) ≤ ΛΦ ^ 2)
            →
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x (W.toSection x) ≤ ΛW ^ 2)
            →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Φ W)‖ ^ 2 ≤
            Km * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ (2 + m) 2 i Φ‖ ^ 2
                + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l W‖ ^ 2))
        (hCmsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ (2 + m) 2 x (Cm.toSection x) ≤
          ΛC ^ 2)
        (hCmjet : (∑ i ∈ Finset.range (a + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2) ≤ Γ ^ 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Cm
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T')))‖ ≤ Real.sqrt (base * S₁) := by
      intro m hm Cm Km hKm_le hKm hCmsup hCmjet
      have hWjetLow : ∑ l ∈ Finset.range (q + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))‖ ^ 2 ≤ S₁ := by
        refine (hWjet m (by omega)).trans ?_
        rw [hS₁_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun i _ _ => sq_nonneg _)
      exact deTurckRemainderDiff_lowTerm_bound
        (I := I) (M := M) g₀ a q m hq T T' Cm Km Kmax Cemb1 Γ ΛC base S₁
        hKm_le hKmax_nn hΛC_nn hS₁_nn hbase_def hKm hCmsup hCmjet
        (hWsup1 m (by omega)) hWjetLow
    have ha0 := harmLow 0 (by norm_num) C₀ K₀ hK₀_le (hK₀ q hq) hC₀sup hC₀jet
    have ha1 := harmLow 1 (by norm_num) C₁ K₁ hK₁_le (hK₁ q hq) hC₁sup hC₁jet
    have hnorm0 : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q A₀‖ ≤ Real.sqrt (base * S₁) := by
      rw [hA₀]; exact ha0
    have hnorm1 : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q A₁‖ ≤ Real.sqrt (base * S₁) := by
      rw [hA₁]; exact ha1
    have hgoal : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
        (deTurckSmoothRemainder (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ -
          deTurckSmoothRemainder (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ')‖ ≤
        3 * Real.sqrt base * (Dm * Real.sqrt S₂ + Real.sqrt S₁) := by
      rw [hN_split, iteratedCovGrad_add (I := I) g₀ 0 2 q (A₀ + A₁) A₂,
        iteratedCovGrad_add (I := I) g₀ 0 2 q A₀ A₁]
      have hsqrt_lowfac : Real.sqrt (base * S₁) = Real.sqrt base * Real.sqrt S₁ :=
        Real.sqrt_mul hbase_nn S₁
      have htri : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q A₀ +
            CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q A₁ +
            CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q A₂‖ ≤
          Real.sqrt (base * S₁) + Real.sqrt (base * S₁) +
            Real.sqrt base * (Real.sqrt S₁ + Dm * Real.sqrt S₂) := by
        refine le_trans (norm_add_le _ _) ?_
        refine add_le_add (le_trans (norm_add_le _ _) (add_le_add hnorm0 hnorm1)) harmTop
      refine htri.trans ?_
      rw [hsqrt_lowfac]
      have hsb_nn : 0 ≤ Real.sqrt base := Real.sqrt_nonneg _
      have hs1_nn : 0 ≤ Real.sqrt S₁ := Real.sqrt_nonneg _
      have hs2_nn : 0 ≤ Real.sqrt S₂ := Real.sqrt_nonneg _
      exact three_term_sqrt_bound hsb_nn hs2_nn hDm_nn
    refine hgoal.trans (le_of_eq ?_)
    rw [hS₂_def, hS₁_def]
  · refine ⟨0, le_refl 0, ?_⟩
    intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTsymm hT'symm hTball hT'ball q hq
    have hδ₀_neg : δ₀ < 0 := lt_of_not_ge hδ₀_nn
    have hδ_neg : δ < 0 := lt_of_le_of_lt hδ_le hδ₀_neg
    by_cases hM : Nonempty M
    · obtain ⟨x₀⟩ := hM
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [this]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ T x₀ v v| := abs_nonneg _
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hδ_neg hsqrt_pos) hsqrt_pos
      exact (not_lt_of_ge (habs_nn.trans hbound) hrhs_neg).elim
    · rw [not_nonempty_iff] at hM
      have hzero : ∀ (r s : ℕ) (P : SmoothCcTensor g₀ r s), ‖P‖ = 0 := by
        intro r s P
        rw [SmoothCcTensor.norm_def, Integration.L2.Pairing.tensorL2Norm_def, Integration.L2.Pairing.tensorL2Inner,
          MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
      rw [zero_mul]
      exact le_of_eq (hzero _ _ _)

end DifferentialGeometry.Analysis.Spectral

end
