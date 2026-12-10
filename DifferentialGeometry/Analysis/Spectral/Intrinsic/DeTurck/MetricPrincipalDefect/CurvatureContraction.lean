module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound.PieceL2JetBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.TameBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Realization.Section
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.CoefficientDifferencePathIntegral
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.ConnectionLaplacianJetBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.LieCovariantJetDerivative
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.RicciCoefficientBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Symmetry
import all DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Defs
import all DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.CorrectionFields

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (
  riemannianFiberNormSq riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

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

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem deTurckMetricPrincipalDefectTotal_background_apply_eq_cometricDoubleTraceCoefficient_apply_of_slotZeroOneSymm
    (g₀ : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 4)
    (hWsymm : ∀ (x : M) (u₀ u₁ u₂ u₃ : E),
      unitModel (I := I) (M := M) g₀ 4 W x ![u₀, u₁, u₂, u₃] =
        unitModel (I := I) (M := M) g₀ 4 W x ![u₁, u₀, u₂, u₃]) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀
          - DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient
              (I := I) (M := M) g₀ g₀) W = 0 := by
  exact metricPrincipalDefect_symm_zero (I := I) (M := M) g₀ g₀ W hWsymm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem deTurckMetricPrincipalDefectTotal_metricPerturbationPath_jointSmooth
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 4
      (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)) (δ := δ) (δ' := δ') := by
  have hLie :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderPrincipalCoeff_metricPerturbationPath_jointSmooth
      (I := I) g₀ T T' hδ hδ'
  have hLich := linearizedRicci_secondOrderFieldLichnerowicz_jointSmooth (I := I) g₀ T T' hδ hδ'
  have hadd := jointTotalSpaceRS_add (I := I) (r := 4) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ =>
      (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' p.2).toSection p.1)
    (fun p : M × ℝ =>
      (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' p.2).toSection p.1)
    hLich hLich
  have hsub := jointTotalSpaceRS_sub (I := I) (r := 4) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ =>
      (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderPrincipalCoeff
        (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)).toSection p.1)
    (fun p : M × ℝ =>
      (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' p.2).toSection p.1
        + (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' p.2).toSection p.1)
    hLie hadd
  refine hsub.congr (fun p _ => ?_)
  beta_reduce
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I z) p.1 t) ?_
  rw [deTurckMetricPrincipalDefectTotal_metricPerturbationPath_eq (I := I) (M := M)
    g₀ T T' hδ hδ' p.2,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]

def deTurckPhiTotPathIntegral (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    SmoothCcTensor g₀ 4 2 :=
  pathIntegralCoeffField (I := I) (M := M) g₀ 4 2
    (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) metricPerturbationPathDomain_isOpen
    (by rw [Set.uIcc_of_le zero_le_one]; exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)
    (by
      have h := DifferentialGeometry.Analysis.Spectral.deTurckMetricPrincipalDefectTotal_metricPerturbationPath_jointSmooth
        (I := I) (M := M) g₀ T T' hδ hδ'
      rw [linearizedRicciCovariantJetJointSmoothness] at h
      exact h)

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (lieDeTurckChartSlope deriv_metricPerturbationPath_chartLieDeTurckComp_eq_chartSlope)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie (deTurckLieSecondOrderPrincipalCoeff deTurckLieFirstOrderCoeff deTurckLieSecondOrderPrincipalCoeff_metricPerturbationPath_jointSmooth)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (deTurckLieCoeffField)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck (deTurckLieFirstOrderCoeff_metricPerturbationPath_jointSmooth deTurckLieCoeffField_metricPerturbationPath_jointSmooth)

theorem deTurckRHSCovariantTermDifference_covariantJet_canonicalTop_coeffC0_jetL2_ballUniform_of_symm
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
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
        ∃ (C₀ : SmoothCcTensor g₀ 2 2) (C₁ : SmoothCcTensor g₀ 3 2),
          (deTurckRHSTerm (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ -
              deTurckRHSTerm (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ') =
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 C₀
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 C₁
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T')) +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
                (deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T T'
                  (lt_of_le_of_lt hδ_le hδ₀) hδ (lt_of_le_of_lt hδ'_le hδ₀) hδ')
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x (C₀.toSection x) ≤ ΛC ^ 2) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x (C₁.toSection x) ≤ ΛC ^ 2) ∧
          (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ^ 2) ≤ Γ ^ 2 ∧
          (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i C₁‖ ^ 2) ≤ Γ ^ 2 := by
  classical
  obtain ⟨ΛCr, hΛCr_nn, hC0r⟩ :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.ricciCovariantTermFields_concrete_lichnerowicz_uniform_riemannianFiberNormSq_ballUniform (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Br, hBr_nn, hJr⟩ :=
    linearizedRicciCovariantTerm_concreteField_jetL2_ballUniform (I := I) g₀ a ha_super hR hδ₀
  obtain ⟨ΛL0, hΛL0_nn, hL0r⟩ :=
    deTurckLieCoeffField_metricPerturbationPath_riemannianFiberNormSq_order0_ballUniform (I := I) (M := M) g₀ g_bg a
      ha_super hR hδ₀
  obtain ⟨ΛLc, hΛLc_nn, hLcr⟩ :=
    lieCorrectionZeroField_metricPerturbationPath_riemannianFiberNormSq_order0_ballUniform (I := I) (M := M) g₀ g_bg a
      ha_super hR hδ₀
  obtain ⟨ΛL1, hΛL1_nn, hL1r⟩ :=
    deTurckLieFirstOrderCoeff_metricPerturbationPath_riemannianFiberNormSq_order0_ballUniform (I := I) (M := M) g₀ g_bg a
      ha_super hR hδ₀
  obtain ⟨P0, hP0_nn, hP0j⟩ :=
    deTurckLieCoeffField_metricPerturbationPath_jetL2_perOrder_ballUniform (I := I) (M := M) g₀ g_bg a
      ha_super hR hδ₀
  obtain ⟨PL, hPL_nn, hPLj⟩ :=
    lieCorrectionZeroField_metricPerturbationPath_jetL2_perOrder_ballUniform (I := I) (M := M) g₀ g_bg a
      ha_super hR hδ₀
  obtain ⟨P1, hP1_nn, hP1j⟩ :=
    deTurckLieFirstOrderCoeff_metricPerturbationPath_jetL2_perOrder_ballUniform (I := I) (M := M) g₀ g_bg a
      ha_super hR hδ₀
  refine ⟨max (Real.sqrt (8 * ΛCr ^ 2 + 4 * ΛL0 + 4 * ΛLc)) (Real.sqrt (8 * ΛCr ^ 2 + 2 * ΛL1)),
    max (Real.sqrt (8 * Br ^ 2 + ∑ i ∈ Finset.range (a + 1), (4 * P0 i + 4 * PL i)))
      (Real.sqrt (8 * Br ^ 2 + 2 * ∑ i ∈ Finset.range (a + 1), P1 i)),
    le_trans (Real.sqrt_nonneg _) (le_max_left _ _),
    le_trans (Real.sqrt_nonneg _) (le_max_left _ _), ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTsymm hT'symm hTball hT'ball
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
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
  set C₀ : SmoothCcTensor g₀ 2 2 := pathIntegralCoeffField (I := I) (M := M) g₀ 2 2 Ψ₀
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj0 with hC₀def
  set C₁ : SmoothCcTensor g₀ 3 2 := pathIntegralCoeffField (I := I) (M := M) g₀ 3 2 Ψ₁
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj1 with hC₁def
  have hPitop : deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T T'
      (lt_of_le_of_lt hδ_le hδ₀) hδ (lt_of_le_of_lt hδ'_le hδ₀) hδ' =
      pathIntegralCoeffField (I := I) (M := M) g₀ 4 2 Ψ₂
        (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj2 := rfl
  refine ⟨C₀, C₁, ?_, ?_, ?_, ?_, ?_⟩
  · apply smoothCcTensor_ext_of_unitModel
    intro x
    apply ContinuousMultilinearMap.ext
    intro v
    let vt : Fin 2 → TangentSpace I x := fun i =>
      (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)
    rw [hPitop]
    set g₁ := tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ with hg₁
    set g₁' := tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ' with hg₁'
    rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_sub (I := I) g₀ 2 _ _ x, sub_apply]
    rw [show (unitModel (I := I) (M := M) g₀ 2
          (deTurckRHSTerm (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ) x) v =
        Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg g₁ x (vt 0) (vt 1) from
      unitModel_of_deTurckRHSSection_realize (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ
        (deTurckRHSTerm (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ) rfl x v]
    rw [show (unitModel (I := I) (M := M) g₀ 2
          (deTurckRHSTerm (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ') x) v =
        Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg g₁' x (vt 0) (vt 1) from
      unitModel_of_deTurckRHSSection_realize (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ'
        (deTurckRHSTerm (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ') rfl x v]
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
    have hcombine (r : ℕ) (A B : SmoothCcTensor g₀ r 2)
        (W : SmoothCcTensor g₀ 0 r) :
        unitModel (I := I) (M := M) g₀ 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ r 2 ((-2 : ℝ) • A + B) W) x v =
          (-2 : ℝ) * unitModel (I := I) (M := M) g₀ 2
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ r 2 A W) x v
            + unitModel (I := I) (M := M) g₀ 2
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ r 2 B W) x v := by
      rw [OperatorField.Basic.Spectral.operatorFieldApplication_add_left,
        DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply,
        OperatorField.Basic.Spectral.operatorFieldApplication_smul_left,
        DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_smul,
        smul_apply, smul_eq_mul]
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
        exact (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.exists_correctionFieldChristoffelConst
          (I := I) g₀ T T' hδ hδ').choose_spec.choose_spec.2.2.2.1
            hTsymm hT'symm s hsIoo x v hδ_lt hδ'_lt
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
        exact hcombine 2 _ _ _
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
        exact hcombine 3 _ _ _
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
        exact hcombine 4 _ _ _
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
    rw [← hC₀def] at he0
    rw [← hC₁def] at he1
    rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply, he0, he1, he2]
  · intro x
    have hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x ((Ψ₀ t).toSection x)) ≤
          Real.sqrt (8 * ΛCr ^ 2 + 4 * ΛL0 + 4 * ΛLc) := by
      intro t ht
      refine Real.sqrt_le_sqrt ?_
      simp only [hΨ₀def]
      have hadd := riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 2 2
        ((-2 : ℝ) • linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' t)
        (deTurckLieCoeffField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t) g_bg
          + lieCorrectionZeroField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t) g_bg) x
      have hsm : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
          (((-2 : ℝ) • linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' t).toSection x) =
          4 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' t).toSection x) := by
        rw [show (((-2 : ℝ) • linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' t).toSection x) =
            (-2 : ℝ) • ((linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' t).toSection x) from by
          rw [SmoothCcTensor.toSection_smul]; rfl]
        rw [Intrinsic.DeTurck.PrincipalCometric.riemannianFiberNormSq_smul_local]
        norm_num
      have hR := DifferentialGeometry.Analysis.le_sq_of_sqrt_le
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 2 x _)
        ((hC0r T T' hδ_le hδ hδ'_le hδ' hTball hT'ball t ht x).1)
      have haddL := riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 2 2
        (deTurckLieCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t) g_bg)
        (lieCorrectionZeroField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t) g_bg) x
      have hL0 := hL0r T T' hδ_le hδ hδ'_le hδ' hTball hT'ball t ht x
      have hLc := hLcr T T' hδ_le hδ hδ'_le hδ' hTball hT'ball t ht x
      linarith
    have htrans := Tensor.CovGrad.Parametric.riemannianFiberNormSq_pathIntegralCoeffField_le_sq (I := I) (M := M) g₀ 2 2 Ψ₀
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj0 x
      (Real.sqrt (8 * ΛCr ^ 2 + 4 * ΛL0 + 4 * ΛLc))
      ((hc0 x).mono (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)) hsup
    rw [← hC₀def] at htrans
    refine le_trans htrans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)
  · intro x
    have hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x ((Ψ₁ t).toSection x)) ≤
          Real.sqrt (8 * ΛCr ^ 2 + 2 * ΛL1) := by
      intro t ht
      refine Real.sqrt_le_sqrt ?_
      simp only [hΨ₁def]
      have hadd := riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 3 2
        ((-2 : ℝ) • linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' t)
        (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t) g_bg) x
      have hsm : riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
          (((-2 : ℝ) • linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' t).toSection x) =
          4 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
            ((linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' t).toSection x) := by
        rw [show (((-2 : ℝ) • linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' t).toSection x) =
            (-2 : ℝ) • ((linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' t).toSection x) from by
          rw [SmoothCcTensor.toSection_smul]; rfl]
        rw [Intrinsic.DeTurck.PrincipalCometric.riemannianFiberNormSq_smul_local]
        norm_num
      have hR := DifferentialGeometry.Analysis.le_sq_of_sqrt_le
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 3 2 x _)
        ((hC0r T T' hδ_le hδ hδ'_le hδ' hTball hT'ball t ht x).2.1)
      have hL1 := hL1r T T' hδ_le hδ hδ'_le hδ' hTball hT'ball t ht x
      linarith
    have htrans := Tensor.CovGrad.Parametric.riemannianFiberNormSq_pathIntegralCoeffField_le_sq (I := I) (M := M) g₀ 3 2 Ψ₁
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj1 x
      (Real.sqrt (8 * ΛCr ^ 2 + 2 * ΛL1))
      ((hc1 x).mono (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)) hsup
    rw [← hC₁def] at htrans
    refine le_trans htrans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
  · have hnn : (0 : ℝ) ≤ 8 * Br ^ 2 + ∑ i ∈ Finset.range (a + 1), (4 * P0 i + 4 * PL i) := by
      have hsum : (0 : ℝ) ≤ ∑ i ∈ Finset.range (a + 1), (4 * P0 i + 4 * PL i) :=
        Finset.sum_nonneg fun i _ => by
          have := hP0_nn i; have := hPL_nn i; linarith
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg Br)) hsum
    have hjet : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i (Ψ₀ s)‖ ^ 2) ≤
          Real.sqrt (8 * Br ^ 2 + ∑ i ∈ Finset.range (a + 1), (4 * P0 i + 4 * PL i)) ^ 2 := by
      intro s hs
      rw [Real.sq_sqrt hnn]
      simp only [hΨ₀def]
      have htow := jetTowerSum_add_le (I := I) g₀ 2 2 (a + 1)
        ((-2 : ℝ) • linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' s)
        (deTurckLieCoeffField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
          + lieCorrectionZeroField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
      have hsc : (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          ((-2 : ℝ) • linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' s)‖ ^ 2) =
          4 * ∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (linearizedRicciOrderZeroField (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [iteratedCovGrad_smul, norm_smul]
        rw [show ‖(-2 : ℝ)‖ = 2 by rw [Real.norm_eq_abs]; norm_num]
        ring
      have hRj := (hJr T T' hδ_le hδ hδ'_le hδ' hTball hT'ball).1 s hs
      have htowL := jetTowerSum_add_le (I := I) g₀ 2 2 (a + 1)
        (deTurckLieCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
        (lieCorrectionZeroField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
      have hLsum : (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (deTurckLieCoeffField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2) ≤
          ∑ i ∈ Finset.range (a + 1), P0 i :=
        Finset.sum_le_sum fun i hi =>
          hP0j T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) s hs
      have hcsum : (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (lieCorrectionZeroField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2) ≤
          ∑ i ∈ Finset.range (a + 1), PL i :=
        Finset.sum_le_sum fun i hi =>
          hPLj T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) s hs
      have hexpand : (∑ i ∈ Finset.range (a + 1), (4 * P0 i + 4 * PL i)) =
          4 * (∑ i ∈ Finset.range (a + 1), P0 i) + 4 * (∑ i ∈ Finset.range (a + 1), PL i) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      linarith only [htow, hsc, hRj, htowL, hLsum, hcsum, hexpand]
    have htower := pathIntegralCoeffField_jetL2_tower_le (I := I) g₀ 2 a Ψ₀ hSI hSopen hj0
      hjet
    rw [← hC₀def] at htower
    refine le_trans htower (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)
  · have hnn : (0 : ℝ) ≤ 8 * Br ^ 2 + 2 * ∑ i ∈ Finset.range (a + 1), P1 i := by
      have hsum : (0 : ℝ) ≤ ∑ i ∈ Finset.range (a + 1), P1 i :=
        Finset.sum_nonneg fun i _ => hP1_nn i
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg Br))
        (mul_nonneg (by norm_num) hsum)
    have hjet : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i (Ψ₁ s)‖ ^ 2) ≤
          Real.sqrt (8 * Br ^ 2 + 2 * ∑ i ∈ Finset.range (a + 1), P1 i) ^ 2 := by
      intro s hs
      rw [Real.sq_sqrt hnn]
      simp only [hΨ₁def]
      have htow := jetTowerSum_add_le (I := I) g₀ 3 2 (a + 1)
        ((-2 : ℝ) • linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' s)
        (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
      have hsc : (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
          ((-2 : ℝ) • linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' s)‖ ^ 2) =
          4 * ∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
            (linearizedRicciFirstOrderField (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [iteratedCovGrad_smul, norm_smul]
        rw [show ‖(-2 : ℝ)‖ = 2 by rw [Real.norm_eq_abs]; norm_num]
        ring
      have hRj := (hJr T T' hδ_le hδ hδ'_le hδ' hTball hT'ball).2.1 s hs
      have hLsum : (∑ i ∈ Finset.range (a + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2) ≤
          ∑ i ∈ Finset.range (a + 1), P1 i :=
        Finset.sum_le_sum fun i hi =>
          hP1j T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) s hs
      linarith only [htow, hsc, hRj, hLsum]
    have htower := pathIntegralCoeffField_jetL2_tower_le (I := I) g₀ 3 a Ψ₁ hSI hSopen hj1
      hjet
    rw [← hC₁def] at htower
    refine le_trans htower (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_deTurckMetricPrincipalDefectTotal_background_curvatureContraction_of_symm
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ K₀ : SmoothCcTensor g₀ 2 2,
      ∀ (S : SmoothCcTensor g₀ 0 2),
        (∀ (x : M) (v w : TangentSpace I x),
          Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ S x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ S x w v)
            →
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀
              - DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient
                  (I := I) (M := M) g₀ g₀)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) =
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 K₀ (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 S) := by
  classical
  let Φd : SmoothCcTensor g₀ 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀
      - DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient
          (I := I) (M := M) g₀ g₀
  have hA : ∀ W : SmoothCcTensor g₀ 0 4,
      (∀ (x : M) (u₀ u₁ u₂ u₃ : E),
        unitModel (I := I) (M := M) g₀ 4 W x ![u₀, u₁, u₂, u₃] =
          unitModel (I := I) (M := M) g₀ 4 W x ![u₁, u₀, u₂, u₃]) →
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φd W = 0 := by
    intro W hW
    exact deTurckMetricPrincipalDefectTotal_background_apply_eq_cometricDoubleTraceCoefficient_apply_of_slotZeroOneSymm
      (I := I) (M := M) g₀ W hW
  obtain ⟨K, hK⟩ :=
    exists_curvatureContractionCoefficient_of_annihilates_symmetric_slots (I := I) (M := M) g₀ Φd hA
  refine ⟨K, ?_⟩
  intro S hSsymm
  simpa [CovariantGradient.iteratedCovGrad_zero] using hK S


end DifferentialGeometry.Analysis.Spectral

end
