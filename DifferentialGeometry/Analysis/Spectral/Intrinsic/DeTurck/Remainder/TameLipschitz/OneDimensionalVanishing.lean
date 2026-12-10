module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.Application
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartLieDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
public import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
public import DifferentialGeometry.Analysis.Multilinear.Permutation
import all DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.RicciFlow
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

omit [NeZero (Module.finrank ℝ E)] in
lemma dim1_domDomCongr_eq (h1 : Module.finrank ℝ E = 1) {d : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin d => E) ℝ) (ρ : Equiv.Perm (Fin d)) :
    ContinuousMultilinearMap.domDomCongr ρ f = f := by
  ext v
  exact congrArg (fun g : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d => E) ℝ => g v)
    (MultilinearMap.domDomCongr_eq_of_finrank_eq_one h1 f.toMultilinearMap ρ)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma dim1_slotPermCLM_eq (h1 : Module.finrank ℝ E = 1) {d : ℕ}
    (ρ : Equiv.Perm (Fin d)) (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x) :
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) ρ x D = D := by
  rw [DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM_apply]
  rw [dim1_domDomCongr_eq h1 (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D) ρ]
  exact DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel_toModel (𝕜 := ℝ) D

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma ricciCometricFourTraceCLM_eq_zero_of_finrank_eq_one (h1 : Module.finrank ℝ E = 1)
    (g₁ : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.ricciCometricFourTraceCLM
      (I := I) g₁ x = 0 := by
  rw [DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.ricciCometricFourTraceCLM]
  have hF : ∀ ρ₁ ρ₂ ρ₃ : Equiv.Perm (Fin 4),
      (DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace.cometricDoubleTraceFib
            (I := I) g₁ 2 x).comp
          (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) ρ₁ x)
        + (DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace.cometricDoubleTraceFib
            (I := I) g₁ 2 x).comp
          (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) ρ₂ x)
        - DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace.cometricDoubleTraceFib
            (I := I) g₁ 2 x
        - (DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace.cometricDoubleTraceFib
            (I := I) g₁ 2 x).comp
          (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) ρ₃ x)
        = 0 := by
    intro ρ₁ ρ₂ ρ₃
    apply ContinuousLinearMap.ext
    intro Z
    rw [sub_apply, sub_apply,
      add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    rw [dim1_slotPermCLM_eq (I := I) h1 ρ₁ x Z, dim1_slotPermCLM_eq (I := I) h1 ρ₂ x Z,
      dim1_slotPermCLM_eq (I := I) h1 ρ₃ x Z]
    rw [zero_apply]
    abel
  rw [hF]
  rw [smul_zero]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma dim1_linearizedRicciConnectionDifferenceOrder0CoeffField_eq_zero
    (h1 : Module.finrank ℝ E = 1) (g₀ g₁ : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
      (I := I) (M := M) g₀ g₁ = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw
    [Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField_toSection]
  change
    (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CometricTracedCLM
      (I := I) g₀ g₁ x) = _
  rw
    [Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CometricTracedCLM]
  rw [ricciCometricFourTraceCLM_eq_zero_of_finrank_eq_one (I := I) h1 g₁ x]
  rw [ContinuousLinearMap.zero_comp]
  rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
lemma dim1_ricciOrderZeroRiemannCoeff_eq_zero (h1 : Module.finrank ℝ E = 1)
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff
      (I := I) (M := M) g₀ g₁ = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff_toSection]
  change (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofCLM
      (DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) g₁ x)) = _
  have hfib : DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib
      (I := I) g₁ x = 0 := by
    rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib]
    apply ContinuousLinearMap.ext
    intro D
    apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective (𝕜 := ℝ)
    apply ContinuousMultilinearMap.ext
    intro v
    rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFibFixedFrame_toModel]
    have hz : ∀ a b : Fin (Module.finrank ℝ E),
        (g₁.inner x) (DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g₁)
        (hcov := by
          exact (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₁)) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g₁ x a x)
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g₁ x b x))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) *
          D.toModel ![
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame
                (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame
                (I := I) g₁ x b x)] = 0 := by
      intro a b
      let : (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g₁).ContMDiffCovariantDerivative ∞ := by
        exact (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₁)
      rw [riemannOp_eq_zero_of_finrank_le_one
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection g₁) h1.le]
      rw [map_zero, zero_apply, zero_mul]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hz a b))]
    rw [Finset.sum_const, Finset.sum_const]
    simp only [smul_zero, mul_zero]
    have : (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (𝕜 := ℝ)
        ((0 : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I x) D)) v = 0 := by
      change (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (𝕜 := ℝ)
        ((0 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x) D)) v = 0
      rw [zero_apply]
      rw [show (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (𝕜 := ℝ)
        (0 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)) = 0 from map_zero _]
      rfl
    rw [this]
  rw [hfib]
  rfl

end DifferentialGeometry.Analysis.Spectral

end
