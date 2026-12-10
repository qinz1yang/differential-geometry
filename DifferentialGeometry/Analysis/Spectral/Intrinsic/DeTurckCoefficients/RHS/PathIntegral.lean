module

public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Symmetry
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Realization.Section
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetIntegral

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Bundle Manifold DifferentialGeometry.Geometry.TensorField ContinuousLinearMap MeasureTheory
    intervalIntegral
open scoped Topology Manifold BigOperators ContDiff

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [SigmaCompactSpace M] [T2Space M]
  [I.Boundaryless] [BoundarylessManifold I M]

private local instance instCompleteSpaceE : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

def deTurckRHSAtMetricPerturbation
    (g₀ g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ) :
    SmoothCcTensor g₀ 0 2 where
  toSection :=
    (Parabolic.DeTurckRicci.RHS.deTurckRHSSection (I := I) g_bg
      (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ)).toSection
  hasCompactSupport :=
    (Parabolic.DeTurckRicci.RHS.deTurckRHSSection (I := I) g_bg
      (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ)).hasCompactSupport

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem rhs_top_path_joint
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 4
      (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)) (δ := δ) (δ' := δ') := by
  have hLie := Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderPrincipalCoeff_metricPerturbationPath_jointSmooth
    (I := I) g₀ T T' hδ hδ'
  have hLich := Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.linearizedRicci_secondOrderFieldLichnerowicz_jointSmooth
    (I := I) g₀ T T' hδ hδ'
  have hadd := joint_rs_add (I := I) (r := 4) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ =>
      (Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' p.2).toSection p.1)
    (fun p : M × ℝ =>
      (Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' p.2).toSection p.1)
    hLich hLich
  have hsub := joint_rs_sub (I := I) (r := 4) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ =>
      (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderPrincipalCoeff (I := I) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)).toSection p.1)
    (fun p : M × ℝ =>
      (Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' p.2).toSection p.1 +
        (Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' p.2).toSection p.1)
    hLie hadd
  refine hsub.congr (fun p _ => ?_)
  beta_reduce
  refine congrArg (fun t => TotalSpace.mk' (TensorRSModel 4 2 ℝ E)
    (E := fun z : M => TensorRSSpace 4 2 I z) p.1 t) ?_
  rw [deTurckMetricPrincipalDefectTotal_metricPerturbationPath_eq (I := I) (M := M) g₀ T T' hδ hδ' p.2,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]

def rhsTopPathIntegral
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    SmoothCcTensor g₀ 4 2 :=
  pathIntegralCoeffField (I := I) (M := M) g₀ 4 2
    (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)
    (rhs_top_path_joint (I := I) (M := M) g₀ T T' hδ hδ')

def ricciDeTurckRemainderZeroOrderPathIntegral
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    SmoothCcTensor g₀ 2 2 :=
  pathIntegralCoeffField (I := I) (M := M) g₀ 2 2
    (fun s => CovariantJetCancellation.ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)
    (CovariantJetCancellation.ricciDeTurckRemainderZeroOrderCoefficient_path_joint (I := I) (M := M) g₀ g_bg T T' hδ hδ')

def ricciDeTurckRemainderFirstOrderPathIntegral
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    SmoothCcTensor g₀ 3 2 :=
  pathIntegralCoeffField (I := I) (M := M) g₀ 3 2
    (fun s => CovariantJetCancellation.ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)
    (CovariantJetCancellation.ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g₀ g_bg T T' hδ hδ')

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma ricciDeTurckRemainderFirstOrderPathIntegral_toModel
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T') δ') (x : M) :
    TensorRSSpace.toModel
        ((ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M)
          g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ').toSection x) =
      ∫ s in (0 : ℝ)..1, TensorRSSpace.toModel
        ((CovariantJetCancellation.ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M)
          g₀ g_bg T T' hδ hδ' s).toSection x) := by
  unfold ricciDeTurckRemainderFirstOrderPathIntegral
  exact pathIntegralCoeffField_toModel (I := I) (M := M) g₀ 3 2 _ _ _ _ _ x

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem rhs_chart_sum_one
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) :
    rhsChartSum (I := I) g₀ g_bg T T' hδ hδ' x v w 1 =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
  classical
  rw [rhsChartSum, metricPerturbationPath_one (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ']
  simp only [DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis_repr, DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply]
  calc
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) k *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) i *
          Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg
            (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x k x) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [Chart.deTurckRicciRHS_chartBasisVecFiber_eq_chartDeTurckRicciRHS
        (I := I) (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) g_bg x i k
        (self_mem_chartLeviCivitaGoodSet (I := I) x)]
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) k *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) i *
          Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg
            (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x k x)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [Parabolic.DeTurckRicci.RHS.deTurckRicciRHS_symm (I := I) g_bg
        (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) x]
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) k *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) i *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
            (deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ) x
            ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i] := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [unitModel_of_deTurckRHSSection_realize (I := I) g₀ g_bg T hδ_lt hδ
        (deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ) rfl]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, chartBasisVecFiber_self,
        DifferentialGeometry.Geometry.Coordinates.Frame.tangent_model_equiv_symm_chart_basis]
    _ = _ := Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.unitModel_basis_expand_two (I := I) (M := M) g₀
      (deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ) x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
        tangentSpaceModelContinuousLinearEquiv (I := I) x w]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem rhs_chart_sum_zero
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) :
    rhsChartSum (I := I) g₀ g_bg T T' hδ hδ' x v w 0 =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ') x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
  classical
  rw [rhsChartSum, metricPerturbationPath_zero (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ']
  simp only [DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis_repr, DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply]
  calc
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) k *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) i *
          Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg
            (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ') x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x k x) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [Chart.deTurckRicciRHS_chartBasisVecFiber_eq_chartDeTurckRicciRHS
        (I := I) (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ') g_bg x i k
        (self_mem_chartLeviCivitaGoodSet (I := I) x)]
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) k *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) i *
          Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg
            (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ') x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x k x)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [Parabolic.DeTurckRicci.RHS.deTurckRicciRHS_symm (I := I) g_bg
        (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ') x]
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) k *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) i *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
            (deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ') x
            ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i] := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [unitModel_of_deTurckRHSSection_realize (I := I) g₀ g_bg T' hδ'_lt hδ'
        (deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ') rfl]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, chartBasisVecFiber_self,
        DifferentialGeometry.Geometry.Coordinates.Frame.tangent_model_equiv_symm_chart_basis]
    _ = _ := Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.unitModel_basis_expand_two (I := I) (M := M) g₀
      (deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ') x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
        tangentSpaceModelContinuousLinearEquiv (I := I) x w]

omit [SigmaCompactSpace M] in
theorem de_turck_rhs_at_metric_perturbation_sub_eq_path_integrals
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x v w = MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x w v)
    (hT'symm : ∀ (x : M) (v w : TangentSpace I x),
      MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x v w = MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x w v)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ -
        deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ' =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
          (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
            hδ_lt hδ hδ'_lt hδ')
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
          (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
            hδ_lt hδ hδ'_lt hδ')
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T')) +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
            hδ_lt hδ hδ'_lt hδ')
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T')) := by
  classical
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ) (δ' := δ') := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt
  have hSopen : IsOpen (metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    metricPerturbationPathDomain_isOpen
  set Ψ₀ : ℝ → SmoothCcTensor g₀ 2 2 := fun s =>
    CovariantJetCancellation.ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s with hΨ₀def
  set Ψ₁ : ℝ → SmoothCcTensor g₀ 3 2 := fun s =>
    CovariantJetCancellation.ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s with hΨ₁def
  set Ψ₂ : ℝ → SmoothCcTensor g₀ 4 2 := fun s =>
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) with hΨ₂def
  have hj0 : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2 Ψ₀
      (δ := δ) (δ' := δ') := by
    rw [hΨ₀def]
    exact CovariantJetCancellation.ricciDeTurckRemainderZeroOrderCoefficient_path_joint (I := I) (M := M) g₀ g_bg T T' hδ hδ'
  have hj1 : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 3 Ψ₁
      (δ := δ) (δ' := δ') := by
    rw [hΨ₁def]
    exact CovariantJetCancellation.ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g₀ g_bg T T' hδ hδ'
  have hj2 : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 4 Ψ₂
      (δ := δ) (δ' := δ') := by
    rw [hΨ₂def]
    exact rhs_top_path_joint (I := I) (M := M) g₀ T T' hδ hδ'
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
  have hPi0 : ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
      hδ_lt hδ hδ'_lt hδ' =
      pathIntegralCoeffField (I := I) (M := M) g₀ 2 2 Ψ₀
        (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj0 := rfl
  have hPi1 : ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
      hδ_lt hδ hδ'_lt hδ' =
      pathIntegralCoeffField (I := I) (M := M) g₀ 3 2 Ψ₁
        (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj1 := rfl
  have hPi2 : rhsTopPathIntegral (I := I) (M := M) g₀ T T'
      hδ_lt hδ hδ'_lt hδ' =
      pathIntegralCoeffField (I := I) (M := M) g₀ 4 2 Ψ₂
        (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj2 := rfl
  apply Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.unitModel_sub2_apply_local]
  have hone := rhs_chart_sum_one (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
  have hzero := rhs_chart_sum_zero (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hone hzero
  rw [← hone, ← hzero]
  rw [rhsSum_sub_eq_int (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x]
  have hI0 : IntervalIntegrable (fun s : ℝ =>
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 (Ψ₀ s)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))) x ![v 0, v 1])
      volume 0 1 :=
    coeffApp_integrable (I := I) (M := M) g₀ 2 2 Ψ₀
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSI hc0 x ![v 0, v 1]
  have hI1 : IntervalIntegrable (fun s : ℝ =>
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 (Ψ₁ s)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))) x ![v 0, v 1])
      volume 0 1 :=
    coeffApp_integrable (I := I) (M := M) g₀ 3 2 Ψ₁
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSI hc1 x ![v 0, v 1]
  have hI2 : IntervalIntegrable (fun s : ℝ =>
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 (Ψ₂ s)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x ![v 0, v 1])
      volume 0 1 :=
    coeffApp_integrable (I := I) (M := M) g₀ 4 2 Ψ₂
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSI hc2 x ![v 0, v 1]
  have hintegrand : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
      rhsSumSlope (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
          x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) s =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 (Ψ₀ s)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))) x ![v 0, v 1] +
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 (Ψ₁ s)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))) x ![v 0, v 1] +
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 (Ψ₂ s)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x ![v 0, v 1] := by
    rw [MeasureTheory.ae_iff]
    have hnull : volume ({1} : Set ℝ) = 0 := by simp
    refine MeasureTheory.measure_mono_null (fun s hs => ?_) hnull
    rw [Set.mem_ofPred_eq, Classical.not_imp] at hs
    obtain ⟨hsmem, hsneq⟩ := hs
    rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hsmem
    rw [Set.mem_singleton_iff]
    by_contra hne
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hsmem.1, lt_of_le_of_ne hsmem.2 hne⟩
    refine hsneq ?_
    simpa only [hΨ₀def, hΨ₁def, hΨ₂def, Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.unitModel_add2_apply,
      ContinuousLinearEquiv.apply_symm_apply] using
      CovariantJetCancellation.ricciDeTurckRemainderSlope_eq_terms (I := I) g₀ g_bg T T' hTsymm hT'symm
        hδ_lt hδ hδ'_lt hδ' x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) hsIoo
  rw [intervalIntegral.integral_congr_ae hintegrand]
  rw [intervalIntegral.integral_add (hI0.add hI1) hI2,
    intervalIntegral.integral_add hI0 hI1]
  rw [Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.unitModel_add2_apply, Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.unitModel_add2_apply, hPi0, hPi1, hPi2]
  rw [pathIntegralCoeffField_operatorFieldApplication_eq (I := I) (M := M) g₀ 2 2 Ψ₀
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj0 hc0,
    pathIntegralCoeffField_operatorFieldApplication_eq (I := I) (M := M) g₀ 3 2 Ψ₁
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj1 hc1,
    pathIntegralCoeffField_operatorFieldApplication_eq (I := I) (M := M) g₀ 4 2 Ψ₂
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hj2 hc2]

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS
