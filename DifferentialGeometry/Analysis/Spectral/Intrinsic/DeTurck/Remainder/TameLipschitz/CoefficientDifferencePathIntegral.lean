module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.Application
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartRicciDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.CovariantDerivativePathIntegral
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)

open DifferentialGeometry.RicciFlow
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

private theorem mixed_weighted_square_term_le {w Λ N A : ℝ}
    (hw : w ≤ 1) (hN : N ^ 2 ≤ A) :
    w * (Λ ^ 2 * N ^ 2) ≤ Λ ^ 2 * A := by
  calc
    w * (Λ ^ 2 * N ^ 2) ≤ 1 * (Λ ^ 2 * N ^ 2) :=
      mul_le_mul_of_nonneg_right hw (mul_nonneg (sq_nonneg Λ) (sq_nonneg N))
    _ = Λ ^ 2 * N ^ 2 := one_mul _
    _ ≤ Λ ^ 2 * A := mul_le_mul_of_nonneg_left hN (sq_nonneg Λ)

private theorem mixed_grid_sum_const_le (k : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ i ∈ Finset.range (k + 1), ∑ _l ∈ Finset.range (k + 1 - i), c) ≤
      (k + 1 : ℝ) ^ 2 * c := by
  have hinner : ∀ i ∈ Finset.range (k + 1),
      (∑ _l ∈ Finset.range (k + 1 - i), c) ≤ (k + 1 : ℝ) * c := by
    intro i _
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.sub_le (k + 1) i) hc
  calc
    (∑ i ∈ Finset.range (k + 1), ∑ _l ∈ Finset.range (k + 1 - i), c)
        ≤ ∑ _i ∈ Finset.range (k + 1), (k + 1 : ℝ) * c := Finset.sum_le_sum hinner
    _ = (k + 1 : ℝ) ^ 2 * c := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one,
        pow_two, mul_assoc]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma jetTowerSum_add_le (g₀ : SmoothRiemannianMetric I M) (r s n : ℕ)
    (A B : SmoothCcTensor g₀ r s) :
    (∑ i ∈ Finset.range n, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i (A + B)‖ ^ 2) ≤
      2 * (∑ i ∈ Finset.range n, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i A‖ ^ 2) +
        2 * (∑ i ∈ Finset.range n, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i B‖ ^ 2) := by
  have hterm : ∀ i ∈ Finset.range n,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i (A + B)‖ ^ 2 ≤
        2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i A‖ ^ 2 +
          2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i B‖ ^ 2 := by
    intro i _
    rw [iteratedCovGrad_add (I := I) g₀ r s i A B]
    have htri := norm_add_le (CovariantGradient.iteratedCovGrad (I := I) g₀ r s i A)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ r s i B)
    have hnnA : 0 ≤ ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i A‖ := norm_nonneg _
    have hnnB : 0 ≤ ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i B‖ := norm_nonneg _
    have hnnsum : 0 ≤ ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i A +
        CovariantGradient.iteratedCovGrad (I := I) g₀ r s i B‖ := norm_nonneg _
    have hsq : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i A +
          CovariantGradient.iteratedCovGrad (I := I) g₀ r s i B‖ ^ 2 ≤
        (‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i A‖ +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i B‖) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul htri htri hnnsum (by positivity)
    nlinarith [hsq, hnnA, hnnB, sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i A‖ -
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i B‖)]
  calc (∑ i ∈ Finset.range n, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i (A + B)‖ ^ 2)
      ≤ ∑ i ∈ Finset.range n, (2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i A‖ ^ 2 +
          2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i B‖ ^ 2) := Finset.sum_le_sum hterm
    _ = 2 * (∑ i ∈ Finset.range n, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i A‖ ^ 2) +
          2 * (∑ i ∈ Finset.range n, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s i B‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

omit [CompactSpace M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem termField_covGrad_step_jointSmooth
    (g₀ : SmoothRiemannianMetric I M) (r sIdx : ℕ)
    (Ψ : ℝ → SmoothCcTensor g₀ r sIdx) (S : Set ℝ)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r sIdx ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r sIdx ℝ E)
        (E := fun z : M => TensorRSSpace r sIdx I z) q.1 ((Ψ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r (sIdx + 1) ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r (sIdx + 1) ℝ E)
        (E := fun z : M => TensorRSSpace r (sIdx + 1) I z) q.1
        ((covGrad (I := I) (M := M) g₀ r sIdx (Ψ q.2)).toSection q.1))
      ((Set.univ : Set M) ×ˢ S) :=
  DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.covGrad_step_jointContMDiffOn
    (I := I) (M := M) g₀ r sIdx Ψ S hjoint

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem termField_jointSmooth_riemannianFiberNormSq_jointContinuous
    (g₀ : SmoothRiemannianMetric I M) (r sIdx : ℕ)
    (Ψ : ℝ → SmoothCcTensor g₀ r sIdx) (S : Set ℝ)
    (hSI : Set.Icc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r sIdx ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r sIdx ℝ E)
        (E := fun z : M => TensorRSSpace r sIdx I z) q.1 ((Ψ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S)) :
    ContinuousOn (fun p : ℝ × M =>
      riemannianFiberNormSq (I := I) (M := M) g₀ r sIdx p.2 ((Ψ p.1).toSection p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
  have hIccprod : (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) ⊆
      (fun p : ℝ × M => (p.2, p.1)) ⁻¹' ((Set.univ : Set M) ×ˢ S) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    exact ⟨Set.mem_univ _, hSI ht⟩
  have hswapCont : Continuous (fun p : ℝ × M => (p.2, p.1)) := by fun_prop
  have hv : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' (TensorRSModel r sIdx ℝ E)
        (E := fun z : M => TensorRSSpace r sIdx I z) p.2 ((Ψ p.1).toSection p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
    refine (hjoint.continuousOn.comp hswapCont.continuousOn hIccprod).congr ?_
    rintro ⟨t, x⟩ -
    rfl
  have hψ : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk'
        (TensorRSModel r sIdx ℝ E →L[ℝ] TensorRSModel r sIdx ℝ E →L[ℝ] ℝ)
        (E := fun x : M => TensorRSSpace r sIdx I x →L[ℝ] TensorRSSpace r sIdx I x →L[ℝ] ℝ)
        p.2
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g₀ r sIdx p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    ((DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.tensorRSRiemannianInnerCLM_continuous
      (I := I) (M := M) g₀ r sIdx).comp continuous_snd).continuousOn
  have happ : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p.2
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g₀ r sIdx p.2 ((Ψ p.1).toSection p.2) ((Ψ p.1).toSection p.2)))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    ContinuousOn.clm_bundle_apply₂ (F₁ := TensorRSModel r sIdx ℝ E)
      (F₂ := TensorRSModel r sIdx ℝ E) (F₃ := ℝ) (b := fun p : ℝ × M => p.2) hψ hv hv
  have hscalar : ContinuousOn
      (fun p : ℝ × M =>
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g₀ r sIdx p.2 ((Ψ p.1).toSection p.2) ((Ψ p.1).toSection p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
    intro p hp
    have hp2 := ((FiberBundle.continuousWithinAt_totalSpace ℝ
      (fun p : ℝ × M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p.2
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g₀ r sIdx p.2
          ((Ψ p.1).toSection p.2) ((Ψ p.1).toSection p.2)))).mp (happ p hp)).2
    exact hp2
  refine hscalar.congr ?_
  rintro ⟨t, x⟩ -
  simp only
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g₀ r sIdx x
      ((Ψ t).toSection x),
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM_apply]

omit [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
private theorem termField_covGrad_pathIntegral_comm
    (g₀ : SmoothRiemannianMetric I M) (r sIdx : ℕ)
    (Ψ : ℝ → SmoothCcTensor g₀ r sIdx) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r sIdx ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r sIdx ℝ E)
        (E := fun z : M => TensorRSSpace r sIdx I z) q.1 ((Ψ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S))
    (hjg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r (sIdx + 1) ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r (sIdx + 1) ℝ E)
        (E := fun z : M => TensorRSSpace r (sIdx + 1) I z) q.1
        ((covGrad (I := I) (M := M) g₀ r sIdx (Ψ q.2)).toSection q.1))
      ((Set.univ : Set M) ×ˢ S)) :
    covGrad (I := I) (M := M) g₀ r sIdx
        (pathIntegralCoeffField (I := I) (M := M) g₀ r sIdx Ψ S hS hSI hjoint) =
      pathIntegralCoeffField (I := I) (M := M) g₀ r (sIdx + 1)
        (fun t => covGrad (I := I) (M := M) g₀ r sIdx (Ψ t)) S hS hSI hjg :=
  DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.covGrad_pathIntegral_comm
    (I := I) (M := M) g₀ r sIdx Ψ S hS hSI hjoint hjg

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem pathIntegralCoeffField_congr
    (g₀ : SmoothRiemannianMetric I M) (r sIdx : ℕ)
    (Ψ₁ Ψ₂ : ℝ → SmoothCcTensor g₀ r sIdx) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hj₁ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r sIdx ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r sIdx ℝ E)
        (E := fun z : M => TensorRSSpace r sIdx I z) q.1 ((Ψ₁ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S))
    (hj₂ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r sIdx ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r sIdx ℝ E)
        (E := fun z : M => TensorRSSpace r sIdx I z) q.1 ((Ψ₂ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S))
    (hΨ : Ψ₁ = Ψ₂) :
    pathIntegralCoeffField (I := I) (M := M) g₀ r sIdx Ψ₁ S hS hSI hj₁ =
      pathIntegralCoeffField (I := I) (M := M) g₀ r sIdx Ψ₂ S hS hSI hj₂ := by
  subst hΨ
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rfl

omit [CompactSpace M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem termField_iteratedCovGrad_jointSmooth
    (g₀ : SmoothRiemannianMetric I M) (r sIdx i : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r sIdx) (S : Set ℝ)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r sIdx ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r sIdx ℝ E)
        (E := fun z : M => TensorRSSpace r sIdx I z) q.1 ((Φ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r (sIdx + i) ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r (sIdx + i) ℝ E)
        (E := fun z : M => TensorRSSpace r (sIdx + i) I z) q.1
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i (Φ q.2)).toSection q.1))
      ((Set.univ : Set M) ×ˢ S) := by
  induction i with
  | zero => exact hjoint
  | succ j ih =>
    exact termField_covGrad_step_jointSmooth (I := I) g₀ r (sIdx + j)
      (fun t => CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx j (Φ t)) S ih

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem termField_iteratedCovGrad_riemannianFiberNormSq_jointContinuous
    (g₀ : SmoothRiemannianMetric I M) (r sIdx i : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r sIdx) (S : Set ℝ)
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r sIdx ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r sIdx ℝ E)
        (E := fun z : M => TensorRSSpace r sIdx I z) q.1 ((Φ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S)) :
    ContinuousOn (fun p : ℝ × M =>
      riemannianFiberNormSq (I := I) (M := M) g₀ r (sIdx + i) p.2
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i (Φ p.1)).toSection p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
  termField_jointSmooth_riemannianFiberNormSq_jointContinuous (I := I) g₀ r (sIdx + i)
    (fun t => CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i (Φ t)) S
    (by rw [Set.uIcc_of_le (zero_le_one (α := ℝ))] at hSI; exact hSI)
    (termField_iteratedCovGrad_jointSmooth (I := I) g₀ r sIdx i Φ S hjoint)

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem termField_iteratedCovGrad_normSq_intervalIntegrable
    (g₀ : SmoothRiemannianMetric I M) (r sIdx i : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r sIdx) (S : Set ℝ)
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r sIdx ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r sIdx ℝ E)
        (E := fun z : M => TensorRSSpace r sIdx I z) q.1 ((Φ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S)) :
    IntervalIntegrable
      (fun t : ℝ => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i (Φ t)‖ ^ 2) volume 0 1 := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g₀ with hμ
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  set F : ℝ × M → ℝ := fun p : ℝ × M =>
    riemannianFiberNormSq (I := I) (M := M) g₀ r (sIdx + i) p.2
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i (Φ p.1)).toSection p.2) with hF
  have hFcont : ContinuousOn F (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    termField_iteratedCovGrad_riemannianFiberNormSq_jointContinuous (I := I) g₀ r sIdx i Φ S hSI hjoint
  have hnormsq : ∀ t : ℝ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i (Φ t)‖ ^ 2 = ∫ x, F (t, x) ∂μ := by
    intro t
    rw [SmoothCcTensor.norm_def]
    have hsec : (fun x => TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
          (r := r) (s := sIdx + i) (x := x)
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i (Φ t)).toSection x)) =
        (CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i (Φ t)).toFun := by
      funext x
      rw [SmoothCcTensor.toFun_apply]
    rw [← hsec,
      Integration.L2.Tensor.tensorL2Norm_sq_eq_integral_riemannianFiberNormSq (I := I) (M := M) g₀ r (sIdx + i)
        (fun x => (CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i (Φ t)).toSection x)]
  have hcontInt : ContinuousOn (fun t : ℝ => ∫ x, F (t, x) ∂μ) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_integral_of_compact_support (μ := μ) isCompact_univ hFcont
      (fun _ x _ hx => absurd (Set.mem_univ x) hx)
  have heq : (fun t : ℝ => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i (Φ t)‖ ^ 2) =
      fun t : ℝ => ∫ x, F (t, x) ∂μ := funext hnormsq
  rw [heq]
  exact hcontInt.intervalIntegrable_of_Icc (by norm_num)

omit [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
private theorem termField_iteratedCovGrad_pathIntegral_comm
    (g₀ : SmoothRiemannianMetric I M) (r sIdx i : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r sIdx) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r sIdx ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r sIdx ℝ E)
        (E := fun z : M => TensorRSSpace r sIdx I z) q.1 ((Φ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S))
    (hji : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r (sIdx + i) ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r (sIdx + i) ℝ E)
        (E := fun z : M => TensorRSSpace r (sIdx + i) I z) q.1
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i (Φ q.2)).toSection q.1))
      ((Set.univ : Set M) ×ˢ S)) :
    CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i
        (pathIntegralCoeffField (I := I) (M := M) g₀ r sIdx Φ S hS hSI hjoint) =
      pathIntegralCoeffField (I := I) (M := M) g₀ r (sIdx + i)
        (fun t => CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx i (Φ t)) S hS hSI hji := by
  induction i with
  | zero =>
    rw [CovariantGradient.iteratedCovGrad_zero]
    exact pathIntegralCoeffField_congr (I := I) g₀ r sIdx Φ
      (fun t => CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx 0 (Φ t)) S hS hSI hjoint hji
      (by funext t; rw [CovariantGradient.iteratedCovGrad_zero])
  | succ j ih =>
    have hjg_j : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r (sIdx + j) ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r (sIdx + j) ℝ E)
          (E := fun z : M => TensorRSSpace r (sIdx + j) I z) q.1
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx j (Φ q.2)).toSection q.1))
        ((Set.univ : Set M) ×ˢ S) :=
      termField_iteratedCovGrad_jointSmooth (I := I) g₀ r sIdx j Φ S hjoint
    have hjgsucc : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, TensorRSModel r (sIdx + j + 1) ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r (sIdx + j + 1) ℝ E)
          (E := fun z : M => TensorRSSpace r (sIdx + j + 1) I z) q.1
          ((covGrad (I := I) (M := M) g₀ r (sIdx + j)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx j (Φ q.2))).toSection q.1))
        ((Set.univ : Set M) ×ˢ S) :=
      termField_covGrad_step_jointSmooth (I := I) g₀ r (sIdx + j)
        (fun t => CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx j (Φ t)) S hjg_j
    rw [CovariantGradient.iteratedCovGrad_succ, ih hjg_j]
    rw [termField_covGrad_pathIntegral_comm (I := I) g₀ r (sIdx + j)
      (fun t => CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx j (Φ t)) S hS hSI hjg_j hjgsucc]
    exact pathIntegralCoeffField_congr (I := I) g₀ r (sIdx + j + 1)
      (fun t => covGrad (I := I) (M := M) g₀ r (sIdx + j)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx j (Φ t)))
      (fun t => CovariantGradient.iteratedCovGrad (I := I) g₀ r sIdx (j + 1) (Φ t)) S hS hSI hjgsucc hji
      (by funext t; rw [CovariantGradient.iteratedCovGrad_succ])

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
theorem pathIntegralCoeffField_jetL2_tower_le
    (g₀ : SmoothRiemannianMetric I M) (r a : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r 2) {δ δ' : ℝ}
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (hSopen : IsOpen (metricPerturbationPathDomain (δ := δ) (δ' := δ')))
    (hjoint : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r Φ (δ := δ) (δ' := δ'))
    {B : ℝ}
    (hΦjet : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∑ i ∈ Finset.range (a + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r 2 i (Φ s)‖ ^ 2) ≤ B ^ 2) :
    (∑ i ∈ Finset.range (a + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r 2 i
        (pathIntegralCoeffField (I := I) (M := M) g₀ r 2 Φ
          (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjoint)‖ ^ 2) ≤ B ^ 2 := by
  have hjointC : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r 2 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r 2 ℝ E)
        (E := fun z : M => TensorRSSpace r 2 I z) q.1 ((Φ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := hjoint
  have hji : ∀ i ∈ Finset.range (a + 1),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r (2 + i) ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r (2 + i) ℝ E)
          (E := fun z : M => TensorRSSpace r (2 + i) I z) q.1
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ r 2 i (Φ q.2)).toSection q.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    fun i _ => termField_iteratedCovGrad_jointSmooth (I := I) g₀ r 2 i Φ
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hjointC
  have hci : ∀ i ∈ Finset.range (a + 1), ∀ x : M,
      ContinuousOn (fun t : ℝ =>
        TensorRSSpace.toModel ((CovariantGradient.iteratedCovGrad (I := I) g₀ r 2 i (Φ t)).toSection x))
        (Set.Icc (0 : ℝ) 1) := by
    intro i hi x
    exact (jointContMDiff_toModel_continuous_slice (I := I) g₀ r (2 + i)
      (fun t => CovariantGradient.iteratedCovGrad (I := I) g₀ r 2 i (Φ t))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) (hji i hi) x).mono
      (by rw [← Set.uIcc_of_le (zero_le_one (α := ℝ))]; exact hSI)
  have hri : ∀ i ∈ Finset.range (a + 1),
      ContinuousOn (fun p : ℝ × M =>
        riemannianFiberNormSq (I := I) (M := M) g₀ r (2 + i) p.2
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ r 2 i (Φ p.1)).toSection p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    fun i _ => termField_iteratedCovGrad_riemannianFiberNormSq_jointContinuous (I := I) g₀ r 2 i Φ
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSI hjointC
  have hii : ∀ i ∈ Finset.range (a + 1),
      IntervalIntegrable
        (fun t : ℝ => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r 2 i (Φ t)‖ ^ 2) volume 0 1 :=
    fun i _ => termField_iteratedCovGrad_normSq_intervalIntegrable (I := I) g₀ r 2 i Φ
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSI hjointC
  have hcomm : ∀ (i : ℕ) (hi : i ∈ Finset.range (a + 1)),
      CovariantGradient.iteratedCovGrad (I := I) g₀ r 2 i
          (pathIntegralCoeffField (I := I) (M := M) g₀ r 2 Φ
            (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjoint) =
        pathIntegralCoeffField (I := I) (M := M) g₀ r (2 + i)
          (fun t => CovariantGradient.iteratedCovGrad (I := I) g₀ r 2 i (Φ t))
          (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI (hji i hi) :=
    fun i hi => termField_iteratedCovGrad_pathIntegral_comm (I := I) g₀ r 2 i Φ
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjointC (hji i hi)
  exact Tensor.CovGrad.Parametric.iteratedCovGrad_pathIntegralCoeffField_jetL2_le (I := I) (M := M) g₀ r 2 a Φ B
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjoint hΦjet hji hci hri hii hcomm

end DifferentialGeometry.Analysis.Spectral

end
