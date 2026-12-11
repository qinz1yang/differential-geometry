module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.L2JetMoser
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.TameBounds

public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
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

lemma finset_range_subset_range_of_le {m n : ℕ} (h : m ≤ n) :
    Finset.range m ⊆ Finset.range n := by
  intro x hx
  exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) h)

private theorem inverseMetricDifferenceSlotCoefficient_jetL2_allOrder_tame (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ j, 0 ≤ K j) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ j : ℕ,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤
            K j * (1 + ∑ q ∈ Finset.range (j + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2) := by
  classical
  obtain ⟨C, hC_nn, hCp⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_inverseMetricDifferenceSlotCoefficient_diagonalProductGrid_le (I := I) (M := M)
      g₀ hδ₀
  obtain ⟨Kt, hKt_nn, hKt⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun j => C j * Kt j, fun j => mul_nonneg (hC_nn j) (hKt_nn j), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδP hPball j
  obtain ⟨hint, hbound⟩ := hKt P hPball j
  have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 2 (2 + j)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁))
    (fun x => C j * ∑ n ∈ Finset.range (j + 1),
      ∑ e ∈ Finset.Nat.antidiagonalTuple n j,
        ∏ m : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
    (hint.const_mul (C j))
    (fun x => hCp g₁ P htie hδ_le hδ0 hδP j x)
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans hbound (le_of_eq rfl)) (hC_nn j)

set_option backward.isDefEq.respectTransparency false in
theorem traceHessianCoeff_jetL2_sum_le_of_uniform_jet_bound (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Q : ℕ → ℝ, (∀ i, 0 ≤ Q i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ i : ℕ,
          ∑ n ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
              (traceHessianCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
            Q i * (1 + ∑ q ∈ Finset.range (i + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2) := by
  classical
  obtain ⟨Cth, hCth_nn, hCth⟩ :=
    traceHessianCoeff_sub_background_jetL2_le_inverseMetricDifferenceSlotCoefficient_jetL2 (I := I) (M := M) g₀
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    inverseMetricDifferenceSlotCoefficient_jetL2_allOrder_tame (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => 2 * (∑ n ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
          (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2)
      + 2 * (∑ n ∈ Finset.range (i + 1), Cth n) * (∑ q ∈ Finset.range (i + 1), Kg q),
    fun i => by
      have h1 : (0 : ℝ) ≤ ∑ n ∈ Finset.range (i + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 :=
        Finset.sum_nonneg fun n _ => sq_nonneg _
      have h2 : (0 : ℝ) ≤ ∑ n ∈ Finset.range (i + 1), Cth n :=
        Finset.sum_nonneg fun n _ => hCth_nn n
      have h3 : (0 : ℝ) ≤ ∑ q ∈ Finset.range (i + 1), Kg q :=
        Finset.sum_nonneg fun q _ => hKg_nn q
      positivity, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδP hPball i
  set W : ℝ := 1 + ∑ q ∈ Finset.range (i + 1),
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 with hW_def
  have hW1 : (1 : ℝ) ≤ W := by
    rw [hW_def]
    have : (0 : ℝ) ≤ ∑ q ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hW_nn : (0 : ℝ) ≤ W := le_trans zero_le_one hW1
  have hgterm : ∀ q ∈ Finset.range (i + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 q (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤
        Kg q * W := by
    intro q hq
    have hq_le : q + 1 ≤ i + 1 := by
      have := Finset.mem_range.mp hq; omega
    refine le_trans (hKg g₁ P htie hδ_le hδ0 hδP hPball q) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKg_nn q)
    rw [hW_def]
    have hmono : ∑ q' ∈ Finset.range (q + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q' P‖ ^ 2 ≤
        ∑ q' ∈ Finset.range (i + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q' P‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (finset_range_subset_range_of_le hq_le) (fun _ _ _ => sq_nonneg _)
    linarith
  have hgsum : ∑ q ∈ Finset.range (i + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 q (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤
      (∑ q ∈ Finset.range (i + 1), Kg q) * W := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hgterm
  have hterm : ∀ n ∈ Finset.range (i + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n (traceHessianCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
        2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2
          + 2 * Cth n * ∑ j ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 := by
    intro n hn
    have hn_le : n + 1 ≤ i + 1 := by
      have := Finset.mem_range.mp hn; omega
    have hsplit : traceHessianCoeff (I := I) (M := M) g₀ g₁ =
        (traceHessianCoeff (I := I) (M := M) g₀ g₁
          - traceHessianCoeff (I := I) (M := M) g₀ g₀)
        + traceHessianCoeff (I := I) (M := M) g₀ g₀ := by
      rw [sub_add_cancel]
    have hadd := lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 4 2 n
      (traceHessianCoeff (I := I) (M := M) g₀ g₁
        - traceHessianCoeff (I := I) (M := M) g₀ g₀)
      (traceHessianCoeff (I := I) (M := M) g₀ g₀)
    have hdiff := hCth g₁ n
    have hdiff_wide : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
        (traceHessianCoeff (I := I) (M := M) g₀ g₁
          - traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤
        Cth n * ∑ j ∈ Finset.range (i + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 := by
      refine le_trans hdiff ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCth_nn n)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (finset_range_subset_range_of_le hn_le) (fun _ _ _ => sq_nonneg _)
    calc ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (traceHessianCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2
        = ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            ((traceHessianCoeff (I := I) (M := M) g₀ g₁
              - traceHessianCoeff (I := I) (M := M) g₀ g₀)
            + traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 := by rw [← hsplit]
      _ ≤ 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (traceHessianCoeff (I := I) (M := M) g₀ g₁
              - traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2
          + 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 := hadd
      _ ≤ 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2
          + 2 * Cth n * ∑ j ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 := by
          linarith [hdiff_wide]
  have hgsum_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ n ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
          (traceHessianCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2
      ≤ ∑ n ∈ Finset.range (i + 1),
          (2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
              (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2
            + 2 * Cth n * ∑ j ∈ Finset.range (i + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2) :=
        Finset.sum_le_sum hterm
    _ = 2 * (∑ n ∈ Finset.range (i + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2)
        + 2 * (∑ n ∈ Finset.range (i + 1), Cth n)
          * ∑ j ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 2 * (∑ n ∈ Finset.range (i + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2)
        + 2 * (∑ n ∈ Finset.range (i + 1), Cth n)
          * ((∑ q ∈ Finset.range (i + 1), Kg q) * W) := by
        have h2c : (0 : ℝ) ≤ 2 * (∑ n ∈ Finset.range (i + 1), Cth n) := by
          have : (0 : ℝ) ≤ ∑ n ∈ Finset.range (i + 1), Cth n :=
            Finset.sum_nonneg fun n _ => hCth_nn n
          linarith
        have := mul_le_mul_of_nonneg_left hgsum h2c
        linarith
    _ ≤ (2 * (∑ n ∈ Finset.range (i + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2)
        + 2 * (∑ n ∈ Finset.range (i + 1), Cth n)
          * (∑ q ∈ Finset.range (i + 1), Kg q)) * W := by
        have h1 : (0 : ℝ) ≤ ∑ n ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
              (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 :=
          Finset.sum_nonneg fun n _ => sq_nonneg _
        have h2 : (0 : ℝ) ≤ ∑ n ∈ Finset.range (i + 1), Cth n :=
          Finset.sum_nonneg fun n _ => hCth_nn n
        have h3 : (0 : ℝ) ≤ ∑ q ∈ Finset.range (i + 1), Kg q :=
          Finset.sum_nonneg fun q _ => hKg_nn q
        have e1 : (∑ n ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
              (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2) ≤
            (∑ n ∈ Finset.range (i + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
                (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2) * W :=
          le_mul_of_one_le_right h1 hW1
        nlinarith [e1]

theorem connectionDifferenceSection_jetL2_le_of_uniform_jet_bound (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ F : ℕ → ℝ, (∀ l, 0 ≤ F l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ l : ℕ,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 ≤
            F l * (1 + ∑ q ∈ Finset.range (l + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kt, hKt_nn, hKt⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun l => CA l * ∑ k ∈ Finset.range (l + 2), Kt k,
    fun l => mul_nonneg (hCA_nn l)
      (Finset.sum_nonneg fun k _ => hKt_nn k), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδP hPball l
  set W : ℝ := 1 + ∑ q ∈ Finset.range (l + 2),
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 with hW_def
  have hW1 : (1 : ℝ) ≤ W := by
    rw [hW_def]
    have : (0 : ℝ) ≤ ∑ q ∈ Finset.range (l + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hint_all : ∀ k ∈ Finset.range (l + 2), MeasureTheory.Integrable
      (fun x => ∑ n ∈ Finset.range (k + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
          ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    fun k _ => (hKt P hPball k).1
  have hptw : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      CA l * ∑ k ∈ Finset.range (l + 2),
        Combinatorics.compositionGrid
          (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k :=
    fun x => hCA g₁ P htie hδ_le hδ0 hδP l x
  have hgrid_eq : ∀ (x : M) (k : ℕ),
      Combinatorics.compositionGrid
        (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k =
      ∑ n ∈ Finset.range (k + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
          ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) :=
    fun x k => rfl
  have hint : MeasureTheory.Integrable
      (fun x => CA l * ∑ k ∈ Finset.range (l + 2),
        Combinatorics.compositionGrid
          (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k)
      (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    refine MeasureTheory.Integrable.const_mul ?_ (CA l)
    have : (fun x => ∑ k ∈ Finset.range (l + 2),
        Combinatorics.compositionGrid
          (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k) =
        (fun x => ∑ k ∈ Finset.range (l + 2),
          ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
      funext x
      exact Finset.sum_congr rfl (fun k _ => hgrid_eq x k)
    rw [this]
    exact MeasureTheory.integrable_finsetSum (Finset.range (l + 2)) hint_all
  have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 1 (2 + l)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))
    (fun x => CA l * ∑ k ∈ Finset.range (l + 2),
      Combinatorics.compositionGrid
        (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k)
    hint hptw
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul]
  have hsum_int_eq : (∫ x, ∑ k ∈ Finset.range (l + 2),
      Combinatorics.compositionGrid
        (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k
      ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) =
      ∑ k ∈ Finset.range (l + 2), ∫ x,
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    rw [show (fun x => ∑ k ∈ Finset.range (l + 2),
        Combinatorics.compositionGrid
          (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k) =
        (fun x => ∑ k ∈ Finset.range (l + 2),
          ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) from by
      funext x
      exact Finset.sum_congr rfl (fun k _ => hgrid_eq x k)]
    exact MeasureTheory.integral_finsetSum (Finset.range (l + 2)) hint_all
  rw [hsum_int_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hCA_nn l)
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum (fun k hk => (hKt P hPball k).2)) ?_
  refine Finset.sum_le_sum (fun k hk => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (hKt_nn k)
  have hk2 : k + 1 ≤ l + 2 := by
    have := Finset.mem_range.mp hk; omega
  rw [hW_def]
  have hmono : ∑ q ∈ Finset.range (k + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 ≤
      ∑ q ∈ Finset.range (l + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (finset_range_subset_range_of_le hk2) (fun _ _ _ => sq_nonneg _)
  linarith

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma pAO_lieFirstOrderKappa_eq_neg_lieCorrectionZeroKappa (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg =
      -(TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg) := by
  rw [show -(TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg) =
      TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg -
        (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg + TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg)
      from by abel]
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_sub (I := I) (M := M) g₀ 3 (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg)
      (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg + TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg) x,
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add (I := I) (M := M) g₀ 3 (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg)
      (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg) x]
  rw [sub_apply, add_apply]
  rw [lieFirstOrder_kappa_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x m,
    TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x m]
  rw [lieFirstOrder_connectionDifference_antisymm (I := I) (M := M) g_bg g₁ x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))]
  rw [map_neg (g₁.inner x), neg_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pAO_normSq_iteratedCovGrad_lieFirstOrderKappa_eq (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (q : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 := by
  rw [pAO_lieFirstOrderKappa_eq_neg_lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg,
    iteratedCovGrad_neg, norm_neg]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma pAO_riemannianFiberNormSq_lieFirstOrderKappa_eq (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
        ((deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
        ((TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg).toSection x) := by
  have hsec : (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x =
      -((TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg).toSection x) := by
    rw [pAO_lieFirstOrderKappa_eq_neg_lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg,
      SmoothCcTensor.toSection_neg]
    rfl
  rw [hsec]
  exact riemannianFiberNormSq_neg_fib (I := I) (M := M) g₀ 0 3 x _

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference (sharpFlatEndoCc) in
theorem sharpFlatEndoCc_jetL2_sum_le_of_uniform_jet_bound (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ F : ℕ → ℝ, (∀ l, 0 ≤ F l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ l : ℕ,
          ∑ q ∈ Finset.range (l + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 ≤
            F l * (1 + ∑ q ∈ Finset.range (l + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2) := by
  classical
  obtain ⟨Cb, hCb_nn, hCb⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kt, hKt_nn, hKt⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  set IdIns : SmoothCcTensor g₀ 1 1 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) with hIdIns_def
  refine ⟨fun l => ∑ q ∈ Finset.range (l + 1),
      (2 * (Cb q * Kt q) + 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2),
    fun l => Finset.sum_nonneg fun q _ => add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (hCb_nn q) (hKt_nn q)))
      (mul_nonneg (by norm_num) (sq_nonneg _)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδP hPball l
  set W : ℝ := 1 + ∑ q ∈ Finset.range (l + 2),
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 with hW_def
  have hW1 : (1 : ℝ) ≤ W := by
    rw [hW_def]
    have : (0 : ℝ) ≤ ∑ q ∈ Finset.range (l + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  set DiffIns : SmoothCcTensor g₀ 1 1 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
    with hDiffIns_def
  have hdecomp : sharpFlatEndoCc (I := I) g₀ g₁ = DiffIns + IdIns := by
    rw [DifferentialGeometry.Analysis.Spectral.sharpFlatEndoCc_eq_endoSlotZeroCcTensor (I := I) (M := M) g₀ g₁,
      Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.metricComparisonEndomorphismField_diff_split (I := I) (M := M) g₀ g₁,
      slotInsertEndoCc_add_local (I := I) (M := M) g₀ 0]
  have hterm : ∀ q ∈ Finset.range (l + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 ≤
        (2 * (Cb q * Kt q) + 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2) * W := by
    intro q hq
    have hq_le : q + 1 ≤ l + 2 := by have := Finset.mem_range.mp hq; omega
    obtain ⟨hgi, hgb⟩ := hKt P hPball q
    have hDq : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ ^ 2 ≤ Cb q * Kt q * W := by
      have hint : MeasureTheory.Integrable
          (fun x => Cb q *
            (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := hgi.const_mul _
      have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
        1 (1 + q) (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns) _ hint
        (fun x => hCb g₁ P htie hδ_le hδ0 hδP q x)
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul]
      have hwin : Kt q * (1 + ∑ j ∈ Finset.range (q + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ Kt q * W := by
        refine mul_le_mul_of_nonneg_left ?_ (hKt_nn q)
        rw [hW_def]
        have hmono : ∑ j ∈ Finset.range (q + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
            ∑ j ∈ Finset.range (l + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (finset_range_subset_range_of_le hq_le)
            (fun _ _ _ => sq_nonneg _)
        linarith
      refine le_trans (mul_le_mul_of_nonneg_left hgb (hCb_nn q)) ?_
      refine le_trans (mul_le_mul_of_nonneg_left hwin (hCb_nn q)) (le_of_eq (by ring))
    have hsplit : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 ≤
        2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ ^ 2 +
          2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2 := by
      rw [hdecomp]
      exact lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 1 1 q DiffIns IdIns
    have hexp : (2 * (Cb q * Kt q) + 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2) * W =
        2 * (Cb q * Kt q * W) + 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2 * W := by
      ring
    have hIdW : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2 ≤
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2 * W :=
      le_mul_of_one_le_right (sq_nonneg _) hW1
    linarith [hsplit, hDq, hIdW, hexp]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_mul]

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference (metricLoweredConnectionDifferenceCoefficient) in
open DifferentialGeometry.Geometry.Operator.Tensor (cometricRaiseSlot0Field) in
theorem lieCorrectionZeroKappa_jetL2_sum_le_of_uniform_jet_bound (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ F : ℕ → ℝ, (∀ l, 0 ≤ F l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ l : ℕ,
          ∑ q ∈ Finset.range (l + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
              (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
            F l * (1 + ∑ q ∈ Finset.range (l + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2) := by
  classical
  have weighted_four_term {A B C D AB ABC ABCD : ℝ}
      (h₁ : ABCD ≤ 2 * ABC + 2 * D)
      (h₂ : ABC ≤ 2 * AB + 2 * C)
      (h₃ : AB ≤ 2 * A + 2 * B) :
      ABCD ≤ 8 * A + 8 * B + 4 * C + 2 * D := by
    linarith only [h₁, h₂, h₃]
  obtain ⟨Fcd, hFcd_nn, hFcd⟩ :=
    connectionDifferenceSection_jetL2_le_of_uniform_jet_bound (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Λcd, Fcdtr, hΛcd_nn, hFcdtr_nn, hcd⟩ :=
    lieFirstOrder_connectionDifference_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Λlow, hΛlow_nn, hΛlow⟩ :=
    Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 0 3
      (lieCorrectionZeroLowFix (I := I) (M := M) g₀ g_bg)
  obtain ⟨Λfx, hΛfx_nn, hΛfx⟩ :=
    Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 1 2
      (lieCorrectionZeroFixCd (I := I) (M := M) g₀ g_bg)
  obtain ⟨C2b, hC2b_nn, hC2b⟩ := lieCorrectionZero_twoTerm_fn (I := I) (M := M) g₀ 1 1 2 1
  set nQ : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * max δ₀ 0 ^ 2 with hnQ_def
  have hnQ_nn : 0 ≤ nQ := by
    rw [hnQ_def]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  set FB : ℕ → ℝ := fun l => ∑ q ∈ Finset.range (l + 1),
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (lieCorrectionZeroLowFix (I := I) (M := M) g₀ g_bg)‖ ^ 2
    with hFB_def
  have hFB_nn : ∀ l, 0 ≤ FB l := fun l => Finset.sum_nonneg fun q _ => sq_nonneg _
  set Ffx : ℕ → ℝ := fun q => ∑ j ∈ Finset.range (q + 1),
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (lieCorrectionZeroFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2
    with hFfx_def
  have hFfx_nn : ∀ q, 0 ≤ Ffx q := fun q => Finset.sum_nonneg fun j _ => sq_nonneg _
  set FcdS : ℕ → ℝ := fun q => ∑ n ∈ Finset.range (q + 1), Fcd n with hFcdS_def
  have hFcdS_nn : ∀ q, 0 ≤ FcdS q := fun q => Finset.sum_nonneg fun n _ => hFcd_nn n
  set FC : ℕ → ℝ := fun l => ∑ q ∈ Finset.range (l + 1),
    diagonalGridGrowthFactor (E := E) q * (C2b q * (nQ * FcdS q + Λcd)) with hFC_def
  have hFC_nn : ∀ l, 0 ≤ FC l := fun l =>
    Finset.sum_nonneg fun q _ => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) q)
      (mul_nonneg (hC2b_nn q) (add_nonneg (mul_nonneg hnQ_nn (hFcdS_nn q)) hΛcd_nn))
  set FD : ℕ → ℝ := fun l => ∑ q ∈ Finset.range (l + 1),
    diagonalGridGrowthFactor (E := E) q * (C2b q * (nQ * Ffx q + Λfx)) with hFD_def
  have hFD_nn : ∀ l, 0 ≤ FD l := fun l =>
    Finset.sum_nonneg fun q _ => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) q)
      (mul_nonneg (hC2b_nn q) (add_nonneg (mul_nonneg hnQ_nn (hFfx_nn q)) hΛfx_nn))
  refine ⟨fun l => 8 * FcdS l + 8 * FB l + 4 * FC l + 2 * FD l,
    fun l => by
      have := hFcdS_nn l
      have := hFB_nn l
      have := hFC_nn l
      have := hFD_nn l
      exact add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg (by norm_num) (hFcdS_nn l))
            (mul_nonneg (by norm_num) (hFB_nn l)))
          (mul_nonneg (by norm_num) (hFC_nn l)))
        (mul_nonneg (by norm_num) (hFD_nn l)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδP hPball l
  set W : ℝ := 1 + ∑ q ∈ Finset.range (l + 2),
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 with hW_def
  have hW1 : (1 : ℝ) ≤ W := by
    rw [hW_def]
    have : (0 : ℝ) ≤ ∑ q ∈ Finset.range (l + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact le_add_of_nonneg_right this
  have hW_nn : (0 : ℝ) ≤ W := le_trans zero_le_one hW1
  obtain ⟨hWB0, _⟩ := lieFirstOrder_cometricRaiseSlot0Field_bounds (I := I) (M := M) g₀ a P hδ_le hδ0 hδP hPball
  obtain ⟨hcd0, _⟩ := hcd g₁ P htie hδ_le hδ0 hδP hPball
  have hκeq := lieCorrectionZero_kappa_decomp (I := I) (M := M) g₀ g₁ g_bg P htie
  have hΨcC : ∀ x : M, (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x =
      ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x := fun x => rfl
  have hΨcD : ∀ x : M, (lieCorrectionZeroFixCd (I := I) (M := M) g₀ g_bg).toSection x =
      ConnectionDifference.connectionDifferenceFib (I := I) g₀ g_bg x := fun x => rfl
  have hWBsum : ∀ q : ℕ, q ≤ l →
      ∑ j ∈ Finset.range (q + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ P))‖ ^ 2 ≤ W := by
    intro q hq
    have hstep : ∀ j ∈ Finset.range (q + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ P))‖ ^ 2 ≤
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      intro j _
      rw [lieFirstOrder_normSq_iteratedCovGrad_raise_eq (I := I) (M := M) g₀ 0 (ccTensor02Symm (I := I) (M := M) g₀ P) j]
      exact lieFirstOrder_normSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ P j
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [hW_def]
    have hmono : ∑ j ∈ Finset.range (q + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
        ∑ j ∈ Finset.range (l + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (finset_range_subset_range_of_le (by omega : q + 1 ≤ l + 2))
        (fun _ _ _ => sq_nonneg _)
    exact le_trans hmono (le_add_of_nonneg_left zero_le_one)
  have hcdsum : ∀ q : ℕ, q ≤ l →
      ∑ n ∈ Finset.range (q + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 ≤
        FcdS q * W := by
    intro q hq
    have hstep : ∀ n ∈ Finset.range (q + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 ≤
          Fcd n * W := by
      intro n hn
      refine le_trans (hFcd g₁ P htie hδ_le hδ0 hδP hPball n) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hFcd_nn n)
      rw [hW_def]
      have hnle : n + 2 ≤ l + 2 := by
        have h1 := Finset.mem_range.mp hn
        omega
      have hmono : ∑ q' ∈ Finset.range (n + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q' P‖ ^ 2 ≤
          ∑ q' ∈ Finset.range (l + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q' P‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (finset_range_subset_range_of_le hnle)
          (fun _ _ _ => sq_nonneg _)
      exact add_le_add le_rfl hmono
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [hFcdS_def, Finset.sum_mul]
  have hstep : ∀ q ∈ Finset.range (l + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
      8 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 +
        8 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (lieCorrectionZeroLowFix (I := I) (M := M) g₀ g_bg)‖ ^ 2 +
        4 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
          (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₁ g₀)‖ ^ 2 +
        2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
          (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ g_bg)‖ ^ 2 := by
    intro q _
    have hnorm : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
        (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 =
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ + lieCorrectionZeroLowFix (I := I) (M := M) g₀ g_bg
            + lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₁ g₀
            + lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ g_bg)‖ ^ 2 := by
      rw [hκeq]
    rw [hnorm]
    have k1 := lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 3 q
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ + lieCorrectionZeroLowFix (I := I) (M := M) g₀ g_bg
        + lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₁ g₀)
      (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ g_bg)
    have k2 := lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 3 q
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ + lieCorrectionZeroLowFix (I := I) (M := M) g₀ g_bg)
      (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₁ g₀)
    have k3 := lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 3 q
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) (lieCorrectionZeroLowFix (I := I) (M := M) g₀ g_bg)
    exact weighted_four_term k1 k2 k3
  refine le_trans (Finset.sum_le_sum hstep) ?_
  have hsplit : ∑ q ∈ Finset.range (l + 1),
      (8 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 +
        8 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (lieCorrectionZeroLowFix (I := I) (M := M) g₀ g_bg)‖ ^ 2 +
        4 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
          (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₁ g₀)‖ ^ 2 +
        2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
          (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ g_bg)‖ ^ 2) =
      8 * ∑ q ∈ Finset.range (l + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 +
        8 * ∑ q ∈ Finset.range (l + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (lieCorrectionZeroLowFix (I := I) (M := M) g₀ g_bg)‖ ^ 2 +
        4 * ∑ q ∈ Finset.range (l + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₁ g₀)‖ ^ 2 +
        2 * ∑ q ∈ Finset.range (l + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ g_bg)‖ ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have hAsum : ∑ q ∈ Finset.range (l + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤
      FcdS l * W := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ =>
      lieFirstOrder_normSq_iteratedCovGrad_lowered_eq (I := I) (M := M) g₀ g₁ q)) ?_
    exact hcdsum l le_rfl
  have hBsum : ∑ q ∈ Finset.range (l + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (lieCorrectionZeroLowFix (I := I) (M := M) g₀ g_bg)‖ ^ 2 ≤
      FB l * W := by
    have : FB l ≤ FB l * W := le_mul_of_one_le_right (hFB_nn l) hW1
    rw [hFB_def] at this ⊢
    exact this
  have hCsum : ∑ q ∈ Finset.range (l + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₁ g₀)‖ ^ 2 ≤
      FC l * W := by
    rw [hFC_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_le : q ≤ l := by have := Finset.mem_range.mp hq; omega
    rw [lieCorrectionZero_normSq_iteratedCovGrad_pbLow_eq (I := I) (M := M) g₀ P g₁ g₀
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) hΨcC q]
    refine le_trans (lieCorrectionZero_operatorFieldComposition_normSq_le (I := I) (M := M) g₀ 1 1 2
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
      (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (ccTensor02Symm (I := I) (M := M) g₀ P)) q
      (C2b q) Λcd nQ (FcdS q * W) W
      (hC2b_nn q) hΛcd_nn hnQ_nn hcd0 hWB0 (hcdsum q hq_le) (hWBsum q hq_le)
      (hC2b q)) ?_
    exact le_of_eq (by simp only [add_mul, mul_assoc])
  have hDsum : ∑ q ∈ Finset.range (l + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ g_bg)‖ ^ 2 ≤
      FD l * W := by
    rw [hFD_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_le : q ≤ l := by have := Finset.mem_range.mp hq; omega
    rw [lieCorrectionZero_normSq_iteratedCovGrad_pbLow_eq (I := I) (M := M) g₀ P g₀ g_bg
      (lieCorrectionZeroFixCd (I := I) (M := M) g₀ g_bg) hΨcD q]
    refine le_trans (lieCorrectionZero_operatorFieldComposition_normSq_le (I := I) (M := M) g₀ 1 1 2
      (lieCorrectionZeroFixCd (I := I) (M := M) g₀ g_bg)
      (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (ccTensor02Symm (I := I) (M := M) g₀ P)) q
      (C2b q) Λfx nQ (Ffx q) W
      (hC2b_nn q) hΛfx_nn hnQ_nn hΛfx hWB0 le_rfl (hWBsum q hq_le)
      (hC2b q)) ?_
    have hgd := operatorFieldApplicationGdiag_nonneg (E := E) q
    have hbase : nQ * Ffx q ≤ nQ * Ffx q * W :=
      le_mul_of_one_le_right (mul_nonneg hnQ_nn (hFfx_nn q)) hW1
    have hfac : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) q * C2b q :=
      mul_nonneg hgd (hC2b_nn q)
    have hin : nQ * Ffx q + Λfx * W ≤ (nQ * Ffx q + Λfx) * W := by
      have : (nQ * Ffx q + Λfx) * W = nQ * Ffx q * W + Λfx * W := by
        rw [add_mul]
      rw [this]
      exact add_le_add hbase le_rfl
    calc diagonalGridGrowthFactor (E := E) q * (C2b q * (nQ * Ffx q + Λfx * W))
        = diagonalGridGrowthFactor (E := E) q * C2b q * (nQ * Ffx q + Λfx * W) := by
          simp only [mul_assoc]
      _ ≤ diagonalGridGrowthFactor (E := E) q * C2b q * ((nQ * Ffx q + Λfx) * W) :=
          mul_le_mul_of_nonneg_left hin hfac
      _ = diagonalGridGrowthFactor (E := E) q * (C2b q * (nQ * Ffx q + Λfx)) * W := by
          simp only [mul_assoc]
  have hexp : (8 * FcdS l + 8 * FB l + 4 * FC l + 2 * FD l) * W =
      8 * (FcdS l * W) + 8 * (FB l * W) + 4 * (FC l * W) + 2 * (FD l * W) := by
    simp only [add_mul, mul_assoc]
  rw [hexp]
  exact add_le_add
    (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hAsum (by norm_num))
        (mul_le_mul_of_nonneg_left hBsum (by norm_num)))
      (mul_le_mul_of_nonneg_left hCsum (by norm_num)))
    (mul_le_mul_of_nonneg_left hDsum (by norm_num))

theorem deTurckLieFirstOrderBackgroundCoefficient_jetL2_le_of_uniform_jet_bound (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ F : ℕ → ℝ, (∀ l, 0 ≤ F l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ l : ℕ,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
              (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
            F l * (1 + ∑ q ∈ Finset.range (l + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2) := by
  classical
  obtain ⟨Λκ, Fκtr, hΛκ_nn, hFκtr_nn, hκ⟩ :=
    lieCorrectionZero_kappa_bounds (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  obtain ⟨Λsf, Fsftr, hΛsf_nn, hFsftr_nn, hsf⟩ :=
    lieFirstOrder_sharpFlat_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Fκt, hFκt_nn, hκt⟩ :=
    lieCorrectionZeroKappa_jetL2_sum_le_of_uniform_jet_bound (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  obtain ⟨Fsft, hFsft_nn, hsft⟩ :=
    sharpFlatEndoCc_jetL2_sum_le_of_uniform_jet_bound (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨C2b, hC2b_nn, hC2b⟩ := lieCorrectionZero_twoTerm_fn (I := I) (M := M) g₀ 1 1 2 1
  refine ⟨fun l => diagonalGridGrowthFactor (E := E) l * (C2b l * (Λsf * Fκt l + Λκ * Fsft l)),
    fun l => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l)
      (mul_nonneg (hC2b_nn l) (add_nonneg (mul_nonneg hΛsf_nn (hFκt_nn l))
        (mul_nonneg hΛκ_nn (hFsft_nn l)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδP hPball l
  obtain ⟨hκ0, _⟩ := hκ g₁ P htie hδ_le hδ0 hδP hPball
  obtain ⟨hsf0, _⟩ := hsf g₁ P htie hδ_le hδ0 hδP hPball
  have hκtW := hκt g₁ P htie hδ_le hδ0 hδP hPball l
  have hsftW := hsft g₁ P htie hδ_le hδ0 hδP hPball l
  have hdef : deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I)
          (M := M) g₀ 1
          (domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))
        (DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁) :=
          rfl
  have hA0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
      ((DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I)
        (M := M) g₀ 1
        (domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
          (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg))).toSection x) ≤ Λκ := by
    intro x
    have h := lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_raiseDomDom_eq (I := I) (M := M) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
      (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) 0 x
    simp only [CovariantGradient.iteratedCovGrad_zero] at h
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I)
            (M := M) g₀ 1
            (domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
              (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg))).toSection x)
        = riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x) := h
      _ = riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g_bg).toSection x) :=
          pAO_riemannianFiberNormSq_lieFirstOrderKappa_eq (I := I) (M := M) g₀ g₁ g_bg x
      _ ≤ Λκ := hκ0 x
  have hAL2 : ∑ n ∈ Finset.range (l + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I)
          (M := M) g₀ 1
          (domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))‖ ^ 2 ≤
      Fκt l * (1 + ∑ q ∈ Finset.range (l + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) hκtW
    rw [lieFirstOrder_normSq_iteratedCovGrad_raiseDomDom_eq (I := I) (M := M) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) n,
      pAO_normSq_iteratedCovGrad_lieFirstOrderKappa_eq (I := I) (M := M) g₀ g₁ g_bg n]
  rw [hdef]
  refine le_trans (lieCorrectionZero_operatorFieldComposition_normSq_le (I := I) (M := M) g₀ 1 1 2
    (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I)
      (M := M) g₀ 1
      (domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))
    (DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁) l
    (C2b l) Λκ Λsf
    (Fκt l * (1 + ∑ q ∈ Finset.range (l + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2))
    (Fsft l * (1 + ∑ q ∈ Finset.range (l + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2))
    (hC2b_nn l) hΛκ_nn hΛsf_nn hA0 hsf0 hAL2 hsftW
    (hC2b l)) (le_of_eq (by ring))

end DifferentialGeometry.Analysis.Spectral

end
