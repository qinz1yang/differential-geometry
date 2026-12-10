module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.KoszulTopOrder
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Residual.Base
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Residual.AllOrders
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.CovariantOrderTerms.OrderOneKoszulTameEnvelope
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct

@[expose] public section

noncomputable section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Analysis.Spectral

open MeasureTheory Set Filter Topology Bundle Manifold
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
  (ricciOrderZeroRiemannCoeff ricciOrderZeroCurvCoeff)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private theorem ricciOrderZeroRiemannCoeff_backgroundDifference_perOrder_l2_ballUniform_g1
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
              - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤ K i :=
  ricciOrderZeroRiemannCoeff_backgroundDifference_perOrder_l2_ballUniform
    (I := I) (M := M) g₀ a ha_super hR hδ₀

private theorem ricciOrderZeroCurvCoeff_backgroundDifference_perOrder_l2_ballUniform_g1
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁
              - ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤ K i :=
  ricciOrderZeroCurvCoeff_backgroundDifference_perOrder_l2_ballUniform
    (I := I) (M := M) g₀ a ha_super hR hδ₀

private theorem ricciOrderZeroRiemannCoeff_perOrder_l2_ballUniform_g1
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤ K i := by
  obtain ⟨KD, hKD_nn, hKD⟩ :=
    ricciOrderZeroRiemannCoeff_backgroundDifference_perOrder_l2_ballUniform_g1
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => 2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 + KD i),
    fun i => by
      linarith [hKD_nn i, sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)‖], ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hi
  have hD := hKD g₁ P hδ_le hδ htie hPball i hi
  have hsplit : ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ =
      ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ +
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
          - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀) := by
    abel
  rw [hsplit, iteratedCovGrad_add (I := I) g₀ 2 2 i
    (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)
    (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
      - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)]
  exact Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tame_sq_le_two_add
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)
      + DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
          - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)‖
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)‖
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
          - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)‖
    (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2)
    (KD i)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_add_le _ _) le_rfl hD

private theorem ricciOrderZeroCurvCoeff_perOrder_l2_ballUniform_g1
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤ K i := by
  obtain ⟨KD, hKD_nn, hKD⟩ :=
    ricciOrderZeroCurvCoeff_backgroundDifference_perOrder_l2_ballUniform_g1
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => 2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 + KD i),
    fun i => by
      linarith [hKD_nn i, sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖], ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hi
  have hD := hKD g₁ P hδ_le hδ htie hPball i hi
  have hsplit : ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ =
      ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀ +
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁
          - ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀) := by
    abel
  rw [hsplit, iteratedCovGrad_add (I := I) g₀ 2 2 i
    (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)
    (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁
      - ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)]
  exact Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tame_sq_le_two_add
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)
      + DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁
          - ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁
          - ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖
    (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2)
    (KD i)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_add_le _ _) le_rfl hD

theorem ricciOrderZeroBaseCoeff_perOrder_l2_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
              - ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤ K i := by
  obtain ⟨KR, hKR_nn, hKR⟩ :=
    ricciOrderZeroRiemannCoeff_perOrder_l2_ballUniform_g1
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨KC, hKC_nn, hKC⟩ :=
    ricciOrderZeroCurvCoeff_perOrder_l2_ballUniform_g1
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => 2 * (KR i + KC i), fun i => by linarith [hKR_nn i, hKC_nn i], ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hi
  have hR2 := hKR g₁ P hδ_le hδ htie hPball i hi
  have hC2 := hKC g₁ P hδ_le hδ htie hPball i hi
  rw [iteratedCovGrad_sub (I := I) g₀ 2 2 i
    (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
    (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁)]
  exact Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tame_sq_le_two_add
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
      - DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁)‖
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)‖
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁)‖
    (KR i) (KC i)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_sub_le _ _) hR2 hC2

end DifferentialGeometry.Analysis.Sobolev

end


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg riemannianFiberNormSq_sum_le_card_mul riemannianFiberNormSq_zero)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition (linearizedRicciOrderZeroBaseCoeff linearizedRicciFirstOrderBaseCoeff traceHessianCoeff traceHessianCoeff_toSection traceHessianFib traceHessianSlotPerm domDomCongrFib domDomCongrFib_apply ricciFirstOrderKoszulCoeff)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (ricciDeTurckPrincipalCoefficient ricciOrderZeroRiemannCoeff ricciOrderZeroCurvCoeff)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric (deTurckPrincipalCometricCoeff deTurckPrincipalCometricCoeff_eq_cometricDoubleTrace_sub exists_deTurckPrincipalCometricCoeff_pointwise_jet_bound)
open DifferentialGeometry.Geometry.Operator.Tensor (reindexCoefficientInputSlots reindexCoefficientInputSlots_toSection reindexCoefficientInputSlotsFiber_apply)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference (raisedKoszul)

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath (metricPerturbationPath)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem
    Icc_subset_metricPerturbationPathDomain) in
theorem linearizedRicciOrderZeroBaseCoeff_metricPerturbationPath_jetL2_perOrder_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤ P i := by
  obtain ⟨K, hK_nn, hK⟩ := ricciOrderZeroBaseCoeff_perOrder_l2_ballUniform
    (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨K, hK_nn, ?_⟩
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
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    have heq : DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul, iteratedCovGrad_smul]
    rw [heq]
    calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := by ring
  exact hK (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (convexPerturbation (I := I) g₀ T T' s)
    hδP_le hδP htie hPball i hi

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem
    Icc_subset_metricPerturbationPathDomain) in
theorem linearizedRicciFirstOrderBaseCoeff_metricPerturbationPath_jetL2_perOrder_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
              (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤ P i := by
  obtain ⟨K, hK_nn, hK⟩ := ricciFirstOrderKoszulCoeff_perOrder_l2_ballUniform
    (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨K, hK_nn, ?_⟩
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
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    have heq : DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul, iteratedCovGrad_smul]
    rw [heq]
    calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := by ring
  exact hK (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (convexPerturbation (I := I) g₀ T T' s)
    hδP_le hδP htie hPball i hi

omit [I.Boundaryless] in
theorem ricciDeTurckPrincipalCoefficient_sub_jet_l2_sq_le
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
              - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤
          C i * ∑ j ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 := by
  obtain ⟨C, hC_nn, hP⟩ :=
    DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.exists_ricciDeTurckPrincipalCoefficient_sub_pointwise_jet_bound
      (I := I) (M := M) g₀
  refine ⟨C, hC_nn, ?_⟩
  intro g₁ i
  have hF_int : MeasureTheory.Integrable
      (fun x => C i * ∑ j ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (MeasureTheory.integrable_finsetSum (Finset.range (i + 1))
      (fun j _ => Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 2 (2 + j)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)))).const_mul (C i)
  have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 4 (2 + i)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
      (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
        - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀))
    (fun x => C i * ∑ j ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x))
    hF_int (fun x => hP g₁ i x)
  refine le_trans key (le_of_eq ?_)
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_finsetSum (Finset.range (i + 1))
    (fun j _ => Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 2 (2 + j)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [SmoothCcTensor.norm_def (I := I) (M := M)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁))]
  exact (Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 2 (2 + j)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁))).symm

theorem ricciDeTurckPrincipalCoefficient_metricPerturbationPath_sub_background_jetL2_perOrder_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ D : ℕ → ℝ, (∀ i, 0 ≤ D i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
              (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
                - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤ D i := by
  obtain ⟨K, hK_nn, hK⟩ :=
    inverseMetricDifferenceSlotCoefficient_metricPerturbationPath_perOrder_l2_ballUniform (I := I) g₀ a ha_super hR hδ₀
  obtain ⟨C, hC_nn, hC⟩ :=
    ricciDeTurckPrincipalCoefficient_sub_jet_l2_sq_le (I := I) (M := M) g₀
  refine ⟨fun i => C i * ∑ j ∈ Finset.range (i + 1), K j,
    fun i => mul_nonneg (hC_nn i) (Finset.sum_nonneg fun j _ => hK_nn j), ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  calc ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)‖ ^ 2
      ≤ C i * ∑ j ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 :=
        hC (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) i
    _ ≤ C i * ∑ j ∈ Finset.range (i + 1), K j := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (hC_nn i)
        intro j hj
        exact hK T T' hδ_le hδ hδ'_le hδ' hTball hT'ball j
          (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hi) s hs

theorem ricciDeTurckPrincipalCoefficient_metricPerturbationPath_jetL2_perOrder_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
              (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 ≤ P i := by
  obtain ⟨D, hD_nn, hD⟩ :=
    ricciDeTurckPrincipalCoefficient_metricPerturbationPath_sub_background_jetL2_perOrder_ballUniform
      (I := I) g₀ a ha_super hR hδ₀
  refine ⟨fun i => 2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)‖ ^ 2 + 2 * D i,
    fun i => add_nonneg (by positivity) (by linarith [hD_nn i]), ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  have hq2 := hD T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hi s hs
  set A := ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) with hA
  set B := ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀ with hB
  have hgrad : DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i A
      = DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i B + DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (A - B) := by
    have h := iteratedCovGrad_add (I := I) g₀ 4 2 i B (A - B)
    have hBA : B + (A - B) = A := by abel
    rw [hBA] at h
    exact h
  have htri : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i A‖ ≤
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i B‖ + ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (A - B)‖ := by
    rw [hgrad]
    exact norm_add_le _ _
  have hp_nn : 0 ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i B‖ := norm_nonneg _
  have hq_nn : 0 ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (A - B)‖ := norm_nonneg _
  have hA_nn : 0 ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i A‖ := norm_nonneg _
  nlinarith only [htri, hq2, hp_nn, hq_nn, hA_nn,
    sq_nonneg (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i B‖
      - ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (A - B)‖),
    mul_le_mul htri htri hA_nn (add_nonneg hp_nn hq_nn)]

omit [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem traceHessianCoeff_sub_eq_reindex_deTurckPrincipalCometricCoeff
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    traceHessianCoeff (I := I) (M := M) g₀ g₁ - traceHessianCoeff (I := I) (M := M) g₀ g₀ =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
        (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁) traceHessianSlotPerm := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    traceHessianCoeff_toSection, traceHessianCoeff_toSection, reindexCoefficientInputSlots_toSection]
  apply ContinuousLinearMap.ext
  intro D
  rw [sub_apply, reindexCoefficientInputSlotsFiber_apply,
    Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff_eq_cometricDoubleTrace_sub, sub_apply,
    traceHessianFib, traceHessianFib, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, domDomCongrFib_apply]

omit [I.Boundaryless] in
theorem traceHessianCoeff_sub_jet_norm_sq_le
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
              (traceHessianCoeff (I := I) (M := M) g₀ g₁
                - traceHessianCoeff (I := I) (M := M) g₀ g₀)).toSection x) ≤
          C i * ∑ j ∈ Finset.range (i + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection
                x) := by
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_deTurckPrincipalCometricCoeff_pointwise_jet_bound (I := I) (M := M) g₀
  refine ⟨C, hC_nn, ?_⟩
  intro g₁ i x
  rw [traceHessianCoeff_sub_eq_reindex_deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁,
    riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 2
      (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁) traceHessianSlotPerm i x]
  exact hC g₁ i x

omit [I.Boundaryless] in
theorem traceHessianCoeff_sub_background_jetL2_le_inverseMetricDifferenceSlotCoefficient_jetL2
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (traceHessianCoeff (I := I) (M := M) g₀ g₁
              - traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤
          C i * ∑ j ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 := by
  obtain ⟨C, hC_nn, hP⟩ :=
    traceHessianCoeff_sub_jet_norm_sq_le
      (I := I) (M := M) g₀
  refine ⟨C, hC_nn, ?_⟩
  intro g₁ i
  have hF_int : MeasureTheory.Integrable
      (fun x => C i * ∑ j ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (MeasureTheory.integrable_finsetSum (Finset.range (i + 1))
      (fun j _ => Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 2 (2 + j)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)))).const_mul (C i)
  have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 4 (2 + i)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
      (traceHessianCoeff (I := I) (M := M) g₀ g₁
        - traceHessianCoeff (I := I) (M := M) g₀ g₀))
    (fun x => C i * ∑ j ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x))
    hF_int (fun x => hP g₁ i x)
  refine le_trans key (le_of_eq ?_)
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_finsetSum (Finset.range (i + 1))
    (fun j _ => Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 2 (2 + j)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [SmoothCcTensor.norm_def (I := I) (M := M)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁))]
  exact (Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 2 (2 + j)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁))).symm

theorem traceHessianCoeff_metricPerturbationPath_sub_background_jetL2_perOrder_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ D : ℕ → ℝ, (∀ i, 0 ≤ D i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
              (traceHessianCoeff (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
                - traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤ D i := by
  obtain ⟨K, hK_nn, hK⟩ :=
    inverseMetricDifferenceSlotCoefficient_metricPerturbationPath_perOrder_l2_ballUniform (I := I) g₀ a ha_super hR hδ₀
  obtain ⟨C, hC_nn, hC⟩ :=
    traceHessianCoeff_sub_background_jetL2_le_inverseMetricDifferenceSlotCoefficient_jetL2 (I := I) (M := M) g₀
  refine ⟨fun i => C i * ∑ j ∈ Finset.range (i + 1), K j,
    fun i => mul_nonneg (hC_nn i) (Finset.sum_nonneg fun j _ => hK_nn j), ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  calc ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (traceHessianCoeff (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            - traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2
      ≤ C i * ∑ j ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 :=
        hC (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) i
    _ ≤ C i * ∑ j ∈ Finset.range (i + 1), K j := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (hC_nn i)
        intro j hj
        exact hK T T' hδ_le hδ hδ'_le hδ' hTball hT'ball j
          (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hi) s hs

theorem traceHessianCoeff_metricPerturbationPath_jetL2_perOrder_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
              (traceHessianCoeff (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 ≤ P i := by
  obtain ⟨D, hD_nn, hD⟩ :=
    traceHessianCoeff_metricPerturbationPath_sub_background_jetL2_perOrder_ballUniform
      (I := I) g₀ a ha_super hR hδ₀
  refine ⟨fun i => 2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 + 2 * D i,
    fun i => add_nonneg (by positivity) (by linarith [hD_nn i]), ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  have hq2 := hD T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hi s hs
  set A := traceHessianCoeff (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) with hA
  set B := traceHessianCoeff (I := I) (M := M) g₀ g₀ with hB
  have hgrad : DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i A
      = DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i B + DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (A - B) := by
    have h := iteratedCovGrad_add (I := I) g₀ 4 2 i B (A - B)
    have hBA : B + (A - B) = A := by abel
    rw [hBA] at h
    exact h
  have htri : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i A‖ ≤
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i B‖ + ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (A - B)‖ := by
    rw [hgrad]
    exact norm_add_le _ _
  have hp_nn : 0 ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i B‖ := norm_nonneg _
  have hq_nn : 0 ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (A - B)‖ := norm_nonneg _
  have hA_nn : 0 ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i A‖ := norm_nonneg _
  nlinarith only [htri, hq2, hp_nn, hq_nn, hA_nn,
    sq_nonneg (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i B‖
      - ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (A - B)‖),
    mul_le_mul htri htri hA_nn (add_nonneg hp_nn hq_nn)]

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem
    Icc_subset_metricPerturbationPathDomain) in
theorem linearizedRicciOrderZeroBaseCoeff_metricPerturbationPath_jetL2_perOrder_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 3),
              (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  obtain ⟨K, hK_nn, hK⟩ := ricciOrderZeroBaseCoeff_perOrder_l2_tameEnvelope
    (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨K, hK_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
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
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    have heq : DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul, iteratedCovGrad_smul]
    rw [heq]
    calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := by ring
  have hwin : ∀ j : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 := by
    intro j
    have heq : DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul, iteratedCovGrad_smul]
    have hy_nn : 0 ≤ (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
        + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ :=
      add_nonneg (mul_nonneg h1ms (norm_nonneg _)) (mul_nonneg hs0 (norm_nonneg _))
    have hnorm_le : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)‖ ≤
        (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
          + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
      rw [heq]
      calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
              + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
          ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
              + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
        _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
              + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg h1ms, abs_of_nonneg hs0]
    nlinarith only [mul_le_mul hnorm_le hnorm_le (norm_nonneg
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s))) hy_nn,
      mul_nonneg (mul_nonneg hs0 h1ms)
        (sq_nonneg (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ -
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖)),
      mul_nonneg h1ms (sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖),
      mul_nonneg hs0 (sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖)]
  have hmain := hK (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i
  calc ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2
      = ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) -
            ricciOrderZeroCurvCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 := rfl
    _ ≤ K i * (1 + ∑ j ∈ Finset.range (i + 3),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) := hmain
    _ ≤ K i * (1 + ∑ j ∈ Finset.range (i + 3),
          (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (hK_nn i)
        have hsum := Finset.sum_le_sum
          (fun j (_ : j ∈ Finset.range (i + 3)) => hwin j)
        linarith

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem
    Icc_subset_metricPerturbationPathDomain) in
theorem linearizedRicciFirstOrderBaseCoeff_metricPerturbationPath_jetL2_perOrder_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
              (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  obtain ⟨K, hK_nn, hK⟩ := ricciFirstOrderKoszulCoeff_perOrder_l2_tameEnvelope
    (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨K, hK_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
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
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    have heq : DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul, iteratedCovGrad_smul]
    rw [heq]
    calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := by ring
  have hwin : ∀ j : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 := by
    intro j
    have heq : DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul, iteratedCovGrad_smul]
    have hy_nn : 0 ≤ (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
        + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ :=
      add_nonneg (mul_nonneg h1ms (norm_nonneg _)) (mul_nonneg hs0 (norm_nonneg _))
    have hnorm_le : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)‖ ≤
        (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
          + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
      rw [heq]
      calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
              + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
          ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
              + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
        _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
              + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg h1ms, abs_of_nonneg hs0]
    nlinarith only [mul_le_mul hnorm_le hnorm_le (norm_nonneg
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s))) hy_nn,
      mul_nonneg (mul_nonneg hs0 h1ms)
        (sq_nonneg (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ -
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖)),
      mul_nonneg h1ms (sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖),
      mul_nonneg hs0 (sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖)]
  have hmain := hK (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i
  calc ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
          (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2
      = ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
          (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 := rfl
    _ ≤ K i * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) := hmain
    _ ≤ K i * (1 + ∑ j ∈ Finset.range (i + 2),
          (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (hK_nn i)
        have hsum := Finset.sum_le_sum
          (fun j (_ : j ∈ Finset.range (i + 2)) => hwin j)
        linarith

section TopOrderSeparatedMetricPerturbationPath

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem
    Icc_subset_metricPerturbationPathDomain)
open DifferentialGeometry.Geometry.Connection.CovariantGradient (covGrad)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem ricciFirstOrderKoszulCoeff_topTerm_pointwise_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (i : ℕ) (ΛB : ℝ)
    (hBsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x
        ((cometricDoubleTraceCast (I := I) g₀ g₁).toSection x) ≤ ΛB ^ 2)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x
        ((DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 (2 + i)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁))
          (cometricDoubleTraceCast (I := I) g₀ g₁)).toSection x) ≤
      10 * ΛB ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x) := by
  rw [DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_toSection (I := I) (M := M) g₀ 3 1 (2 + i)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁))
    (cometricDoubleTraceCast (I := I) g₀ g₁) x]
  refine le_trans (DifferentialGeometry.Geometry.Connection.OperatorField.riemannianFiberNormSq_compRS_le_mul
    (I := I) (M := M) g₀ 3 1 (2 + i) x _ _) ?_
  have h1 :
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
            (raisedKoszul (I := I) g₀ g₁)).toSection x) ≤
        10 * riemannianFiberNormSq (I := I) (M := M) g₀ 0
          (2 + (i + 1)) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x) :=
    Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_pointwise
      (I := I) (M := M) g₀ g₁ P htie i x
  have h2 :
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x
          ((cometricDoubleTraceCast (I := I) g₀ g₁).toSection x) ≤
        ΛB ^ 2 :=
    hBsup x
  calc
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
            (raisedKoszul (I := I) g₀ g₁)).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x
          ((cometricDoubleTraceCast (I := I) g₀ g₁).toSection x)
      ≤ (10 * riemannianFiberNormSq (I := I) (M := M) g₀ 0
          (2 + (i + 1)) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x)) *
          ΛB ^ 2 := by
        refine mul_le_mul h1 h2
          (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 3 1 x _) ?_
        have := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0
          (2 + (i + 1)) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x)
        positivity
    _ = 10 * ΛB ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x) := by
      exact mul_right_comm _ _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem ricciFirstOrderKoszulCoeff_topTerm_normSq_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (i : ℕ) (ΛB : ℝ)
    (hBsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x
        ((cometricDoubleTraceCast (I := I) g₀ g₁).toSection x) ≤ ΛB ^ 2) :
    ‖DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 (2 + i)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁))
        (cometricDoubleTraceCast (I := I) g₀ g₁)‖ ^ 2 ≤
      10 * ΛB ^ 2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P‖ ^ 2 := by
  have hpt := ricciFirstOrderKoszulCoeff_topTerm_pointwise_le
    (I := I) (M := M) g₀ g₁ P htie i ΛB hBsup
  have hF_int : MeasureTheory.Integrable
      (fun x => 10 * ΛB ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g₀ 0 (2 + (i + 1))
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P)).const_mul _
  have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g₀ 3 (2 + i)
    (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 (2 + i)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁))
      (cometricDoubleTraceCast (I := I) g₀ g₁))
    _ hF_int hpt
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul]
  rw [← lieFirstOrder_normSq_eq_integral (I := I) (M := M) g₀ 0 (2 + (i + 1))
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P)]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem ricciFirstOrderKoszulCoeff_lowerTerms_pointwise_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) (hipos : 1 ≤ i)
    (K1 : SmoothCcTensor g₀ 1 2) (W1 : SmoothCcTensor g₀ 3 1)
    (Hd : SmoothCcTensor g₀ 3 (2 + i))
    (hsplit : DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
        (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁) - Hd =
      ∑ k ∈ Finset.range i,
        DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 (1 + (k + 1)) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i (k + 1))
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 (k + 1) W1))
    (ΛA : ℝ)
    (hKsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (K1.toSection x) ≤ ΛA ^ 2)
    (grid : M → ℝ)
    (hgrid_def : grid = fun x =>
      ∑ n ∈ Finset.range ((i - 1) + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + n) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 n
              (covGrad (I := I) (M := M) g₀ 1 2 K1)).toSection x)
          * ∑ l ∈ Finset.range ((i - 1) + 1 - n),
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + l) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l W1).toSection x))
    (hgrid_nn : ∀ x : M, 0 ≤ grid x) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
            (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁) - Hd).toSection x) ≤
        (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
          (ΛA ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
            grid x) := by
  intro x
  rw [hsplit]
  rw [SmoothCcTensor.toSection_sum_apply]
  refine le_trans (riemannianFiberNormSq_sum_le_card_mul
    (I := I) (M := M) g₀ 3 (2 + i) x (Finset.range i) _) ?_
  rw [Finset.card_range]
  have hterm : ∀ k ∈ Finset.range i,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x
        ((DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 (1 + (k + 1)) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i (k + 1))
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 (k + 1) W1)).toSection x) ≤
      diagonalGridGrowthFactor (E := E) i *
        (ΛA ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
          grid x) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_toSection (I := I) (M := M) g₀ 3 (1 + (k + 1)) (2 + i)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i (k + 1))
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 (k + 1) W1) x]
    refine le_trans (DifferentialGeometry.Geometry.Connection.OperatorField.riemannianFiberNormSq_compRS_le_mul
      (I := I) (M := M) g₀ 3 (1 + (k + 1)) (2 + i) x _ _) ?_
    have hPsi :
        riemannianFiberNormSq (I := I) (M := M) g₀
            (1 + (k + 1)) (2 + i) x
            ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i
              (k + 1)).toSection x) ≤
          diagonalGridGrowthFactor (E := E) i *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1
              (2 + (i - (k + 1))) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2
                (i - (k + 1)) K1).toSection x) := by
      exact riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_window_le
        (I := I) (M := M) g₀ 1 2 K1 i (k + 1) 0 (by omega) x
    have hprod :
        riemannianFiberNormSq (I := I) (M := M) g₀ 1
            (2 + (i - (k + 1))) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2
              (i - (k + 1)) K1).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 3
            (1 + (k + 1)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1
              (k + 1) W1).toSection x) ≤
        ΛA ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
          grid x := by
      by_cases hki : k + 1 = i
      · have hzero : i - (k + 1) = 0 := by omega
        rw [hzero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero]
        have hle1 :
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
                (K1.toSection x) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 3
                (1 + (k + 1)) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1
                  (k + 1) W1).toSection x) ≤
            ΛA ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3
              (1 + i) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) := by
          rw [hki]
          refine mul_le_mul_of_nonneg_right (hKsup x) ?_
          exact riemannianFiberNormSq_nonneg
            (I := I) (M := M) g₀ 3 (1 + i) x _
        exact hle1.trans (le_add_of_nonneg_right (hgrid_nn x))
      · have hk2 : k + 2 ≤ i := by omega
        have hcomm :
            riemannianFiberNormSq (I := I) (M := M) g₀ 1
                (2 + (i - (k + 1))) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2
                  (i - (k + 1)) K1).toSection x) =
              riemannianFiberNormSq (I := I) (M := M) g₀ 1
                (3 + (i - (k + 2))) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 (i - (k + 2))
                  (covGrad (I := I) (M := M) g₀ 1 2 K1)).toSection x) := by
          have h := Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db
            (I := I) (M := M) g₀ 1 2 (i - (k + 2)) K1 x
          rw [Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g₀ 1 2
            (show (i - (k + 2)) + 1 = i - (k + 1) from by omega) K1 x] at h
          exact h.symm
        rw [hcomm]
        have hsingle :
            riemannianFiberNormSq (I := I) (M := M) g₀ 1
                (3 + (i - (k + 2))) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 (i - (k + 2))
                  (covGrad (I := I) (M := M) g₀ 1 2 K1)).toSection x) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 3
                (1 + (k + 1)) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1
                  (k + 1) W1).toSection x) ≤
            grid x := by
          rw [hgrid_def]
          have hmem : i - (k + 2) ∈ Finset.range ((i - 1) + 1) :=
            Finset.mem_range.mpr (by omega)
          have hinner :
              riemannianFiberNormSq (I := I) (M := M) g₀ 3
                  (1 + (k + 1)) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1
                    (k + 1) W1).toSection x) ≤
                ∑ l ∈ Finset.range ((i - 1) + 1 - (i - (k + 2))),
                  riemannianFiberNormSq (I := I) (M := M) g₀ 3
                    (1 + l) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l W1).toSection x) :=
            Finset.single_le_sum
              (f := fun l => riemannianFiberNormSq
                (I := I) (M := M) g₀ 3 (1 + l) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l W1).toSection x))
              (fun l _ => riemannianFiberNormSq_nonneg
                (I := I) (M := M) g₀ 3 (1 + l) x _)
              (Finset.mem_range.mpr (by omega))
          refine le_trans (mul_le_mul_of_nonneg_left hinner
            (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1
              (3 + (i - (k + 2))) x _)) ?_
          exact Finset.single_le_sum
            (f := fun n =>
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 n
                    (covGrad (I := I) (M := M) g₀ 1 2 K1)).toSection x)
                * ∑ l ∈ Finset.range ((i - 1) + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 3
                      (1 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l W1).toSection x))
            (fun n _ => mul_nonneg
              (riemannianFiberNormSq_nonneg
                (I := I) (M := M) g₀ 1 (3 + n) x _)
              (Finset.sum_nonneg (fun l _ =>
                riemannianFiberNormSq_nonneg
                  (I := I) (M := M) g₀ 3 (1 + l) x _)))
            hmem
        have hA_nn :
            0 ≤ ΛA ^ 2 * riemannianFiberNormSq
              (I := I) (M := M) g₀ 3 (1 + i) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) :=
          mul_nonneg (sq_nonneg ΛA)
            (riemannianFiberNormSq_nonneg
              (I := I) (M := M) g₀ 3 (1 + i) x _)
        exact hsingle.trans (le_add_of_nonneg_left hA_nn)
    calc
      riemannianFiberNormSq (I := I) (M := M) g₀
            (1 + (k + 1)) (2 + i) x
            ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i
              (k + 1)).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 3
            (1 + (k + 1)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 (k + 1) W1).toSection x)
        ≤ (diagonalGridGrowthFactor (E := E) i *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1
              (2 + (i - (k + 1))) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2
                (i - (k + 1)) K1).toSection x)) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 3
              (1 + (k + 1)) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1
                (k + 1) W1).toSection x) := by
          refine mul_le_mul_of_nonneg_right hPsi ?_
          exact riemannianFiberNormSq_nonneg
            (I := I) (M := M) g₀ 3 (1 + (k + 1)) x _
    _ = diagonalGridGrowthFactor (E := E) i *
          (riemannianFiberNormSq (I := I) (M := M) g₀ 1
              (2 + (i - (k + 1))) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2
                (i - (k + 1)) K1).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 3
              (1 + (k + 1)) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1
                (k + 1) W1).toSection x)) := by
        exact mul_assoc _ _ _
    _ ≤ diagonalGridGrowthFactor (E := E) i *
          (ΛA ^ 2 * riemannianFiberNormSq
              (I := I) (M := M) g₀ 3 (1 + i) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
            grid x) :=
      mul_le_mul_of_nonneg_left hprod (operatorFieldApplicationGdiag_nonneg (E := E) i)
  calc
    ((i : ℕ) : ℝ) * ∑ k ∈ Finset.range i,
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x
          ((DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3
            (1 + (k + 1)) (2 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i (k + 1))
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 (k + 1) W1)).toSection x)
      ≤ ((i : ℕ) : ℝ) * ∑ k ∈ Finset.range i,
          diagonalGridGrowthFactor (E := E) i *
            (ΛA ^ 2 * riemannianFiberNormSq
                (I := I) (M := M) g₀ 3 (1 + i) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
              grid x) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum hterm) (Nat.cast_nonneg i)
    _ = (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
        (ΛA ^ 2 * riemannianFiberNormSq
            (I := I) (M := M) g₀ 3 (1 + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
          grid x) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [pow_two, mul_assoc]

theorem ricciFirstOrderKoszulCoeff_perOrder_l2_topOrderSeparated_up_to_order
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ∃ Hd : SmoothCcTensor g₀ 3 (2 + i),
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x (Hd.toSection x) ≤
                Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x)) ∧
            ‖Hd‖ ^ 2 ≤ Ktop * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P‖ ^ 2 ∧
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
                (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁) - Hd‖ ^ 2 ≤
              Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  obtain ⟨ΛA, FA, hΛA_nn, hFA_nn, hAfeed⟩ :=
    raisedKoszul_order0sup_jetL2_ballUniform (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨ΛB, FB, hΛB_nn, hFB_nn, hBfeed⟩ :=
    cometricDoubleTraceField_order0sup_jetL2_ballUniform
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Cemb, hCemb_nn, hCemb⟩ :=
    DifferentialGeometry.Analysis.Spectral.deTurckSmoothRemainderDiff_supercritical_pointwise_jet_le_fixedWindow
      (I := I) (M := M) g₀ a ha_super
  set ΛS : ℝ := Real.sqrt (10 * (Cemb ^ 2 * ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2)) with hΛS_def
  have hΛS_nn : 0 ≤ ΛS := Real.sqrt_nonneg _
  have hΛS_sq : ΛS ^ 2 = 10 * (Cemb ^ 2 * ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2) := by
    rw [hΛS_def]
    exact Real.sq_sqrt (by positivity)
  set Cta : ℕ → ℝ := fun i =>
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 1 3 3 1 (i - 1)).choose with hCta_def
  have hCta_nn : ∀ i, 0 ≤ Cta i := fun i =>
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 1 3 3 1 (i - 1)).choose_spec.1
  have hKc_nn : ∀ i : ℕ, 0 ≤ (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
      (ΛA ^ 2 * FB i + Cta i * (ΛB ^ 2 * FA i + ΛS ^ 2 * FB i)) := fun i =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (operatorFieldApplicationGdiag_nonneg (E := E) i))
      (add_nonneg (mul_nonneg (sq_nonneg ΛA) (hFB_nn i))
        (mul_nonneg (hCta_nn i)
          (add_nonneg (mul_nonneg (sq_nonneg ΛB) (hFA_nn i))
            (mul_nonneg (sq_nonneg ΛS) (hFB_nn i)))))
  refine ⟨10 * ΛB ^ 2, by positivity, ?_⟩
  refine ⟨fun i => (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
      (ΛA ^ 2 * FB i + Cta i * (ΛB ^ 2 * FA i + ΛS ^ 2 * FB i)),
    hKc_nn, ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hia
  obtain ⟨hAsup, hAsum⟩ := hAfeed g₁ P hδ_le hδ htie hPball
  obtain ⟨hBsup, hBsum⟩ := hBfeed g₁ P hδ_le hδ htie hPball
  set K1 : SmoothCcTensor g₀ 1 2 := raisedKoszul (I := I) g₀ g₁ with hK1_def
  set W1 : SmoothCcTensor g₀ 3 1 := cometricDoubleTraceCast (I := I) g₀ g₁ with hW1_def
  have hP2sup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 2) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P).toSection x) ≤
      Cemb ^ 2 * ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2 := by
    intro x
    have h1 := hCemb P x
    have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 2) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P).toSection x) ≤
        ∑ m ∈ Finset.range 3,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x) :=
      Finset.single_le_sum
        (f := fun m => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x))
        (fun m _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + m) x _)
        (Finset.mem_range.mpr (by omega))
    have h3 : (∑ j ∈ Finset.range (a + 1 + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2 := by
      calc (∑ j ∈ Finset.range (a + 1 + 1), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
          ≤ ∑ j ∈ Finset.range (a + 1 + 1), R ^ 2 := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            rw [Finset.mem_range] at hj
            have hb := hPball j (by omega)
            nlinarith only [norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P), hb, hR]
        _ = ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 2) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P).toSection x)
        ≤ ∑ m ∈ Finset.range 3,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x) := h2
      _ ≤ Cemb ^ 2 * ∑ j ∈ Finset.range (a + 1 + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := h1
      _ ≤ Cemb ^ 2 * (((a + 1 + 1 : ℕ) : ℝ) * R ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Cemb ^ 2 * ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2 := (mul_assoc _ _ _).symm
  have hSsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 3 x
        ((covGrad (I := I) (M := M) g₀ 1 2 K1).toSection x) ≤ ΛS ^ 2 := by
    intro x
    have hcomm := Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g₀ 1 2 0 K1 x
    rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] at hcomm
    have hK1jet := Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_pointwise (I := I) (M := M)
      g₀ g₁ P htie 1 x
    rw [hΛS_sq]
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 3 x
          ((covGrad (I := I) (M := M) g₀ 1 2 K1).toSection x)
        = riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (0 + 1)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 (0 + 1) K1).toSection x) := hcomm
      _ ≤ 10 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (1 + 1)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (1 + 1) P).toSection x) := by
          exact hK1jet
      _ ≤ 10 * (Cemb ^ 2 * ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact hP2sup x
  set Hd : SmoothCcTensor g₀ 3 (2 + i) :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 (2 + i)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i K1) W1 with hHd_def
  have hsplit : DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
        (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁) - Hd =
      ∑ k ∈ Finset.range i,
        DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 (1 + (k + 1)) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i (k + 1))
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 (k + 1) W1) := by
    apply sub_eq_iff_eq_add.mpr
    exact (congrArg (fun C : SmoothCcTensor g₀ 3 2 => DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i C)
      (ricciFirstOrderKoszulCoeff_eq_raisedKoszul_contract_cometricDoubleTraceCast
        (I := I) (M := M) g₀ g₁)).trans
      ((Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.TopOrder.iteratedCovGrad_operatorFieldComposition_eq_coefficient_head_add_tail (I := I) (M := M) g₀ 3 1 2 K1 W1 i).trans
        (add_comm _ _))
  refine ⟨Hd, ?_, ?_, ?_⟩
  · intro x
    exact ricciFirstOrderKoszulCoeff_topTerm_pointwise_le
      (I := I) (M := M) g₀ g₁ P htie i ΛB hBsup x
  · exact ricciFirstOrderKoszulCoeff_topTerm_normSq_le
      (I := I) (M := M) g₀ g₁ P htie i ΛB hBsup
  · by_cases hi0 : i = 0
    · subst hi0
      rw [hsplit, Finset.sum_range_zero]
      have hz0 : ‖(0 : SmoothCcTensor g₀ 3 (2 + 0))‖ ^ 2 = 0 := by
        rw [lieFirstOrder_normSq_eq_integral (I := I) (M := M) g₀ 3 (2 + 0)
          (0 : SmoothCcTensor g₀ 3 (2 + 0))]
        rw [show (fun x : M => riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + 0) x
            ((0 : SmoothCcTensor g₀ 3 (2 + 0)).toSection x)) = (fun _ : M => (0 : ℝ))
            from funext (fun x => by
          rw [SmoothCcTensor.toSection_zero]
          simp only [ContMDiffSection.coe_zero, Pi.zero_apply]
          exact riemannianFiberNormSq_zero (I := I) (M := M) g₀ 3 (2 + 0) x)]
        simp
      rw [hz0]
      simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, le_refl]
    · have hipos : 1 ≤ i := Nat.pos_of_ne_zero hi0
      set grid : M → ℝ := fun x =>
        ∑ n ∈ Finset.range ((i - 1) + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + n) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 n
                (covGrad (I := I) (M := M) g₀ 1 2 K1)).toSection x)
            * ∑ l ∈ Finset.range ((i - 1) + 1 - n),
                riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + l) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l W1).toSection x) with hgrid_def
      obtain ⟨hgrid_int, hgrid_bound⟩ :=
        (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
          (I := I) (M := M) g₀ 1 3 3 1 (i - 1)).choose_spec.2
          (covGrad (I := I) (M := M) g₀ 1 2 K1) W1 ΛS ΛB hΛS_nn hΛB_nn hSsup
          hBsup
      have hgrid_nn : ∀ x : M, 0 ≤ grid x := by
        intro x
        refine Finset.sum_nonneg (fun n _ => ?_)
        refine mul_nonneg (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (3 + n) x _)
          (Finset.sum_nonneg (fun l _ =>
            riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 3 (1 + l) x _))
      have hKsup : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
            (K1.toSection x) ≤ ΛA ^ 2 := by
        exact hAsup
      have hpt := ricciFirstOrderKoszulCoeff_lowerTerms_pointwise_le
        (I := I) (M := M) g₀ g₁ i hipos K1 W1 Hd hsplit ΛA hKsup
        grid hgrid_def hgrid_nn
      have hF_int : MeasureTheory.Integrable
          (fun x => (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
            (ΛA ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
              grid x))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
        refine MeasureTheory.Integrable.const_mul ?_ _
        refine MeasureTheory.Integrable.add ?_ hgrid_int
        exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 3 (1 + i)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1)).const_mul _
      have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M)
        g₀ 3 (2 + i)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
          (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁) - Hd)
        _ hF_int hpt
      refine le_trans key ?_
      rw [MeasureTheory.integral_const_mul]
      rw [MeasureTheory.integral_add ((Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
        (I := I) (M := M) g₀ 3 (1 + i)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1)).const_mul _) hgrid_int]
      rw [MeasureTheory.integral_const_mul]
      have hW1i : (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤ FB i := by
        rw [← lieFirstOrder_normSq_eq_integral (I := I) (M := M) g₀ 3 (1 + i)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1)]
        have h1 : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1‖ ^ 2 ≤
            ∑ l ∈ Finset.range (i + 1), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l W1‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun l => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l W1‖ ^ 2)
            (fun l _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
        refine le_trans h1 ?_
        exact hBsum i hia
      have hgridI : (∫ x, grid x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
          Cta i * (ΛB ^ 2 * FA i + ΛS ^ 2 * FB i) := by
        refine le_trans hgrid_bound ?_
        rw [hCta_def]
        refine mul_le_mul_of_nonneg_left ?_ (hCta_nn i)
        have hKsum : (∑ n ∈ Finset.range ((i - 1) + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 n
              (covGrad (I := I) (M := M) g₀ 1 2 K1)‖ ^ 2) ≤ FA i := by
          have hshift : (∑ n ∈ Finset.range ((i - 1) + 1),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 n
                (covGrad (I := I) (M := M) g₀ 1 2 K1)‖ ^ 2) =
              ∑ n ∈ Finset.range ((i - 1) + 1),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 (n + 1) K1‖ ^ 2 :=
            Finset.sum_congr rfl (fun n _ =>
              iteratedCovGrad_covGrad_norm_sq (I := I) (M := M) g₀ 1 2 n K1)
          rw [hshift]
          rw [Nat.sub_add_cancel hipos]
          have hsub : (∑ n ∈ Finset.range i,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 (n + 1) K1‖ ^ 2) ≤
              ∑ m ∈ Finset.range (i + 1), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 m K1‖ ^ 2 := by
            rw [Finset.sum_range_succ']
            exact le_add_of_nonneg_right (sq_nonneg _)
          refine le_trans hsub ?_
          exact hAsum i hia
        have hWsum : (∑ l ∈ Finset.range ((i - 1) + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l W1‖ ^ 2) ≤ FB i := by
          have hsub : (∑ l ∈ Finset.range ((i - 1) + 1),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l W1‖ ^ 2) ≤
              ∑ l ∈ Finset.range (i + 1), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l W1‖ ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.mpr (by omega)) (fun l _ _ => sq_nonneg _)
          refine le_trans hsub ?_
          exact hBsum i hia
        exact add_le_add (mul_le_mul_of_nonneg_left hKsum (sq_nonneg ΛB))
          (mul_le_mul_of_nonneg_left hWsum (sq_nonneg ΛS))
      have hsum_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hfin : (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
          (ΛA ^ 2 * (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) +
            ∫ x, grid x ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
          (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
            (ΛA ^ 2 * FB i + Cta i * (ΛB ^ 2 * FA i + ΛS ^ 2 * FB i)) := by
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (sq_nonneg _) (operatorFieldApplicationGdiag_nonneg (E := E) i))
        exact add_le_add (mul_le_mul_of_nonneg_left hW1i (sq_nonneg ΛA)) hgridI
      refine le_trans hfin ?_
      have hone : (1 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
        le_add_of_nonneg_right hsum_nn
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        hone (hKc_nn i)

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
lemma tsmConvex_jet_eq (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (s : ℝ) (j : ℕ) :
    DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s) =
      (1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T' +
        s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
  rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
    iteratedCovGrad_add, iteratedCovGrad_smul, iteratedCovGrad_smul]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma tsmConvex_riemannianFiberNormSq_le (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T').toSection x) := by
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  rw [tsmConvex_jet_eq (I := I) (M := M) g₀ T T' s j]
  rw [show (((1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T' +
        s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) =
      ((1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T').toSection x +
        (s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (2 + j) x _ _) ?_
  rw [show (((1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T').toSection x) =
      (1 - s) • ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T').toSection x) from by
    rw [SmoothCcTensor.toSection_smul]; rfl]
  rw [show ((s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) =
      s • ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) from by
    rw [SmoothCcTensor.toSection_smul]; rfl]
  rw [Intrinsic.DeTurck.PrincipalCometric.riemannianFiberNormSq_smul_local (I := I) (M := M) g₀ 0 (2 + j) x (1 - s) _]
  rw [Intrinsic.DeTurck.PrincipalCometric.riemannianFiberNormSq_smul_local (I := I) (M := M) g₀ 0 (2 + j) x s _]
  have h1 : (1 - s) ^ 2 ≤ 1 := by nlinarith
  have h2 : s ^ 2 ≤ 1 := by nlinarith
  have hT_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x
    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)
  have hT'_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x
    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T').toSection x)
  nlinarith

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma tsmConvex_normSq_le (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
      2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 := by
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
  have hnorm : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
      (convexPerturbation (I := I) g₀ T T' s)‖ ≤
      (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ +
        s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
    rw [tsmConvex_jet_eq (I := I) (M := M) g₀ T T' s j]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h1ms, abs_of_nonneg hs0]
  have hnn := norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
    (convexPerturbation (I := I) g₀ T T' s))
  have hT_nn := norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T)
  have hT'_nn := norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T')
  have hle : (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ +
      s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
    nlinarith [mul_nonneg hs0 hT'_nn, mul_nonneg h1ms hT_nn]
  have hP2 : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
      (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
      (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖) ^ 2 :=
    pow_le_pow_left₀ hnn (le_trans hnorm hle) 2
  nlinarith [hP2, sq_nonneg (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ -
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖)]

private lemma tsmAffineCombination_eq (s x : ℝ) :
    (1 - s) * x + s * x = x := by
  ring

private lemma tsmScaledPair_eq (k x y : ℝ) :
    k * (2 * x + 2 * y) = 2 * k * (x + y) := by
  ring

private lemma tsmScaledEnvelope_le (k v : ℝ) (hk : 0 ≤ k) :
    k * (1 + 2 * v) ≤ 2 * k * (1 + v) := by
  nlinarith only [hk]

theorem linearizedRicciOrderZeroBaseCoeff_metricPerturbationPath_jetL2_perOrder_topOrderSeparated
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ Hd : SmoothCcTensor g₀ 2 (2 + i),
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (Hd.toSection x) ≤
                Ktop * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T').toSection x))) ∧
            ‖Hd‖ ^ 2 ≤ Ktop * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) ∧
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
                (linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s) - Hd‖ ^ 2 ≤
              Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
                (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨Kt, hKt_nn, Kc, hKc_nn, hgen⟩ :=
    ricciOrderZeroBaseCoeff_perOrder_l2_topOrderSeparated_up_to_order (I := I) (M := M) g₀ a
      ha_super hR hδ₀
  refine ⟨2 * Kt, mul_nonneg zero_le_two hKt_nn, ?_⟩
  refine ⟨fun i => 2 * Kc i, fun i => mul_nonneg zero_le_two (hKc_nn i), ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := sub_nonneg.mpr hs1
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
      ((1 - s) * δ' + s * δ) :=
    convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1
  have hδP_le : (1 - s) * δ' + s * δ ≤ δ₀ := by
    have e1 : (1 - s) * δ' ≤ (1 - s) * δ₀ := mul_le_mul_of_nonneg_left hδ'_le h1ms
    have e2 : s * δ ≤ s * δ₀ := mul_le_mul_of_nonneg_left hδ_le hs0
    have e3 : (1 - s) * δ₀ + s * δ₀ = δ₀ := tsmAffineCombination_eq s δ₀
    exact (add_le_add e1 e2).trans_eq e3
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
    fun y v w =>
      metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    rw [tsmConvex_jet_eq (I := I) (M := M) g₀ T T' s j]
    calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := tsmAffineCombination_eq s R
  obtain ⟨Hd, hpt, hL2h, hres⟩ := hgen (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i hi
  refine ⟨Hd, ?_, ?_, ?_⟩
  · intro x
    refine le_trans (hpt x) ?_
    have hsplit := tsmConvex_riemannianFiberNormSq_le (I := I) (M := M) g₀ T T' hs (i + 2) x
    calc Kt * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2)
            (convexPerturbation (I := I) g₀ T T' s)).toSection x)
        ≤ Kt * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T').toSection x)) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T').toSection x)) := tsmScaledPair_eq _ _ _
  · refine le_trans hL2h ?_
    have hsplit := tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs (i + 2)
    calc Kt * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2)
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2
        ≤ Kt * (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
            2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) := tsmScaledPair_eq _ _ _
  · refine le_trans hres ?_
    have hsum : (∑ j ∈ Finset.range (i + 2),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤
        ∑ j ∈ Finset.range (i + 2),
          (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_le_sum (fun j _ => tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs j)
    have hKc_i := hKc_nn i
    have hsum2 : (∑ j ∈ Finset.range (i + 2),
        (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) =
        2 * ∑ j ∈ Finset.range (i + 2),
          (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => (mul_add (2 : ℝ) _ _).symm)
    have hsum_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
        (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_nonneg (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2)
        ≤ Kc i * (1 + 2 * ∑ j ∈ Finset.range (i + 2),
            (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hKc_i
          rw [← hsum2]
          exact add_le_add (le_refl (1 : ℝ)) hsum
      _ ≤ 2 * Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
            (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
          exact tsmScaledEnvelope_le _ _ hKc_i

theorem linearizedRicciFirstOrderBaseCoeff_metricPerturbationPath_jetL2_perOrder_topOrderSeparated
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ Hd : SmoothCcTensor g₀ 3 (2 + i),
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x (Hd.toSection x) ≤
                Ktop * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) +
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T').toSection x))) ∧
            ‖Hd‖ ^ 2 ≤ Ktop * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) ∧
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
                (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s) - Hd‖ ^ 2 ≤
              Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
                (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨Kt, hKt_nn, Kc, hKc_nn, hgen⟩ :=
    ricciFirstOrderKoszulCoeff_perOrder_l2_topOrderSeparated_up_to_order (I := I) (M := M) g₀ a
      ha_super hR hδ₀
  refine ⟨2 * Kt, mul_nonneg zero_le_two hKt_nn, ?_⟩
  refine ⟨fun i => 2 * Kc i, fun i => mul_nonneg zero_le_two (hKc_nn i), ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := sub_nonneg.mpr hs1
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
      ((1 - s) * δ' + s * δ) :=
    convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1
  have hδP_le : (1 - s) * δ' + s * δ ≤ δ₀ := by
    have e1 : (1 - s) * δ' ≤ (1 - s) * δ₀ := mul_le_mul_of_nonneg_left hδ'_le h1ms
    have e2 : s * δ ≤ s * δ₀ := mul_le_mul_of_nonneg_left hδ_le hs0
    have e3 : (1 - s) * δ₀ + s * δ₀ = δ₀ := tsmAffineCombination_eq s δ₀
    exact (add_le_add e1 e2).trans_eq e3
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
    fun y v w =>
      metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    rw [tsmConvex_jet_eq (I := I) (M := M) g₀ T T' s j]
    calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := tsmAffineCombination_eq s R
  obtain ⟨Hd, hpt, hL2h, hres⟩ := hgen (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i hi
  refine ⟨Hd, ?_, ?_, ?_⟩
  · intro x
    refine le_trans (hpt x) ?_
    have hsplit := tsmConvex_riemannianFiberNormSq_le (I := I) (M := M) g₀ T T' hs (i + 1) x
    calc Kt * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1)
            (convexPerturbation (I := I) g₀ T T' s)).toSection x)
        ≤ Kt * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T').toSection x)) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T').toSection x)) := tsmScaledPair_eq _ _ _
  · refine le_trans hL2h ?_
    have hsplit := tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs (i + 1)
    calc Kt * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1)
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2
        ≤ Kt * (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
            2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) := tsmScaledPair_eq _ _ _
  · refine le_trans hres ?_
    have hsum : (∑ j ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤
        ∑ j ∈ Finset.range (i + 1),
          (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_le_sum (fun j _ => tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs j)
    have hKc_i := hKc_nn i
    have hsum2 : (∑ j ∈ Finset.range (i + 1),
        (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) =
        2 * ∑ j ∈ Finset.range (i + 1),
          (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => (mul_add (2 : ℝ) _ _).symm)
    have hsum_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 1),
        (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_nonneg (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2)
        ≤ Kc i * (1 + 2 * ∑ j ∈ Finset.range (i + 1),
            (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hKc_i
          rw [← hsum2]
          exact add_le_add (le_refl (1 : ℝ)) hsum
      _ ≤ 2 * Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
            (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
          exact tsmScaledEnvelope_le _ _ hKc_i

theorem linearizedRicciOrderZeroBaseCoeff_metricPerturbationPath_jetL2_perOrder_topOrderSeparated_allOrders
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧ ∃ Kleak : ℝ, 0 ≤ Kleak ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ Hd : SmoothCcTensor g₀ 2 (2 + i),
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (Hd.toSection x) ≤
                Ktop * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T').toSection x))) ∧
            ‖Hd‖ ^ 2 ≤ Ktop * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) ∧
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
                (linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s) - Hd‖ ^ 2 ≤
              Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
                (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
                Kleak * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) := by
  classical
  obtain ⟨Kt, hKt_nn, Kc, hKc_nn, hgen⟩ :=
    ricciOrderZeroBaseCoeff_perOrder_l2_topOrderSeparated (I := I) (M := M) g₀ a
      ha_super hR hδ₀
  refine ⟨2 * Kt, mul_nonneg zero_le_two hKt_nn, ?_⟩
  refine ⟨fun i => 2 * Kc i, fun i => mul_nonneg zero_le_two (hKc_nn i), 0, le_refl 0, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := sub_nonneg.mpr hs1
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
      ((1 - s) * δ' + s * δ) :=
    convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1
  have hδP_le : (1 - s) * δ' + s * δ ≤ δ₀ := by
    have e1 : (1 - s) * δ' ≤ (1 - s) * δ₀ := mul_le_mul_of_nonneg_left hδ'_le h1ms
    have e2 : s * δ ≤ s * δ₀ := mul_le_mul_of_nonneg_left hδ_le hs0
    have e3 : (1 - s) * δ₀ + s * δ₀ = δ₀ := tsmAffineCombination_eq s δ₀
    exact (add_le_add e1 e2).trans_eq e3
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
    fun y v w =>
      metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    rw [tsmConvex_jet_eq (I := I) (M := M) g₀ T T' s j]
    calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := tsmAffineCombination_eq s R
  obtain ⟨Hd, hpt, hL2h, hres⟩ := hgen (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i
  refine ⟨Hd, ?_, ?_, ?_⟩
  · intro x
    refine le_trans (hpt x) ?_
    have hsplit := tsmConvex_riemannianFiberNormSq_le (I := I) (M := M) g₀ T T' hs (i + 2) x
    calc Kt * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2)
            (convexPerturbation (I := I) g₀ T T' s)).toSection x)
        ≤ Kt * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T').toSection x)) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T').toSection x)) := tsmScaledPair_eq _ _ _
  · refine le_trans hL2h ?_
    have hsplit := tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs (i + 2)
    calc Kt * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2)
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2
        ≤ Kt * (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
            2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) := tsmScaledPair_eq _ _ _
  · rw [zero_mul, add_zero]
    refine le_trans hres ?_
    have hsum : (∑ j ∈ Finset.range (i + 2),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤
        ∑ j ∈ Finset.range (i + 2),
          (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_le_sum (fun j _ => tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs j)
    have hKc_i := hKc_nn i
    have hsum2 : (∑ j ∈ Finset.range (i + 2),
        (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) =
        2 * ∑ j ∈ Finset.range (i + 2),
          (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => (mul_add (2 : ℝ) _ _).symm)
    have hsum_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
        (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_nonneg (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2)
        ≤ Kc i * (1 + 2 * ∑ j ∈ Finset.range (i + 2),
            (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hKc_i
          rw [← hsum2]
          exact add_le_add (le_refl (1 : ℝ)) hsum
      _ ≤ 2 * Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
            (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
          exact tsmScaledEnvelope_le _ _ hKc_i

theorem linearizedRicciFirstOrderBaseCoeff_metricPerturbationPath_jetL2_perOrder_topOrderSeparated_allOrders
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧ ∃ Kleak : ℝ, 0 ≤ Kleak ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ Hd : SmoothCcTensor g₀ 3 (2 + i),
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x (Hd.toSection x) ≤
                Ktop * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) +
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T').toSection x))) ∧
            ‖Hd‖ ^ 2 ≤ Ktop * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) ∧
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
                (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s) - Hd‖ ^ 2 ≤
              Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
                (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
                Kleak * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) := by
  classical
  obtain ⟨Kt, hKt_nn, Kc, hKc_nn, Kleak, hKleak_nn, hgen⟩ :=
    ricciFirstOrderKoszulCoeff_perOrder_l2_topOrderSeparated_all_orders_with_top_order_leak (I := I) (M := M) g₀ a
      ha_super hR hδ₀
  refine ⟨2 * Kt, mul_nonneg zero_le_two hKt_nn, ?_⟩
  refine ⟨fun i => 2 * Kc i, fun i => mul_nonneg zero_le_two (hKc_nn i), 2 * Kleak,
    mul_nonneg zero_le_two hKleak_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := sub_nonneg.mpr hs1
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
      ((1 - s) * δ' + s * δ) :=
    convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1
  have hδP_le : (1 - s) * δ' + s * δ ≤ δ₀ := by
    have e1 : (1 - s) * δ' ≤ (1 - s) * δ₀ := mul_le_mul_of_nonneg_left hδ'_le h1ms
    have e2 : s * δ ≤ s * δ₀ := mul_le_mul_of_nonneg_left hδ_le hs0
    have e3 : (1 - s) * δ₀ + s * δ₀ = δ₀ := tsmAffineCombination_eq s δ₀
    exact (add_le_add e1 e2).trans_eq e3
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
    fun y v w =>
      metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    rw [tsmConvex_jet_eq (I := I) (M := M) g₀ T T' s j]
    calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := tsmAffineCombination_eq s R
  obtain ⟨Hd, hpt, hL2h, hres⟩ := hgen (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i
  refine ⟨Hd, ?_, ?_, ?_⟩
  · intro x
    refine le_trans (hpt x) ?_
    have hsplit := tsmConvex_riemannianFiberNormSq_le (I := I) (M := M) g₀ T T' hs (i + 1) x
    calc Kt * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1)
            (convexPerturbation (I := I) g₀ T T' s)).toSection x)
        ≤ Kt * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T').toSection x)) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T').toSection x)) := tsmScaledPair_eq _ _ _
  · refine le_trans hL2h ?_
    have hsplit := tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs (i + 1)
    calc Kt * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1)
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2
        ≤ Kt * (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
            2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) := tsmScaledPair_eq _ _ _
  · refine le_trans hres ?_
    have hsum : (∑ j ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤
        ∑ j ∈ Finset.range (i + 1),
          (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_le_sum (fun j _ => tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs j)
    have hleak : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1)
        (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
        2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
          2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2 :=
      tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs (i + 1)
    have hKc_i := hKc_nn i
    have hsum2 : (∑ j ∈ Finset.range (i + 1),
        (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) =
        2 * ∑ j ∈ Finset.range (i + 1),
          (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => (mul_add (2 : ℝ) _ _).symm)
    have hsum_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 1),
        (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_nonneg (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hleakT_nn : (0 : ℝ) ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    calc Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
              (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) +
          Kleak * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1)
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2
        ≤ Kc i * (1 + 2 * ∑ j ∈ Finset.range (i + 1),
              (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
            Kleak * (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
              2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hKc_i)
            (mul_le_mul_of_nonneg_left hleak hKleak_nn)
          rw [← hsum2]
          exact add_le_add (le_refl (1 : ℝ)) hsum
      _ ≤ 2 * Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
              (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
            2 * Kleak * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) := by
          exact add_le_add (tsmScaledEnvelope_le _ _ hKc_i)
            (le_of_eq (tsmScaledPair_eq _ _ _))

end TopOrderSeparatedMetricPerturbationPath

end DifferentialGeometry.Analysis.Sobolev

end
