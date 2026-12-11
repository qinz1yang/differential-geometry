module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.ChartTwistIdentity
public import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.CovNormBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl.Defs
public import DifferentialGeometry.Analysis.Integration.L2.SquareRootBound

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_nonneg)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance CovL2BoundFromH1.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma
    chartWeight_mul_sum_chartRSTwistInv_cov_sq_norm_le_const_mul_tensorCovDerivPointwiseInner
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (w : M → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_le_one : ∀ x, w x ≤ 1)
    {K_M : Set M} (hK_M_compact : IsCompact K_M)
    (hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet)
    (hw_support : tsupport w ⊆ K_M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) (b : M),
        w b ^ 2 *
            (∑ i : Fin (Module.finrank ℝ E),
              ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
                  (TensorRSSpace.toModel
                    (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))‖ ^ 2) ≤
          C * Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S S b := by
  classical
  obtain ⟨C, hC_nn, h_sum⟩ :=
    TrivProj.exists_sum_chartRSTwistInv_cov_sq_norm_le_const_mul_tensorCovDerivPointwiseInner_on_compact
      (I := I) (M := M) g r s α hK_M_compact hK_M_sub_baseSet
  refine ⟨C, hC_nn, ?_⟩
  intro S b
  set SqSum : ℝ :=
    ∑ i : Fin (Module.finrank ℝ E),
      ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
          (TensorRSSpace.toModel
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))‖ ^ 2 with hSqSum_def
  set Q : ℝ :=
    Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S S b with hQ_def
  have hSqSum_nn : 0 ≤ SqSum := by
    rw [hSqSum_def]
    refine Finset.sum_nonneg ?_
    intro i _
    exact sq_nonneg _
  have hQ_nn : 0 ≤ Q := by
    rw [hQ_def]
    exact Variational.tensorCovDerivPointwiseInner_nonneg (I := I) (M := M) g r s S b
  by_cases hb : b ∈ K_M
  · have hw_b_nn : 0 ≤ w b := hw_nn b
    have hw_b_le_one : w b ≤ 1 := hw_le_one b
    have hw_sq_le_one : w b ^ 2 ≤ 1 := by
      have hsq : w b * w b ≤ 1 * 1 :=
        mul_le_mul hw_b_le_one hw_b_le_one hw_b_nn (by linarith)
      have hsq' : w b * w b ≤ 1 := by linarith
      rw [sq]; exact hsq'
    have hSqSum_le : SqSum ≤ C * Q := by
      rw [hSqSum_def, hQ_def]
      exact h_sum S hb
    have hCQ_nn : 0 ≤ C * Q := mul_nonneg hC_nn hQ_nn
    calc w b ^ 2 * SqSum
        ≤ 1 * (C * Q) :=
          mul_le_mul hw_sq_le_one hSqSum_le hSqSum_nn (by linarith)
      _ = C * Q := one_mul _
  · have hw_zero : w b = 0 := by
      by_contra hne
      exact hb (hw_support (subset_tsupport _ hne))
    have hLHS_zero : w b ^ 2 * SqSum = 0 := by
      rw [hw_zero]; ring
    rw [hLHS_zero]
    exact mul_nonneg hC_nn hQ_nn

private lemma le_sqrt_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) :
    x ≤ y ^ ((1 : ℝ) / 2) := by
  have h_xpow : x = (x ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← ENNReal.rpow_natCast x 2, ← ENNReal.rpow_mul]
    norm_num
  conv_lhs => rw [h_xpow]
  exact ENNReal.rpow_le_rpow h (by norm_num)

private lemma sqrt_ofReal_eq_ofReal_sqrt {S : ℝ} (hS : 0 ≤ S) :
    (ENNReal.ofReal S) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt S) := by
  rw [show S = Real.sqrt S * Real.sqrt S from (Real.mul_self_sqrt hS).symm,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    show (ENNReal.ofReal (Real.sqrt S)) * (ENNReal.ofReal (Real.sqrt S)) =
      (ENNReal.ofReal (Real.sqrt S)) ^ 2 from by ring,
    ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

private lemma eLpNorm_two_le_ofReal_sqrt
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {S : ℝ} (hS : 0 ≤ S)
    (h_sq : (eLpNorm f 2 μ) ^ 2 ≤ ENNReal.ofReal S) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt S) := by
  have h_pow := le_sqrt_of_sq_le h_sq
  rw [sqrt_ofReal_eq_ofReal_sqrt hS] at h_pow
  exact h_pow

private lemma coe_nnnorm_eq_ofReal_norm {X : Type*} [SeminormedAddCommGroup X]
    (x : X) :
    (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖x‖ := by
  rw [show ((‖x‖₊ : ℝ≥0∞)) = ‖x‖ₑ from (eNorm_eq_nnNorm x).symm,
    ← ofReal_norm x]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma integral_tensorCovDerivPointwiseInner_le_h1NormSq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) :
    ∫ b, Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s
        S.toCcTensor S.toCcTensor b
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ‖S‖ ^ 2 := by
  classical
  have h_norm_sq :
      ‖S‖ ^ 2 =
        Variational.tensorH1Inner (I := I) (M := M) g r s S.toCcTensor S.toCcTensor :=
    Variational.SmoothCcTensorH1.norm_sq_eq_inner_self (I := I) (M := M) S
  have h_l2_nn :
      0 ≤ tensorL2Inner (I := I) (M := M) g r s
            S.toCcTensor.toFun S.toCcTensor.toFun := by
    unfold tensorL2Inner
    refine integral_nonneg ?_
    intro b
    exact tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _
  rw [h_norm_sq, Variational.tensorH1Inner_def]
  linarith

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [I.Boundaryless] in
private lemma sq_eLpNorm_chartWeight_mul_sqrt_sum_le_const_mul_h1NormSq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (w : M → ℝ) {K_M : Set M}
    (hw_meas : AEStronglyMeasurable w
      ((riemannianVolumeMeasure (I := I) (M := M) g).restrict K_M))
    (hw_nn : ∀ x, 0 ≤ w x) (hw_le_one : ∀ x, w x ≤ 1)
    (hK_M_compact : IsCompact K_M)
    (hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet)
    (hw_support : tsupport w ⊆ K_M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Variational.SmoothCcTensorH1 g r s),
        (eLpNorm
            (fun b : M =>
              w b *
                Real.sqrt
                  (∑ i : Fin (Module.finrank ℝ E),
                    ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
                        (TensorRSSpace.toModel
                          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s
                            S.toCcTensor b
                            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))‖ ^ 2))
            2 (riemannianVolumeMeasure (I := I) (M := M) g)) ^ 2 ≤
          ENNReal.ofReal (C * ‖S‖ ^ 2) := by
  classical
  obtain ⟨C, hC_nn, h_pt⟩ :=
    chartWeight_mul_sum_chartRSTwistInv_cov_sq_norm_le_const_mul_tensorCovDerivPointwiseInner
      (I := I) (M := M) g r s α w hw_nn hw_le_one hK_M_compact hK_M_sub_baseSet
      hw_support
  refine ⟨C, hC_nn, ?_⟩
  intro S
  set ρ : M → ℝ := w with hρ_def
  set SqSum : M → ℝ := fun b : M =>
    ∑ i : Fin (Module.finrank ℝ E),
      ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
          (TensorRSSpace.toModel
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S.toCcTensor b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))‖ ^ 2 with hSqSum_def
  set f : M → ℝ := fun b : M => ρ b * Real.sqrt (SqSum b) with hf_def
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμ_def
  have hSqSum_nn : ∀ b : M, 0 ≤ SqSum b := by
    intro b
    rw [hSqSum_def]
    refine Finset.sum_nonneg ?_
    intro i _
    exact sq_nonneg _
  have h_pt_sq : ∀ b : M, (f b) ^ 2 ≤
      C * Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s
        S.toCcTensor S.toCcTensor b := by
    intro b
    have h_eq : (f b) ^ 2 = ρ b ^ 2 * SqSum b := by
      rw [hf_def, mul_pow]
      rw [show Real.sqrt (SqSum b) ^ 2 = SqSum b from Real.sq_sqrt (hSqSum_nn b)]
    rw [h_eq]
    exact h_pt S.toCcTensor b
  have hSqSum_cont : ContinuousOn SqSum K_M := by
    rw [hSqSum_def]
    refine continuousOn_finsetSum _ (fun i _ => ?_)
    have htriv := (Variational.tensorCovDeriv_chartBasis_trivImage_contMDiffOn
      (I := I) (M := M) g r s S.toCcTensor α i).continuousOn
    have hcov : ContinuousOn
        (fun b : M => ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
          (TensorRSSpace.toModel
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S.toCcTensor b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))
        (trivializationAt E (TangentSpace I) α).baseSet := by
      refine htriv.congr (fun b hb => ?_)
      rw [← TrivProj.triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel
        (I := I) (M := M) r s α hb]
      have hbRS : b ∈ (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).baseSet := by
        change b ∈ (trivializationAt E (TangentSpace I) α).baseSet ∩
          (trivializationAt E (TangentSpace I) α).baseSet
        exact ⟨hb, hb⟩
      change (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).linearMapAt ℝ b _ = _
      rw [Bundle.Trivialization.linearMapAt_apply, ite_eq_left hbRS]
      rfl
    exact (hcov.norm.pow 2).mono hK_M_sub_baseSet
  have hf_ae : AEStronglyMeasurable f μ := by
    have hK_meas : MeasurableSet K_M := hK_M_compact.measurableSet
    have hf_restrict : AEStronglyMeasurable f (μ.restrict K_M) :=
      hw_meas.mul
        (hSqSum_cont.sqrt.aestronglyMeasurable hK_meas)
    have hf_indicator : K_M.indicator f = f := by
      funext b
      by_cases hb : b ∈ K_M
      · exact Set.indicator_of_mem hb f
      · have hw_zero : w b = 0 := by
          by_contra hne
          exact hb (hw_support (subset_tsupport w hne))
        simp only [Set.indicator_of_notMem hb, hf_def, hρ_def, hw_zero, zero_mul]
    rw [← hf_indicator]
    exact (aestronglyMeasurable_indicator_iff hK_meas).2 hf_restrict
  have h_grad_int :
      Integrable (Variational.tensorCovDerivPointwiseInner
        (I := I) (M := M) g r s S.toCcTensor S.toCcTensor) μ :=
    Variational.tensorCovDerivPointwiseInner_integrable
      (I := I) (M := M) g r s S.toCcTensor S.toCcTensor
  have h_grad_nn : ∀ b : M, 0 ≤ Variational.tensorCovDerivPointwiseInner
      (I := I) (M := M) g r s S.toCcTensor S.toCcTensor b := fun b =>
    Variational.tensorCovDerivPointwiseInner_nonneg (I := I) (M := M) g r s _ b
  have h_int_le :
      ∫ b, Variational.tensorCovDerivPointwiseInner
        (I := I) (M := M) g r s S.toCcTensor S.toCcTensor b ∂μ ≤
      ‖S‖ ^ 2 :=
    integral_tensorCovDerivPointwiseInner_le_h1NormSq
      (I := I) (M := M) g r s S
  exact sq_eLpNorm_two_le_ofReal_mul_of_sq_le_mul hC_nn (norm_nonneg S) hf_ae
    h_grad_int h_grad_nn h_pt_sq h_int_le

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_eLpNorm_chartWeight_mul_sqrt_sum_chartRSTwistInv_cov_norm_sq_le_const_mul_h1Norm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (w : M → ℝ) {K_M : Set M}
    (hw_meas : AEStronglyMeasurable w
      ((riemannianVolumeMeasure (I := I) (M := M) g).restrict K_M))
    (hw_nn : ∀ x, 0 ≤ w x) (hw_le_one : ∀ x, w x ≤ 1)
    (hK_M_compact : IsCompact K_M)
    (hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet)
    (hw_support : tsupport w ⊆ K_M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Variational.SmoothCcTensorH1 g r s),
        eLpNorm
            (fun b : M =>
              w b *
                Real.sqrt
                  (∑ i : Fin (Module.finrank ℝ E),
                    ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
                        (TensorRSSpace.toModel
                          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s
                            S.toCcTensor b
                            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))‖ ^ 2))
            2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  obtain ⟨C, hC_nn, h_sq⟩ :=
    sq_eLpNorm_chartWeight_mul_sqrt_sum_le_const_mul_h1NormSq
      (I := I) (M := M) g r s α w hw_meas hw_nn hw_le_one hK_M_compact hK_M_sub_baseSet
      hw_support
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro S
  set T : ℝ := C * ‖S‖ ^ 2 with hT_def
  have hT_nn : 0 ≤ T := mul_nonneg hC_nn (sq_nonneg _)
  have h_eLpNorm_le :=
    eLpNorm_two_le_ofReal_sqrt hT_nn (h_sq S)
  have hS_nn : 0 ≤ ‖S‖ := norm_nonneg _
  have h_sqrt_factor :
      Real.sqrt T = Real.sqrt C * ‖S‖ := by
    rw [hT_def, Real.sqrt_mul hC_nn,
      show ‖S‖ ^ 2 = ‖S‖ * ‖S‖ from by ring,
      Real.sqrt_mul_self hS_nn]
  rw [h_sqrt_factor,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h_eLpNorm_le
  rw [show ENNReal.ofReal ‖S‖ = (‖S‖₊ : ℝ≥0∞) from
    (coe_nnnorm_eq_ofReal_norm S).symm] at h_eLpNorm_le
  exact h_eLpNorm_le

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_eLpNorm_chartPartitionOfUnity_mul_sqrt_sum_chartRSTwistInv_covariantNorm_sq_le_const_mul_h1SobolevNorm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Variational.SmoothCcTensorH1 g r s),
        eLpNorm
            (fun b : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
                Real.sqrt
                  (∑ i : Fin (Module.finrank ℝ E),
                    ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
                        (TensorRSSpace.toModel
                          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s
                            S.toCcTensor b
                            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))‖ ^ 2))
            2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) :=
  exists_eLpNorm_chartWeight_mul_sqrt_sum_chartRSTwistInv_cov_norm_sq_le_const_mul_h1Norm
    (I := I) (M := M) g r s α
    (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
    (chartAtlasPOU I M α).contMDiff.continuous.measurable.aestronglyMeasurable
    (fun x => (chartAtlasPOU I M).nonneg α x)
    (fun x => (chartAtlasPOU I M).le_one α x)
    ((isClosed_tsupport _).isCompact)
    (by
      intro x hx
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
      exact (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) α hx)
    (subset_rfl)




end DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection

end
