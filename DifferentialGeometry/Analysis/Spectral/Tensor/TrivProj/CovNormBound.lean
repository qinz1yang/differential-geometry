module

public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerCovDiagonalBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.NormComparison
public import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.ChartTwistIdentity
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.SlotBound

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner
  (tensorInnerPointwise)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRSTwistInv_sq_norm_le_const_mul_tensorInnerPointwise_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K_M : Set M} (hK_M_compact : IsCompact K_M)
    (hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {b : M}, b ∈ K_M →
        ∀ X : TensorRSModel r s ℝ E,
          ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s X‖ ^ 2 ≤
            K * tensorInnerPointwise (I := I) (M := M) g r s b X X := by
  classical
  obtain ⟨K, hK_nn, h_chart⟩ :=
    NormEstimates.chartTrivializationNorm_le_const_mul_chartTensorInnerPointwise_rs_model_on_compact
      (I := I) (M := M) (E := E) g r s α hK_M_compact hK_M_sub_baseSet
  refine ⟨K, hK_nn, ?_⟩
  intro b hb X
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    hK_M_sub_baseSet hb
  set T : TensorRSModel r s ℝ E :=
    ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s X with hT_def
  have h_T : ‖T‖ ^ 2 ≤ K *
      ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T T :=
    h_chart b hb T
  have h_bridge :
      ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T T =
        tensorInnerPointwise (I := I) (M := M) g r s b
          (ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s T)
          (ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s T) :=
    ChartTensor.Inner.chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
      (I := I) (M := M) g r s α hb_base T T
  have h_round : ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s T = X := by
    rw [hT_def]
    exact ChartTensor.InnerBounds.chartRSTwist_chartRSTwistInv (I := I) (M := M) α hb_base r s X
  rw [h_bridge, h_round] at h_T
  exact h_T

omit [CompactSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_sum_chartRSTwistInv_cov_sq_norm_le_const_mul_tensorCovDerivPointwiseInner_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K_M : Set M} (hK_M_compact : IsCompact K_M)
    (hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s) {b : M},
        b ∈ K_M →
        ∑ i : Fin (Module.finrank ℝ E),
            ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
                (TensorRSSpace.toModel
                  (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))‖ ^ 2 ≤
          C * Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S S b := by
  classical
  obtain ⟨K, hK_nn, h_per⟩ :=
    chartRSTwistInv_sq_norm_le_const_mul_tensorInnerPointwise_on_compact
      (I := I) (M := M) g r s α hK_M_compact hK_M_sub_baseSet
  obtain ⟨C', hC'_nn, h_diag⟩ :=
    ChartTensor.InnerBounds.exists_sum_tensorInner_cov_chartBasis_diagonal_le_const_mul_covDerivInner_on_compact
      (I := I) (M := M) g r s α hK_M_compact hK_M_sub_baseSet
  refine ⟨K * C', mul_nonneg hK_nn hC'_nn, ?_⟩
  intro S b hb
  set cov : Fin (Module.finrank ℝ E) → TensorRSModel r s ℝ E := fun i =>
    TensorRSSpace.toModel
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)) with hcov_def
  set D : ℝ :=
    ∑ i : Fin (Module.finrank ℝ E),
      tensorInnerPointwise (I := I) (M := M) g r s b (cov i) (cov i) with hD_def
  have h_D_le : D ≤ C' * Variational.tensorCovDerivPointwiseInner
      (I := I) (M := M) g r s S S b := by
    rw [hD_def]
    exact h_diag S hb
  have h_sum_le_KD :
      ∑ i : Fin (Module.finrank ℝ E),
          ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s (cov i)‖ ^ 2 ≤
        K * D := by
    rw [hD_def, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    exact h_per hb (cov i)
  have h_KD_le : K * D ≤
      K * (C' * Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S S b) :=
    mul_le_mul_of_nonneg_left h_D_le hK_nn
  have h_assoc :
      K * (C' * Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S S b) =
        (K * C') *
          Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S S b := by
    ring
  calc ∑ i : Fin (Module.finrank ℝ E),
        ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s (cov i)‖ ^ 2
      ≤ K * D := h_sum_le_KD
    _ ≤ K * (C' * Variational.tensorCovDerivPointwiseInner
              (I := I) (M := M) g r s S S b) := h_KD_le
    _ = (K * C') *
          Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S S b := h_assoc

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRSTwistInv_sq_norm_le_const_mul_tensorInnerPointwise_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {b : M}, b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) →
        ∀ X : TensorRSModel r s ℝ E,
          ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s X‖ ^ 2 ≤
            K * tensorInnerPointwise (I := I) (M := M) g r s b X X :=
  chartRSTwistInv_sq_norm_le_const_mul_tensorInnerPointwise_on_compact
    (I := I) (M := M) g r s α
    (ChartTensor.InnerBounds.pouTsupport_isCompact (I := I) (M := M) α)
    (ChartTensor.InnerBounds.pouTsupport_subset_baseSet (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem
    exists_sum_chartRSTwistInv_cov_sq_norm_le_const_mul_tensorCovDerivPointwiseInner_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s) {b : M},
        b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) →
        ∑ i : Fin (Module.finrank ℝ E),
            ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
                (TensorRSSpace.toModel
                  (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))‖ ^ 2 ≤
          C * Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S S b :=
  exists_sum_chartRSTwistInv_cov_sq_norm_le_const_mul_tensorCovDerivPointwiseInner_on_compact
    (I := I) (M := M) g r s α
    (ChartTensor.InnerBounds.pouTsupport_isCompact (I := I) (M := M) α)
    (ChartTensor.InnerBounds.pouTsupport_subset_baseSet (I := I) (M := M) α)




end DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj

end

section

open DifferentialGeometry.Geometry.Metric.PointwiseInner
  (tensorInnerPointwise)
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem norm_sq_triv_christoffel_correction_le_const_mul_tensorInnerPointwise_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : Π b' : M, TensorRSSpace r s I b')
        (X : Π b' : M, TangentSpace I b')
        {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ‖(trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            (- (∑ i : Fin r,
                chartTensorRSInputSlotCorrection (I := I) r s g α T X b i)
              + (∑ l : Fin s,
                  chartTensorRSOutputSlotCorrection (I := I) r s g α T X b l))‖ ^ 2 ≤
        K * tensorInnerPointwise (I := I) (M := M) g r s b
            (TensorRSSpace.toModel
              (- (∑ i : Fin r,
                  chartTensorRSInputSlotCorrection (I := I) r s g α T X b i)
                + (∑ l : Fin s,
                    chartTensorRSOutputSlotCorrection (I := I) r s g α T X b l)))
            (TensorRSSpace.toModel
              (- (∑ i : Fin r,
                  chartTensorRSInputSlotCorrection (I := I) r s g α T X b i)
                + (∑ l : Fin s,
                    chartTensorRSOutputSlotCorrection (I := I) r s g α T X b l))) := by
  classical
  obtain ⟨K, hK_nn, hK_le⟩ :=
    chartRSTwistInv_sq_norm_le_const_mul_tensorInnerPointwise_on_pouTsupport
      (I := I) (M := M) g r s α
  refine ⟨K, hK_nn, ?_⟩
  intro T X b hb
  rw [triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M) r s α
    (UniformChartBounds.tsupport_chartAtlasPOU_subset_chartAt_source (I := I) (M := M) α hb)]
  exact hK_le hb _




end DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj

end

end
