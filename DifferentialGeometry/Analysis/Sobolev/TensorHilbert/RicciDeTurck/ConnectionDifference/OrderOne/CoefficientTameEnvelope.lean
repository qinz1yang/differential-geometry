module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.TameEnvelope
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.UniformCoefficients
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.UniformProduct
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.CoefficientContractionBounds

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
    DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral

noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem conn_norm_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ := by
  refine Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 1 (2 + i),
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 0 (3 + i)]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x =>
      (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ i x).symm)

omit [I.Boundaryless] in
private theorem core_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g₁ : SmoothRiemannianMetric I M) (A : ℝ)
    (hA : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤ A ^ 2) :
    (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2) ≤
      (3 * A) ^ 2 := by
  classical
  have hper : ∀ i : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ≤
        3 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ := by
    intro i
    rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
      (I := I) (M := M) g₀ g₁,
      Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M),
      Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq (I := I) (M := M)]
    calc
      _ ≤ Real.sqrt (Module.finrank ℝ E) *
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))‖ :=
        iteratedCovGrad_slotExtend_norm_le (I := I) (M := M) g₀ 2 3 i _
      _ ≤ Real.sqrt (Module.finrank ℝ E) *
          (Real.sqrt (Module.finrank ℝ E) *
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖) :=
        mul_le_mul_of_nonneg_left
          (iteratedCovGrad_slotExtend_norm_le (I := I) (M := M) g₀ 1 2 i _)
          (Real.sqrt_nonneg _)
      _ = 3 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ := by
        rw [conn_norm_eq (I := I) (M := M) g₀ g₁ i, hDim]
        have hs : Real.sqrt (3 : ℝ) ^ 2 = 3 :=
          Real.sq_sqrt (by norm_num)
        calc
          _ = Real.sqrt (3 : ℝ) ^ 2 *
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
                (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ := by ring_nf
          _ = _ := by rw [hs]
  have hsq : ∀ i : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 ≤
        9 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 := by
    intro i
    have h := pow_le_pow_left₀ (norm_nonneg _) (hper i) 2
    nlinarith
  calc
    _ ≤ ∑ i ∈ Finset.range 3,
        9 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hsq i
    _ = 9 * (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2) := by
      rw [Finset.mul_sum]
    _ ≤ 9 * A ^ 2 := mul_le_mul_of_nonneg_left hA (by norm_num)
    _ = (3 * A) ^ 2 := by ring

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem term_riemannianFiberNormSq
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
            (slotPermCc (I := I) (M := M) g₀ σ)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) := by
  refine riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
    (I := I) (M := M) g₀ 3 4 σ
    (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
    (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
      (slotPermCc (I := I) (M := M) g₀ σ)
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))
    (fun y d => ?_) q x
  have hy :
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I y from
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
          (slotPermCc (I := I) (M := M) g₀ σ)
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection y) d =
        Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) σ y
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I y from
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection y) d) := rfl
  rw [hy, Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem fullTerm_riemannianFiberNormSq
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermCc (I := I) (M := M) g₀ σ)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) := by
  rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
    (I := I) (M := M) g₀ 3 4
    (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
      (slotPermCc (I := I) (M := M) g₀ σ)
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ q x]
  exact term_riemannianFiberNormSq (I := I) (M := M) g₀ g₁ σ q x

omit [I.Boundaryless] in
private theorem term_norm
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (q : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
          (slotPermCc (I := I) (M := M) g₀ σ)
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))‖ =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ := by
  refine Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 3 (4 + q),
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 3 (4 + q)]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x =>
      term_riemannianFiberNormSq (I := I) (M := M) g₀ g₁ σ q x)

omit [I.Boundaryless] in
private theorem fullTerm_norm
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (q : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
            (slotPermCc (I := I) (M := M) g₀ σ)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ)‖ =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ := by
  refine Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 3 (4 + q),
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 3 (4 + q)]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x =>
      fullTerm_riemannianFiberNormSq (I := I) (M := M) g₀ g₁ σ ρ q x)

omit [I.Boundaryless] in
private theorem kernel_h2
    (g₀ g₁ : SmoothRiemannianMetric I M) (A : ℝ)
    (hA : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2) ≤ A ^ 2) :
    (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2) ≤
      (5 * A) ^ 2 := by
  classical
  have hsplit := kernelField_eq_neg_term_combination (I := I) (M := M) g₀ g₁
  have hper : ∀ i : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ≤
      5 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ := by
    intro i
    rw [hsplit, iteratedCovGrad_neg, norm_neg,
      iteratedCovGrad_add, iteratedCovGrad_add,
      iteratedCovGrad_add, iteratedCovGrad_add]
    exact norm_add_five_le_of_norm_eq
      (fullTerm_norm (I := I) (M := M) g₀ g₁ Parabolic.RicciLinearization.ConnectionDifference.permutationFinFourCycleOneThreeTwo Parabolic.RicciLinearization.ConnectionDifference.permutationFinThreeSwapZeroOne i)
      (fullTerm_norm (I := I) (M := M) g₀ g₁ Parabolic.RicciLinearization.ConnectionDifference.permutationFinFourSwapOneTwo Parabolic.RicciLinearization.ConnectionDifference.permutationFinThreeCycleZeroOneTwo i)
      (term_norm (I := I) (M := M) g₀ g₁ Parabolic.RicciLinearization.ConnectionDifference.permutationFinFourSwapBlocks i)
      (fullTerm_norm (I := I) (M := M) g₀ g₁ Parabolic.RicciLinearization.ConnectionDifference.permutationFinFourCycleZeroOneThreeTwo Parabolic.RicciLinearization.ConnectionDifference.permutationFinThreeSwapZeroOne i)
      (fullTerm_norm (I := I) (M := M) g₀ g₁ Parabolic.RicciLinearization.ConnectionDifference.permutationFinFourCycleZeroOneTwo Parabolic.RicciLinearization.ConnectionDifference.permutationFinThreeCycleZeroOneTwo i)
  have hsq : ∀ i : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2 ≤
      25 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 := by
    intro i
    have h := pow_le_pow_left₀ (norm_nonneg _) (hper i) 2
    nlinarith
  calc
    _ ≤ ∑ i ∈ Finset.range 3,
        25 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hsq i
    _ = 25 * (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2) := by
      rw [Finset.mul_sum]
    _ ≤ 25 * A ^ 2 := mul_le_mul_of_nonneg_left hA (by norm_num)
    _ = (5 * A) ^ 2 := by ring

theorem exists_uniform_linearizedRicciConnectionDifferenceOrder1CoeffField_jet_two_tame_bound
    {EU : Type*} [NormedAddCommGroup EU] [InnerProductSpace ℝ EU]
    [FiniteDimensional ℝ EU] [NeZero (Module.finrank ℝ EU)]
    {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
    {MU : Type*} [TopologicalSpace MU] [ChartedSpace HU MU]
    [IsManifold IU ∞ MU] [CompactSpace MU] [IU.Boundaryless]
    [BoundarylessManifold IU MU] [T2Space MU] [SigmaCompactSpace MU]
    (hDim : Module.finrank ℝ EU = 3)
    (gBase : SmoothRiemannianMetric IU MU) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric IU MU,
        MetricUniformEquivalentOn (I := IU) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := IU) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := IU) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric IU MU) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : MU) (v w : TangentSpace IU y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := IU) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := IU) (M := MU) g₀
              (ccTensorBilinSymm (I := IU) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ j ∈ Finset.range 4,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 3 2 i
              (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
                (I := IU) (M := MU) g₀ g₁)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  let : CompleteSpace EU := FiniteDimensional.completeSpace ℝ EU
  classical
  have hΛ0 : 0 ≤ Λ := le_trans (by norm_num) hΛ
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (I := IU) (M := MU) hDim gBase hΛ 3 4 2
  obtain ⟨Bt, hBt, htrace⟩ :=
    exists_uniform_deTurckLieTraceTwo_h2_bound (I := IU) (M := MU) hDim gBase hΛ0 hδ₀
  obtain ⟨Bc0, Bc1, hBc0, hBc1, hconn⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_uniform_ricciConnectionDifferenceLowOrder_tame_bound (I := IU) (M := MU) hDim gBase hΛ0 hδ₀
  let B0 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * (15 * Bc0 R)
  let B1 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * (15 * Bc1 R)
  refine ⟨B0, B1, fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (mul_nonneg (by norm_num) (hBc0 R hR)), fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (mul_nonneg (by norm_num) (hBc1 R hR)), ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound
    R A hR hA hP2 hP3
  let pureF : SmoothCcTensor g₀ 4 2 :=
    Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := IU) (M := MU) g₀ g₁
  let R1 : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := IU) (M := MU) g₀ 4 2 pureF fourTraceArgPerm0231
  let R2 : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := IU) (M := MU) g₀ 4 2 pureF fourTraceArgPerm0321
  let R3 : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := IU) (M := MU) g₀ 4 2 pureF fourTraceArgumentDoubleTransposition
  have hcomb : ricciCometricFourTraceCoefficient (I := IU) g₀ g₁ =
      ((1 : ℝ) / 2) • (R1 + R2 - pureF - R3) := by
    simpa only [pureF, R1, R2, R3] using
      ricciCometricFourTraceCoefficient_eq_reindex_combination
        (I := IU) (M := MU) g₀ g₁
  have hreindex : ∀ (ρ : Equiv.Perm (Fin 4)) (i : ℕ),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := IU) (M := MU) g₀ 4 2 pureF ρ)‖ =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i pureF‖ := by
    intro ρ i
    rw [Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots (I := IU) (M := MU),
      Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq (I := IU) (M := MU)]
  have hpure : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i pureF‖ ^ 2) ≤
      (Bt R) ^ 2 := by
    have ht := htrace g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound
      (Equiv.refl (Fin 4)) R hR hP2
    calc
      _ = ∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i
            (reindexedPureTrace (I := IU) (M := MU) g₀ g₁ 2
              (Equiv.refl (Fin 4)))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [reindexedPureTrace, Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots
          (I := IU) (M := MU),
          Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq (I := IU) (M := MU)]
        dsimp only [pureF]
        rw [DifferentialGeometry.Analysis.Spectral.pure_eq (I := IU) (M := MU) g₀ g₁]
      _ ≤ (Bt R) ^ 2 := ht
  have hcastNorm : ∀ i : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i
        (ricciCometricFourTraceCoefficient (I := IU) g₀ g₁)‖ ≤
      2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i pureF‖ := by
    intro i
    rw [hcomb, iteratedCovGrad_smul,
      iteratedCovGrad_sub, iteratedCovGrad_sub, iteratedCovGrad_add,
      norm_smul, Real.norm_eq_abs,
      show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
    have h1 := norm_add_le
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i R1)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i R2)
    have h2 := norm_sub_le
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i R1 +
        DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i R2)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i pureF)
    have h3 := norm_sub_le
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i R1 +
        DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i R2 -
        DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i pureF)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i R3)
    rw [show ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i R1‖ =
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i pureF‖ by
          exact hreindex fourTraceArgPerm0231 i,
      show ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i R2‖ =
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i pureF‖ by
          exact hreindex fourTraceArgPerm0321 i] at h1
    rw [show ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i R3‖ =
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i pureF‖ by
          exact hreindex fourTraceArgumentDoubleTransposition i] at h3
    linarith [norm_nonneg
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i pureF)]
  have hcast : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i
        (ricciCometricFourTraceCoefficient (I := IU) g₀ g₁)‖ ^ 2) ≤
      (2 * Bt R) ^ 2 := by
    have hsq : ∀ i : ℕ,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i
          (ricciCometricFourTraceCoefficient (I := IU) g₀ g₁)‖ ^ 2 ≤
        4 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i pureF‖ ^ 2 := by
      intro i
      have h := pow_le_pow_left₀ (norm_nonneg _) (hcastNorm i) 2
      nlinarith
    calc
      _ ≤ ∑ i ∈ Finset.range 3,
          4 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i pureF‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hsq i
      _ = 4 * (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 4 2 i pureF‖ ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ 4 * (Bt R) ^ 2 :=
        mul_le_mul_of_nonneg_left hpure (by norm_num)
      _ = (2 * Bt R) ^ 2 := by ring
  have hconnLow := hconn g₀ hEq hjet1 hjet2 g₁ P htie
    hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  have hcore := core_h2 (I := IU) (M := MU) hDim g₀ g₁
    (Bc0 R + Bc1 R * A) hconnLow
  have hkernel := kernel_h2 (I := IU) (M := MU) g₀ g₁
    (3 * (Bc0 R + Bc1 R * A)) hcore
  have hkernel' : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := IU) g₀ 3 4 i
        (linearizedRicciConnectionDifferenceOrder1KernelField
          (I := IU) g₀ g₁)‖ ^ 2) ≤
      (15 * (Bc0 R + Bc1 R * A)) ^ 2 := by
    convert hkernel using 1
    ring
  rw [linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp
    (I := IU) (M := MU) g₀ g₁]
  have hout := happ g₀ hEq hjet1 hjet2
      (ricciCometricFourTraceCoefficient (I := IU) g₀ g₁)
      (linearizedRicciConnectionDifferenceOrder1KernelField (I := IU) g₀ g₁)
      (2 * Bt R) (15 * (Bc0 R + Bc1 R * A))
      (mul_nonneg (by norm_num) (hBt R hR))
      (mul_nonneg (by norm_num)
        (add_nonneg (hBc0 R hR) (mul_nonneg (hBc1 R hR) hA)))
      hcast hkernel'
  have hfactor :
      Capp * (2 * Bt R) * (15 * (Bc0 R + Bc1 R * A)) =
        B0 R + B1 R * A := by
    simp only [B0, B1]
    ring
  rw [← hfactor]
  exact hout

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne

end
