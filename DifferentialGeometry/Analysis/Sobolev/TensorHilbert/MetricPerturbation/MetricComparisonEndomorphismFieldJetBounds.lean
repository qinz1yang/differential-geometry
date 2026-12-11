module

public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphismJetBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
public import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
theorem iteratedCovGrad_slotInsertEndoCc_one_le_three_mul_slotInsertEndoCc_zero
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (i : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1 Λ)‖ ≤
      3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ := by
  classical
  let F : M → ℝ := fun x => 3 *
    riemannianFiberNormSq (I := I) (M := M) g 1 (1 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)).toSection x)
  have hFint : Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g 1 (1 + i)
        (CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ))).const_mul _
  have hpt : ∀ x,
      riemannianFiberNormSq (I := I) (M := M) g 2 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1 Λ)).toSection x) ≤
        F x := by
    intro x
    have h := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
      (I := I) (M := M) g 1 Λ i x
    rw [hDim] at h
    norm_num at h
    simpa only [F, Nat.reduceAdd] using h
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 2 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1 Λ)) F hFint hpt
  have hint :
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g 1 (1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g 1 (1 + i)]
  dsimp only [F] at hsq
  rw [MeasureTheory.integral_const_mul, hint] at hsq
  refine le_of_sq_le_sq ?_
    (mul_nonneg (by norm_num) (norm_nonneg _))
  calc
    ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1 Λ)‖ ^ 2 ≤
        3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ^ 2 := hsq
    _ ≤ (3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖) ^ 2 := by
      nlinarith [sq_nonneg
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_slotInsertEndoCc_metricComparisonEndomorphismField_le
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 2 2 x
        ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g)).toSection x) ≤ 27 := by
  have h := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
    (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g g) 0 x
  rw [hDim] at h
  simp only [CovariantGradient.iteratedCovGrad_zero, Nat.add_zero, Nat.reduceAdd, pow_one] at h
  push_cast at h
  refine h.trans ?_
  have hid : riemannianFiberNormSq (I := I) (M := M) g 1 1 x
      ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0
        (metricComparisonEndomorphismField (I := I) (M := M) g g)).toSection x) ≤ 9 := by
    have hb := riemannianFiberNormSq_idEndo_le (I := I) (M := M) g x
    rw [hDim] at hb
    rw [← sharpFlatEndoCc_eq_slotInsert_fullRaised
      (I := I) (M := M) g g]
    norm_num at hb
    exact hb
  linarith

omit [I.Boundaryless] in
theorem iteratedCovGrad_slotInsertEndoCc_metricComparisonEndomorphismField_succ_eq_zero
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (m : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 (m + 1)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ = 0 := by
  have h := iteratedCovGrad_slotInsertEndoCc_one_le_three_mul_slotInsertEndoCc_zero (I := I) (M := M) hDim g (m + 1)
    (metricComparisonEndomorphismField (I := I) (M := M) g g)
  rw [iteratedCovGrad_slotInsert_fullRaised_id_succ_eq_zero
    (I := I) (M := M) g m, norm_zero, mul_zero] at h
  exact le_antisymm h (norm_nonneg _)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem slotInsertEndoCc_metricComparisonEndomorphismField_eq_inverseMetricDifferenceSlotCoefficient_add_slotInsertEndoCc_self (g gm : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g gm) =
      inverseMetricDifferenceSlotCoefficient (I := I) g gm +
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g) := by
  rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.metricComparisonEndomorphismField_diff_split (I := I) (M := M) g gm,
    Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_add,
    Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gm]

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert
