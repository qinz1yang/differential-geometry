module

public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Coefficient.L2JetBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseCometricMultiplier
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.MetricComparisonEndomorphismDifference
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion
public import DifferentialGeometry.Geometry.TensorField.SlotSubstitution

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
theorem inverseMetricDifferenceSlotCoefficient_sub_eq_neg_comp
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (y : M) (v w : TangentSpace I y),
      gT.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g T y v w)
    (hUtie : ∀ (y : M) (v w : TangentSpace I y),
      gU.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g U y v w) :
    inverseMetricDifferenceSlotCoefficient (I := I) g gT -
        inverseMetricDifferenceSlotCoefficient (I := I) g gU =
      -OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g gU))
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
            (symmRaiseEndo (I := I) (M := M) g (T - U)))
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gT))) := by
  rw [Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gT,
    Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gU,
    ← endoSlotZeroCcTensor_sub]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_neg]
  simp only [ContMDiffSection.coe_neg, Pi.neg_apply]
  rw [OperatorField.operatorFieldComposition_toSection, OperatorField.operatorFieldComposition_toSection]
  simp only [Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection, metricComparisonEndomorphismField_apply]
  rw [Tensor.CovGrad.OperatorField.Calculus.slotInsertFib_comp, Tensor.CovGrad.OperatorField.Calculus.slotInsertFib_comp]
  rw [ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [show metricComparisonDifferenceEndomorphismField (I := I) g gT x =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g gT x from rfl,
    show metricComparisonDifferenceEndomorphismField (I := I) g gU x =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g gU x from rfl]
  have hinv :
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g gT x -
          DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g gU x =
        metricComparisonEndomorphism (I := I) g gT x -
          metricComparisonEndomorphism (I := I) g gU x := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [sub_apply,
      metricComparisonEndomorphism_eq_diff_add_id]
    abel
  rw [hinv]
  rw [metricComparisonEndomorphism_sub_eq_neg_comp_symmRaiseEndo (I := I) (M := M) g gT gU T U hTtie hUtie x]
  rw [show -((metricComparisonEndomorphism (I := I) g gT x).comp
        ((symmRaiseEndo (I := I) (M := M) g (T - U) x).comp
          (metricComparisonEndomorphism (I := I) g gU x))) =
      (-1 : ℝ) • ((metricComparisonEndomorphism (I := I) g gT x).comp
        ((symmRaiseEndo (I := I) (M := M) g (T - U) x).comp
          (metricComparisonEndomorphism (I := I) g gU x))) by rw [neg_one_smul],
    DifferentialGeometry.Geometry.TensorField.slotInsertEndoFib_smul_left, neg_one_smul]
  rw [ContinuousLinearMap.comp_assoc]

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert

end
