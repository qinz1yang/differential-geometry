module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.TameBounds

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold ContinuousLinearMap
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Operator.Tensor

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma rsDomDomCongrSection_sub (g₀ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 2)) (X Y : SmoothCcTensor g₀ 2 2) :
    rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 σ (X - Y) =
      rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 σ X -
        rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 σ Y := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  change tensorRSDomDomCongr σ ((X - Y).toSection x) =
    tensorRSDomDomCongr σ (X.toSection x) - tensorRSDomDomCongr σ (Y.toSection x)
  rw [SmoothCcTensor.toSection_sub]
  rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem lieCorrectionZeroNEndoSec_sub_insert_eq_lieCorrectionZeroCdVField_sub
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ gB -
          lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g₀) =
      lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀ -
        lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ gB := by
  rw [endoSlotZeroCcTensor_sub (I := I) (M := M) g₀ 0,
    lieCorrectionZero_NEndoIns_decomp (I := I) (M := M) g₀ g₁ gB,
    lieCorrectionZero_NEndoIns_decomp (I := I) (M := M) g₀ g₁ g₀]
  abel

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem lieCorrectionZeroInsertionField_sub_eq_nEndoInsert
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ gB -
        lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g₀ =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ gB -
            lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g₀)
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2
              (Equiv.swap (0 : Fin 2) 1)
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ gB -
                  lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g₀)))
            (Equiv.swap (0 : Fin 2) 1) := by
  rw [endoSlotZeroCcTensor_sub (I := I) (M := M) g₀ 1,
    rsDomDomCongrSection_sub (I := I) (M := M) g₀ (Equiv.swap (0 : Fin 2) 1),
    deTurckLieCovariantDerivativeInsertion_reindex_sub (I := I) (M := M) g₀]
  change (_ + _) - (_ + _) = _
  abel

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroVFlat_sub_eq_trace_comp_kappa_sub
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ g₀ -
        lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1
        (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 1)
        (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀ -
          TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB) := by
  rw [OperatorField.ccOperatorFieldComp_sub_right]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroIVField_sub_eq_trace_comp_slotExtend_vflat_sub
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀ -
        lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ gB =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 1
        (lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 1 lieCorrectionZeroIVPerm)
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 1 2
          (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ g₀ -
            lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB)) := by
  rw [Calculus.CovariantDerivative.slotExtendIter_sub, OperatorField.ccOperatorFieldComp_sub_right]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroCdVField_sub_eq_comp_connectionDifference
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀ -
        lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ gB =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 2 1
        (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀ -
          lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ gB)
        (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) := by
  rw [OperatorField.operatorFieldComposition_sub_left]
  rfl

end DifferentialGeometry.Analysis.Spectral

end
