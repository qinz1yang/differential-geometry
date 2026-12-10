module
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferenceBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.CovariantDerivative
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.RadiusFreeDifference
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.PathIntegral
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.LowOrderKappaBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.VectorBundle.Expansion
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.MetricComparisonStability
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.TensorRaise
public import DifferentialGeometry.Analysis.Estimates.ProductBounds
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField.L2JetBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricSlotDifferenceFactor

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.TameEnvelope

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.ReverseMetricSlot

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem unit_sub
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S V : SmoothCcTensor g 0 s) (x : M) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s (S - V) x =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s S x -
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s V x := by
  rw [Tensor.CovGrad.UnitModel.unitModel, Tensor.CovGrad.UnitModel.unitModel, Tensor.CovGrad.UnitModel.unitModel]
  have hsec : (S - V).toSection x = S.toSection x - V.toSection x := by
    rw [SmoothCcTensor.toSection_sub]
    rfl
  rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (S - V).toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          S.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          V.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) from by
    rw [hsec]
    rfl]
  rw [Tensor0SSpace.toModel_sub]


private noncomputable def fullSlot3
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2
    (metricComparisonEndomorphismField (I := I) (M := M) g gm)


private noncomputable def raiseLast
    (g gm : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 3) : SmoothCcTensor g 0 3 :=
  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g connectionDifferenceLowOrderPermutation
    (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
      (fullSlot3 (I := I) (M := M) g gm)
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S))


omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem koszulOp_app
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u) :
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 3 3
        (Intrinsic.DeTurck.RicciConnectionDifference.koszulOp (I := I) (M := M) g)
        (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T) =
      Tensor.koszulCovecCc (I := I) g T := by
  have hs := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g T hT
  rw [Intrinsic.DeTurck.RicciConnectionDifference.koszulOp, OperatorField.ccOperatorFieldComp_smul_left, OperatorField.operatorFieldComposition_sub_left,
    OperatorField.operatorFieldComposition_add_left, ccOperatorFieldComp_permCoeff_eq_domDomCongrSection, ccOperatorFieldComp_permCoeff_eq_domDomCongrSection, ccOperatorFieldComp_permCoeff_eq_domDomCongrSection]
  rw [Tensor.koszulCovecCc, Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3, hs]


private noncomputable def kappaOp
    (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3
    (permCoeff (I := I) (M := M) g (finRotate 3).symm)
    (Intrinsic.DeTurck.RicciConnectionDifference.koszulOp (I := I) (M := M) g)


omit [I.Boundaryless] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
private theorem kappaOp_app
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) :
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 3 3
        (kappaOp (I := I) (M := M) g)
        (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T) =
      DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gm g := by
  rw [OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply, kappaOp, ← OperatorField.operatorFieldApply_assoc]
  rw [show OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
      (Intrinsic.DeTurck.RicciConnectionDifference.koszulOp (I := I) (M := M) g)
      (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T) =
        Tensor.koszulCovecCc (I := I) g T by
      rw [← OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply]
      exact koszulOp_app (I := I) (M := M) g T hT]
  rw [← OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply, ccOperatorFieldComp_permCoeff_eq_domDomCongrSection]
  exact (kappa_self (I := I) (M := M) g gm T htie).symm


omit [I.Boundaryless] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
private theorem kappa_pair
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (hU : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g U x u v =
        ccTensorBilin (I := I) g U x v u)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
        DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 3 3
        (kappaOp (I := I) (M := M) g)
        (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U)) := by
  rw [← kappaOp_app (I := I) (M := M) g gT T hT hTtie,
    ← kappaOp_app (I := I) (M := M) g gU U hU hUtie]
  rw [← OperatorField.ccOperatorFieldComp_sub_right, ← covGrad_sub]


private def correctionPermA : Equiv.Perm (Fin 5) :=
  ⟨![2, 3, 0, 1, 4], ![2, 3, 0, 1, 4], by decide, by decide⟩


private def correctionPermB : Equiv.Perm (Fin 5) :=
  ⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩


private noncomputable def correctionPk3
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 5 :=
  OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 4
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 P))


private noncomputable def correctionPhi
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    (σ : Equiv.Perm (Fin 5)) : SmoothCcTensor g 3 3 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 5 3
    (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 5 3
      (cometricDoubleTraceField (I := I) g 3) σ)
    (correctionPk3 (I := I) (M := M) g P)


omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem correction_formula
    (g gm g_bg : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g 0 2) :
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gm g_bg P =
      (1 / 2 : ℝ) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (correctionPhi (I := I) (M := M) g P correctionPermA)
          (metricLoweredConnectionDifference (I := I) (M := M) g gm g_bg) +
        (1 / 2 : ℝ) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (correctionPhi (I := I) (M := M) g P correctionPermB)
          (metricLoweredConnectionDifference (I := I) (M := M) g gm g_bg) := by
  rfl


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem correction_cross
    (g gT gU : SmoothRiemannianMetric I M)
    (U : SmoothCcTensor g 0 2) :
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g U -
        LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U =
      -LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU gT U := by
  let WT : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifference (I := I) (M := M) g gT g
  let WU : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifference (I := I) (M := M) g gU g
  let WC : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifference (I := I) (M := M) g gU gT
  have hW : WT - WU = -WC := by
    simp only [WT, WU, WC, metricLoweredConnectionDifference]
    module
  have hA := OperatorField.Basic.Spectral.operatorFieldApplication_sub_right (I := I) (M := M) g 3 3
    (correctionPhi (I := I) (M := M) g U correctionPermA) WT WU
  have hB := OperatorField.Basic.Spectral.operatorFieldApplication_sub_right (I := I) (M := M) g 3 3
    (correctionPhi (I := I) (M := M) g U correctionPermB) WT WU
  have hAn := OperatorField.Basic.Spectral.operatorFieldApplication_smul_right (I := I) (M := M) g 3 3
    (-1 : ℝ) (correctionPhi (I := I) (M := M) g U correctionPermA) WC
  have hBn := OperatorField.Basic.Spectral.operatorFieldApplication_smul_right (I := I) (M := M) g 3 3
    (-1 : ℝ) (correctionPhi (I := I) (M := M) g U correctionPermB) WC
  simp only [neg_one_smul] at hAn hBn
  have hA' :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (correctionPhi (I := I) (M := M) g U correctionPermA) WT -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (correctionPhi (I := I) (M := M) g U correctionPermA) WU =
      -OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
        (correctionPhi (I := I) (M := M) g U correctionPermA) WC := by
    rw [← hA, hW, hAn]
  have hB' :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (correctionPhi (I := I) (M := M) g U correctionPermB) WT -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (correctionPhi (I := I) (M := M) g U correctionPermB) WU =
      -OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
        (correctionPhi (I := I) (M := M) g U correctionPermB) WC := by
    rw [← hB, hW, hBn]
  rw [correction_formula (I := I) (M := M) g gT g U,
    correction_formula (I := I) (M := M) g gU g U,
    correction_formula (I := I) (M := M) g gU gT U]
  change
    ((1 / 2 : ℝ) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (correctionPhi (I := I) (M := M) g U correctionPermA) WT +
        (1 / 2 : ℝ) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (correctionPhi (I := I) (M := M) g U correctionPermB) WT) -
      ((1 / 2 : ℝ) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (correctionPhi (I := I) (M := M) g U correctionPermA) WU +
        (1 / 2 : ℝ) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (correctionPhi (I := I) (M := M) g U correctionPermB) WU) =
    -((1 / 2 : ℝ) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (correctionPhi (I := I) (M := M) g U correctionPermA) WC +
        (1 / 2 : ℝ) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (correctionPhi (I := I) (M := M) g U correctionPermB) WC)
  calc
    _ = (1 / 2 : ℝ) •
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
              (correctionPhi (I := I) (M := M) g U correctionPermA) WT -
            OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
              (correctionPhi (I := I) (M := M) g U correctionPermA) WU) +
        (1 / 2 : ℝ) •
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
              (correctionPhi (I := I) (M := M) g U correctionPermB) WT -
            OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
              (correctionPhi (I := I) (M := M) g U correctionPermB) WU) := by
      module
    _ = _ := by rw [hA', hB']; module


omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem raise_cross
    (g gT gU : SmoothRiemannianMetric I M) :
    raiseLast (I := I) (M := M) g gU
        (-DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU gT) =
      Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
        Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU := by
  refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  refine ContinuousMultilinearMap.ext fun v => ?_
  rw [raiseLast, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  have hv₀ : (fun i => v (connectionDifferenceLowOrderPermutation i)) = ![v 2, v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv₀]
  rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply]
  simp only [fullSlot3, Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection]
  rw [slotInsertEndoFib_apply_eval]
  simp only [Matrix.cons_val_zero]
  have hv :
      Function.update (![v 2, v 0, v 1] : Fin 3 → E) 0
          (tangentLinearMapToModel
            (metricComparisonEndomorphismField (I := I) (M := M) g gU x) (v 2)) =
        ![tangentLinearMapToModel
            (metricComparisonEndomorphismField (I := I) (M := M) g gU x) (v 2),
          v 0, v 1] := by
    funext i
    fin_cases i <;> simp
  rw [hv]
  rw [show Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3)
          (-DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU gT)).toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
      ![tangentLinearMapToModel
          (metricComparisonEndomorphismField (I := I) (M := M) g gU x) (v 2),
        v 0, v 1] =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 3
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3)
          (-DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU gT)) x
        ![tangentLinearMapToModel
            (metricComparisonEndomorphismField (I := I) (M := M) g gU x) (v 2),
          v 0, v 1] from rfl]
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  have hv₁ :
      (fun i =>
        (![tangentLinearMapToModel
            (metricComparisonEndomorphismField (I := I) (M := M) g gU x) (v 2),
          v 0, v 1] : Fin 3 → E) ((finRotate 3) i)) =
        ![v 0, v 1,
          tangentLinearMapToModel
            (metricComparisonEndomorphismField (I := I) (M := M) g gU x) (v 2)] := by
    funext i
    fin_cases i <;> simp
  rw [hv₁]
  rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 3
      (-DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU gT) x =
      -Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 3
        (DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU gT) x by
    simp only [Tensor.CovGrad.UnitModel.unitModel]
    rw [SmoothCcTensor.toSection_neg, ContMDiffSection.coe_neg,
      Pi.neg_apply, neg_apply,
      Tensor0SSpace.toModel_neg]]
  rw [neg_apply,
    kappa_unit (I := I) (M := M)]
  simp only [tangentLinearMapToModel_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (metricComparisonEndomorphismField (I := I) (M := M) g gU x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2)))) =
      metricComparisonEndomorphismField (I := I) (M := M) g gU x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2)) from
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm_apply_apply _]
  let a := (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)
  let b := (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)
  let c := (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2)
  change -gU.inner x
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gU gT x a b)
      (metricComparisonEndomorphismField (I := I) (M := M) g gU x c) = _
  rw [gU.symm x
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gU gT x a b)
    (metricComparisonEndomorphismField (I := I) (M := M) g gU x c)]
  rw [DifferentialGeometry.Analysis.Spectral.metricComparisonEndomorphismField_inner_eq (I := I) (M := M)]
  rw [g.symm x c (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gU gT x a b)]
  have hc := DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_cocycle
    (I := I) gT gU g x a b
  have hlowT := DeTurckRicci.VectorField.connectionDifferenceLoweredCc_unitModel_apply
    (I := I) (M := M) g gT x
    (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i))
  have hlowU := DeTurckRicci.VectorField.connectionDifferenceLoweredCc_unitModel_apply
    (I := I) (M := M) g gU x
    (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hlowT hlowU
  rw [unit_sub (I := I) (M := M), sub_apply, hlowT, hlowU]
  rw [hc, map_add, add_apply]
  ring


omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem moving_correction
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (x : M) (v w : TangentSpace I x),
      gT.inner x v w =
        g.inner x v w + ccTensorBilinSymm (I := I) g T x v w)
    (hUtie : ∀ (x : M) (v w : TangentSpace I x),
      gU.inner x v w =
        g.inner x v w + ccTensorBilinSymm (I := I) g U x v w) :
    raiseLast (I := I) (M := M) g gU
        (DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
          DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g -
          LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U)) =
      Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
        Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU := by
  have hmT := LieCorrection.ZeroOrder.Coefficient.metricConnectionDifferenceLoweredCoefficient_eq_lowered_add_correction (I := I) (M := M) g gT g T hTtie
  have hmU := LieCorrection.ZeroOrder.Coefficient.metricConnectionDifferenceLoweredCoefficient_eq_lowered_add_correction (I := I) (M := M) g gU g U hUtie
  rw [LieCorrection.ZeroOrder.VectorBundle.metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc (I := I) (M := M) g gT] at hmT
  rw [LieCorrection.ZeroOrder.VectorBundle.metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc (I := I) (M := M) g gU] at hmU
  have hsub := LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection_sub (I := I) (M := M) g gT g T U
  have hcross := correction_cross (I := I) (M := M) g gT gU U
  have hmC := LieCorrection.ZeroOrder.Coefficient.metricConnectionDifferenceLoweredCoefficient_eq_lowered_add_correction (I := I) (M := M) g gU gT U hUtie
  have hwC :
      metricLoweredConnectionDifference (I := I) (M := M) g gU gT =
        Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT := by
    simp only [metricLoweredConnectionDifference]
  rw [hwC] at hmC
  have hcore :
      DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
          DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g -
          LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U) =
        -DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU gT := by
    change
      metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g -
          metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU g -
          LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U) =
        -metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU gT
    rw [hmT, hmU, hsub]
    calc
      _ = (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
            Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU) +
          (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g U -
            LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) := by
        module
      _ = (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
            Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU) -
          LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU gT U := by
        rw [hcross]
        module
      _ = -(Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU -
            Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT +
          LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU gT U) := by
        module
      _ = -metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU gT := by
        rw [← hmC]
  rw [hcore]
  exact raise_cross (I := I) (M := M) g gT gU


omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem connSec_sub_eq
    (g gT gU : SmoothRiemannianMetric I M) :
    ConnectionDifference.connectionDifferenceSection (I := I) gT g -
        ConnectionDifference.connectionDifferenceSection (I := I) gU g =
      Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
            Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU)) := by
  rw [DeTurckVectorField.EndomorphismInsertion.connectionDifferenceSection_eq_cometricRaiseSlot0Field (I := I) (M := M) g gT,
    DeTurckVectorField.EndomorphismInsertion.connectionDifferenceSection_eq_cometricRaiseSlot0Field (I := I) (M := M) g gU,
    ← raise_sub (I := I) (M := M) g,
    ← domDomCongrSection_sub (I := I) (M := M) g]


omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private theorem raisePerm_h2
    (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 3) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S)) =
      covariantJetNormSq (I := I) (M := M) g 2 S := by
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S)) =
      covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S) := by
          unfold covariantJetNormSq
          apply Finset.sum_congr rfl
          intro q _
          rw [EndomorphismInsertion.norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
            (I := I) (M := M) g 1
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S) q]
    _ = covariantJetNormSq (I := I) (M := M) g 2 S :=
      covariantJetNormSq_domDomCongrSection (I := I) (M := M) g (finRotate 3) S


omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private theorem connSec_h2_eq
    (g gT gU : SmoothRiemannianMetric I M) :
    covariantJetNormSq (I := I) (M := M) g 2
        (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
          ConnectionDifference.connectionDifferenceSection (I := I) gU g) =
      covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU) := by
  rw [connSec_sub_eq (I := I) (M := M) g gT gU]
  exact raisePerm_h2 (I := I) (M := M) g _


omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private theorem raisePerm_h1
    (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 3) :
    covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S)) =
      covariantJetNormSq (I := I) (M := M) g 1 S := by
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S)) =
      covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S) := by
          unfold covariantJetNormSq
          apply Finset.sum_congr rfl
          intro q _
          rw [EndomorphismInsertion.norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
            (I := I) (M := M) g 1
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S) q]
    _ = covariantJetNormSq (I := I) (M := M) g 1 S :=
      covariantJetNormSq_domDomCongrSection (I := I) (M := M) g (finRotate 3) S


omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private theorem connSec_h1_eq
    (g gT gU : SmoothRiemannianMetric I M) :
    covariantJetNormSq (I := I) (M := M) g 1
        (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
          ConnectionDifference.connectionDifferenceSection (I := I) gU g) =
      covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU) := by
  rw [connSec_sub_eq (I := I) (M := M) g gT gU]
  exact raisePerm_h1 (I := I) (M := M) g _


omit [I.Boundaryless] in
private theorem slotExt_norm_le
    (g : SmoothRiemannianMetric I M) (r s i : ℕ)
    (Φ : SmoothCcTensor g r s) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g (r + 1) (s + 1) i
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s Φ)‖ ≤
      Real.sqrt (Module.finrank ℝ E) *
        ‖CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ := by
  classical
  let F : M → ℝ := fun x => (Module.finrank ℝ E : ℝ) *
    riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x)
  have hFint : Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g r (s + i)
      (CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)).const_mul _
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g (r + 1) ((s + 1) + i)
    (CovariantGradient.iteratedCovGrad (I := I) g (r + 1) (s + 1) i
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s Φ))
    F hFint (fun x => riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
      (I := I) (M := M) g r s Φ i x)
  have hint :
      (∫ x,
        riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        ‖CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g r (s + i)]
  dsimp only [F] at hsq
  rw [MeasureTheory.integral_const_mul, hint] at hsq
  refine le_of_sq_le_sq ?_
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity :
    (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ))]
  exact hsq


omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem sharp_eq_slot0
    (g gm : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gm =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
        (metricComparisonEndomorphismField (I := I) (M := M) g gm) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)).toSection x) om =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x
        (metricComparisonEndomorphism (I := I) g gm x) om from rfl]
  rw [Tensor.CovGrad.OperatorField.Calculus.cotangent_slot_apply (I := I) (M := M) x
    (metricComparisonEndomorphism (I := I) g gm x) om w]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gm).toSection x) om =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x
        (inverseMetricSharpFib (I := I) gm x om) from rfl]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om
      (metricComparisonEndomorphism (I := I) g gm x w) =
      gm.inner x (inverseMetricSharpFib (I := I) gm x om)
        (metricComparisonEndomorphism (I := I) g gm x w) from by
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
    exact (inverseMetricSharpFib_inner (I := I) gm x om
      (metricComparisonEndomorphism (I := I) g gm x w)).symm]
  rw [show metricComparisonEndomorphism (I := I) g gm x w =
      inverseMetricSharpFib (I := I) gm x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w) by
    rw [metricComparisonEndomorphism_apply]]
  rw [gm.symm x (inverseMetricSharpFib (I := I) gm x om)
    (inverseMetricSharpFib (I := I) gm x
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w))]
  rw [inverseMetricSharpFib_inner (I := I) gm x
    (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w)
    (inverseMetricSharpFib (I := I) gm x om)]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  rw [g.symm x w (inverseMetricSharpFib (I := I) gm x om)]


omit [I.Boundaryless] in
private theorem endo_slot_l2
    (g : SmoothRiemannianMetric I M) (s i : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) ^ s *
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖ ^ 2 := by
  let F : M → ℝ := fun x => (Module.finrank ℝ E : ℝ) ^ s *
    riemannianFiberNormSq (I := I) (M := M) g 1 (1 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)).toSection x)
  have hF : MeasureTheory.Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g 1 (1 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ))).const_mul _
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g (s + 1) ((s + 1) + i)
    (CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ))
    F hF (fun x =>
      riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
        (I := I) (M := M) g s Λ i x)
  have hint :
      (∫ x, riemannianFiberNormSq (I := I) (M := M) g 1 (1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  dsimp only [F] at hsq
  rw [MeasureTheory.integral_const_mul, hint] at hsq
  exact hsq


omit [I.Boundaryless] in
private theorem endo_slot_h2
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ) ≤
      (Module.finrank ℝ E : ℝ) ^ s *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ) := by
  unfold covariantJetNormSq
  calc
    ∑ i ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)‖ ^ 2 ≤
      ∑ i ∈ Finset.range 3, (Module.finrank ℝ E : ℝ) ^ s *
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        endo_slot_l2 (I := I) (M := M) g s i Λ
    _ = (Module.finrank ℝ E : ℝ) ^ s *
        ∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖ ^ 2 := by
      rw [Finset.mul_sum]


private theorem full_slot_h2
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gm) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  obtain ⟨K₀, hK₀, hsharp⟩ :=
    DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.sharp_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := fr ^ 2 * K₀
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg hfr 2) hK₀
  refine ⟨K, hK, ?_⟩
  intro gm P hP htie δ hδ_le hδ0 hδ
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (fullSlot3 (I := I) (M := M) g gm) ≤
      fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)) := by
      simpa only [fullSlot3, fr] using
        endo_slot_h2 (I := I) (M := M) g 2
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)
    _ = fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gm) := by
      rw [sharp_eq_slot0 (I := I) (M := M) g gm]
    _ ≤ fr ^ 2 * (K₀ *
        (1 + covariantJetNormSq (I := I) (M := M) g 2 P)) :=
      mul_le_mul_of_nonneg_left
        (hsharp gm P hP htie hδ_le hδ0 hδ) (pow_nonneg hfr 2)
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
      simp only [K]
      ring


private theorem raiseLast_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (S : SmoothCcTensor g 0 3),
      covariantJetNormSq (I := I) (M := M) g 2
          (raiseLast (I := I) (M := M) g gm S) ≤
        C * covariantJetNormSq (I := I) (M := M) g 2
            (fullSlot3 (I := I) (M := M) g gm) *
          covariantJetNormSq (I := I) (M := M) g 2 S := by
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 3
  refine ⟨C, hC, ?_⟩
  intro gm S
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (raiseLast (I := I) (M := M) g gm S) =
      covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (fullSlot3 (I := I) (M := M) g gm)
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S)) := by
      exact covariantJetNormSq_domDomCongrSection (I := I) (M := M) g connectionDifferenceLowOrderPermutation
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (fullSlot3 (I := I) (M := M) g gm)
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S))
    _ ≤ C * covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gm) *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S) := by
      simpa only [OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply] using happ
        (fullSlot3 (I := I) (M := M) g gm)
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S)
    _ = C * covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gm) *
        covariantJetNormSq (I := I) (M := M) g 2 S := by
      rw [covariantJetNormSq_domDomCongrSection (I := I) (M := M)]


private theorem raiseLast_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (S : SmoothCcTensor g 0 3),
      covariantJetNormSq (I := I) (M := M) g 1
          (raiseLast (I := I) (M := M) g gm S) ≤
        C * covariantJetNormSq (I := I) (M := M) g 2
            (fullSlot3 (I := I) (M := M) g gm) *
          covariantJetNormSq (I := I) (M := M) g 1 S := by
  obtain ⟨C, hC, happ⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_covariantJetNormSq_one_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 3
  refine ⟨C, hC, ?_⟩
  intro gm S
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (raiseLast (I := I) (M := M) g gm S) =
      covariantJetNormSq (I := I) (M := M) g 1
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (fullSlot3 (I := I) (M := M) g gm)
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S)) := by
      exact covariantJetNormSq_domDomCongrSection (I := I) (M := M) g connectionDifferenceLowOrderPermutation
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (fullSlot3 (I := I) (M := M) g gm)
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S))
    _ ≤ C * covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gm) *
        covariantJetNormSq (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S) := by
      simpa only [OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply] using happ
        (fullSlot3 (I := I) (M := M) g gm)
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3) S)
    _ = C * covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gm) *
        covariantJetNormSq (I := I) (M := M) g 1 S := by
      rw [covariantJetNormSq_domDomCongrSection (I := I) (M := M)]


private theorem kappa_pair_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v),
      covariantJetNormSq (I := I) (M := M) g 2
          (DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
            DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g) ≤
        K * covariantJetNormSq (I := I) (M := M) g 3 (T - U) := by
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 3
  let Jop : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2
      (kappaOp (I := I) (M := M) g)
  let K : ℝ := C * Jop
  have hJop : 0 ≤ Jop :=
    covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hK : 0 ≤ K := mul_nonneg hC hJop
  refine ⟨K, hK, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
  rw [kappa_pair (I := I) (M := M) g gT gU T U
    hT hU hTtie hUtie]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 3 3
          (kappaOp (I := I) (M := M) g)
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U))) ≤
      C * Jop *
        covariantJetNormSq (I := I) (M := M) g 2
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U)) := by
      simpa only [Jop] using happ
        (kappaOp (I := I) (M := M) g)
        (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U))
    _ ≤ C * Jop *
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) :=
      mul_le_mul_of_nonneg_left
        (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g (T - U)) hK
    _ = K * covariantJetNormSq (I := I) (M := M) g 3 (T - U) := by
      rfl


private theorem kappa_pair_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v),
      covariantJetNormSq (I := I) (M := M) g 1
          (DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
            DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g) ≤
        K * covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
  obtain ⟨C, hC, happ⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_covariantJetNormSq_one_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 3
  let Jop : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2
      (kappaOp (I := I) (M := M) g)
  let K : ℝ := C * Jop
  have hJop : 0 ≤ Jop :=
    covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hK : 0 ≤ K := mul_nonneg hC hJop
  refine ⟨K, hK, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
  rw [kappa_pair (I := I) (M := M) g gT gU T U
    hT hU hTtie hUtie]
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 3 3
          (kappaOp (I := I) (M := M) g)
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U))) ≤
      C * Jop *
        covariantJetNormSq (I := I) (M := M) g 1
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U)) := by
      simpa only [Jop] using happ
        (kappaOp (I := I) (M := M) g)
        (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U))
    _ ≤ C * Jop *
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) :=
      mul_le_mul_of_nonneg_left
        (DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_one_covGrad_le_two (I := I) (M := M) g (T - U)) hK
    _ = K * covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
      rfl


private theorem correction_diff_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U)) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) *
          covariantJetNormSq (I := I) (M := M) g 3 (T - U) := by
  obtain ⟨C, hC, hmul⟩ :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection_sobolev_two_mul_bound (I := I) (M := M) hDim g
  obtain ⟨Kw, hKw, hw⟩ :=
    wXi_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  let K : ℝ := C * Kw
  have hK : 0 ≤ K := mul_nonneg hC hKw
  refine ⟨K, hK, ?_⟩
  intro gT T U hT hTtie δ hδ_le hδ0 hδ
  have hraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U)) ≤
        C * covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
          covariantJetNormSq (I := I) (M := M) g 2
            (metricLoweredConnectionDifference (I := I) (M := M) g gT g) := by
    simpa only [covariantJetNormSq, Nat.reduceAdd] using
      hmul gT g (T - U)
  have hd := covariantJetNormSq_mono (I := I) (M := M) g
    (by omega : 2 ≤ 3) (T - U)
  have hw' := hw gT T hT hTtie hδ_le hδ0 hδ
  have hD0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 3 (T - U) :=
    covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hW0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2
      (metricLoweredConnectionDifference (I := I) (M := M) g gT g) :=
    covariantJetNormSq_nonneg (I := I) (M := M) g _
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U)) ≤
      C * covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
        covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) := hraw
    _ ≤ C * covariantJetNormSq (I := I) (M := M) g 3 (T - U) *
        covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd hC) hW0
    _ ≤ C * covariantJetNormSq (I := I) (M := M) g 3 (T - U) *
        (Kw * (1 + covariantJetNormSq (I := I) (M := M) g 3 T)) :=
      mul_le_mul_of_nonneg_left hw'
        (mul_nonneg hC hD0)
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) *
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) := by
      simp only [K]
      ring


private theorem correction_diff_h2_low
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U)) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) *
          covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
  obtain ⟨C, hC, hmul⟩ :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection_sobolev_two_mul_bound (I := I) (M := M) hDim g
  obtain ⟨Kw, hKw, hw⟩ :=
    wXi_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  let K : ℝ := C * Kw
  have hK : 0 ≤ K := mul_nonneg hC hKw
  refine ⟨K, hK, ?_⟩
  intro gT T U hT hTtie δ hδ_le hδ0 hδ
  have hraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U)) ≤
        C * covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
          covariantJetNormSq (I := I) (M := M) g 2
            (metricLoweredConnectionDifference (I := I) (M := M) g gT g) := by
    simpa only [covariantJetNormSq, Nat.reduceAdd] using
      hmul gT g (T - U)
  have hw' := hw gT T hT hTtie hδ_le hδ0 hδ
  have hD0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 (T - U) :=
    covariantJetNormSq_nonneg (I := I) (M := M) g _
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U)) ≤
      C * covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
        covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) := hraw
    _ ≤ C * covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
        (Kw * (1 + covariantJetNormSq (I := I) (M := M) g 3 T)) :=
      mul_le_mul_of_nonneg_left hw'
        (mul_nonneg hC hD0)
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) *
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
      simp only [K]
      ring


private noncomputable def perturb0
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 1 1 :=
  Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
    (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g T)


omit [I.Boundaryless] in
private theorem correctionPk3_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g 0 2) :
    covariantJetNormSq (I := I) (M := M) g 2
        (correctionPk3 (I := I) (M := M) g P) ≤
      27 * covariantJetNormSq (I := I) (M := M) g 2 P := by
  let fr : ℝ := Module.finrank ℝ E
  have hper : ∀ q : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 5 q
          (correctionPk3 (I := I) (M := M) g P)‖ ≤
        Real.sqrt fr *
          (Real.sqrt fr *
            (Real.sqrt fr *
              ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 q P‖)) := by
    intro q
    calc
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 5 q
          (correctionPk3 (I := I) (M := M) g P)‖ ≤
        Real.sqrt (Module.finrank ℝ E) *
          ‖CovariantGradient.iteratedCovGrad (I := I) g 2 4 q
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 P))‖ := by
            simpa only [correctionPk3, fr] using
              slotExt_norm_le (I := I) (M := M) g 2 4 q
                (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
                  (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 P))
      _ ≤ Real.sqrt fr *
          (Real.sqrt fr *
            ‖CovariantGradient.iteratedCovGrad (I := I) g 1 3 q
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 P)‖) := by
            exact mul_le_mul_of_nonneg_left
              (slotExt_norm_le (I := I) (M := M) g 1 3 q
                (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 P))
              (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt fr *
          (Real.sqrt fr *
            (Real.sqrt fr *
              ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 q P‖)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (slotExt_norm_le (I := I) (M := M) g 0 2 q P)
                (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)
  have hsq : ∀ q : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 5 q
          (correctionPk3 (I := I) (M := M) g P)‖ ^ 2 ≤
        27 * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 q P‖ ^ 2 := by
    intro q
    have h := pow_le_pow_left₀
      (norm_nonneg
        (CovariantGradient.iteratedCovGrad (I := I) g 3 5 q
          (correctionPk3 (I := I) (M := M) g P)))
      (hper q) 2
    have hs : Real.sqrt ((3 : ℕ) : ℝ) ^ 2 = 3 :=
      Real.sq_sqrt (by norm_num)
    calc
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 5 q
          (correctionPk3 (I := I) (M := M) g P)‖ ^ 2 ≤
        (Real.sqrt fr *
          (Real.sqrt fr *
            (Real.sqrt fr *
              ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 q P‖))) ^ 2 := h
      _ = 27 * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 q P‖ ^ 2 := by
        simp only [fr, hDim]
        rw [show
          (Real.sqrt ((3 : ℕ) : ℝ) *
            (Real.sqrt ((3 : ℕ) : ℝ) *
              (Real.sqrt ((3 : ℕ) : ℝ) *
                ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 q P‖))) ^ 2 =
            (Real.sqrt ((3 : ℕ) : ℝ) ^ 2) ^ 3 *
              ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 q P‖ ^ 2 by ring,
          hs]
        norm_num
  unfold covariantJetNormSq
  calc
    ∑ q ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 3 5 q
          (correctionPk3 (I := I) (M := M) g P)‖ ^ 2 ≤
      ∑ q ∈ Finset.range 3,
        27 * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 q P‖ ^ 2 :=
      Finset.sum_le_sum fun q _ => hsq q
    _ = 27 * ∑ q ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 q P‖ ^ 2 := by
      rw [Finset.mul_sum]


private theorem correctionPhi_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : SmoothCcTensor g 0 2) (σ : Equiv.Perm (Fin 5)),
        covariantJetNormSq (I := I) (M := M) g 2
            (correctionPhi (I := I) (M := M) g P σ) ≤
          C * covariantJetNormSq (I := I) (M := M) g 2 P := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 5 3
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (cometricDoubleTraceField (I := I) g 3)
  let C : ℝ := 27 * Ca * J
  have hJ : 0 ≤ J :=
    covariantJetNormSq_nonneg (I := I) (M := M) g
      (cometricDoubleTraceField (I := I) g 3)
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (by norm_num) hCa) hJ
  refine ⟨C, hC, ?_⟩
  intro P σ
  have hpk := correctionPk3_h2 (I := I) (M := M) hDim g P
  have hraw := happ
    (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 5 3
      (cometricDoubleTraceField (I := I) g 3) σ)
    (correctionPk3 (I := I) (M := M) g P)
  rw [covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g
    (cometricDoubleTraceField (I := I) g 3) σ] at hraw
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (correctionPhi (I := I) (M := M) g P σ) ≤
      Ca * J *
        covariantJetNormSq (I := I) (M := M) g 2
          (correctionPk3 (I := I) (M := M) g P) := by
            simpa only [correctionPhi, J] using hraw
    _ ≤ Ca * J *
        (27 * covariantJetNormSq (I := I) (M := M) g 2 P) :=
      mul_le_mul_of_nonneg_left hpk (mul_nonneg hCa hJ)
    _ = C * covariantJetNormSq (I := I) (M := M) g 2 P := by
      simp only [C]
      ring


omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private theorem perturb_h2_eq
    (g : SmoothRiemannianMetric I M) (D : SmoothCcTensor g 0 2)
    (hD : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D = D) :
    covariantJetNormSq (I := I) (M := M) g 2
        (perturb0 (I := I) (M := M) g D) =
      covariantJetNormSq (I := I) (M := M) g 2 D := by
  rw [show perturb0 (I := I) (M := M) g D =
      Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
          (Equiv.swap (0 : Fin 2) 1)
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D)) by
    simpa only [perturb0] using
      SymmetricEndomorphism.insert_symmRaise_eq (I := I) (M := M) g D]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D))) =
      covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
          (Equiv.swap (0 : Fin 2) 1)
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D)) := by
        unfold covariantJetNormSq
        apply Finset.sum_congr rfl
        intro q _
        rw [EndomorphismInsertion.norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
          (I := I) (M := M) g 0
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D)) q]
    _ = covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D) :=
      covariantJetNormSq_domDomCongrSection (I := I) (M := M) g
        (Equiv.swap (0 : Fin 2) 1)
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D)
    _ = covariantJetNormSq (I := I) (M := M) g 2 D := by rw [hD]


omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem correction_tel
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) :
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
        LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U =
      LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U) +
        (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g U -
          LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) := by
  rw [LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection_sub (I := I) (M := M) g gT g T U]
  abel


private theorem correction_h1_mul
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gm g_bg : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        covariantJetNormSq (I := I) (M := M) g 1
            (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gm g_bg P) ≤
          C * covariantJetNormSq (I := I) (M := M) g 2 P *
            covariantJetNormSq (I := I) (M := M) g 1
              (metricLoweredConnectionDifference (I := I) (M := M) g gm g_bg) := by
  obtain ⟨Cφ, hCφ, hφ⟩ :=
    correctionPhi_h2 (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_covariantJetNormSq_one_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 3
  let C : ℝ := Ca * Cφ
  have hC : 0 ≤ C := mul_nonneg hCa hCφ
  refine ⟨C, hC, ?_⟩
  intro gm g_bg P
  let W : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifference (I := I) (M := M) g gm g_bg
  let ΦA : SmoothCcTensor g 3 3 :=
    correctionPhi (I := I) (M := M) g P correctionPermA
  let ΦB : SmoothCcTensor g 3 3 :=
    correctionPhi (I := I) (M := M) g P correctionPermB
  let UA : SmoothCcTensor g 0 3 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3 ΦA W
  let UB : SmoothCcTensor g 0 3 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3 ΦB W
  let JP : ℝ := covariantJetNormSq (I := I) (M := M) g 2 P
  let JW : ℝ := covariantJetNormSq (I := I) (M := M) g 1 W
  have hJP : 0 ≤ JP := covariantJetNormSq_nonneg (I := I) (M := M) g P
  have hJW : 0 ≤ JW := covariantJetNormSq_nonneg (I := I) (M := M) g W
  have hA :
      covariantJetNormSq (I := I) (M := M) g 1 UA ≤ C * JP * JW := by
    calc
      covariantJetNormSq (I := I) (M := M) g 1 UA ≤
          Ca * covariantJetNormSq (I := I) (M := M) g 2 ΦA * JW := by
        simpa only [UA, ΦA, W, JW, OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply] using
          happ ΦA W
      _ ≤ Ca * (Cφ * JP) * JW := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (by simpa only [ΦA, JP] using hφ P correctionPermA) hCa)
          hJW
      _ = C * JP * JW := by
        simp only [C]
        ring
  have hB :
      covariantJetNormSq (I := I) (M := M) g 1 UB ≤ C * JP * JW := by
    calc
      covariantJetNormSq (I := I) (M := M) g 1 UB ≤
          Ca * covariantJetNormSq (I := I) (M := M) g 2 ΦB * JW := by
        simpa only [UB, ΦB, W, JW, OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply] using
          happ ΦB W
      _ ≤ Ca * (Cφ * JP) * JW := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (by simpa only [ΦB, JP] using hφ P correctionPermB) hCa)
          hJW
      _ = C * JP * JW := by
        simp only [C]
        ring
  have hadd := covariantJetNormSq_add_le (I := I) (M := M) g 1
    ((1 / 2 : ℝ) • UA) ((1 / 2 : ℝ) • UB)
  rw [covariantJetNormSq_smul, covariantJetNormSq_smul] at hadd
  rw [correction_formula (I := I) (M := M) g gm g_bg P]
  change covariantJetNormSq (I := I) (M := M) g 1
      ((1 / 2 : ℝ) • UA + (1 / 2 : ℝ) • UB) ≤ C * JP * JW
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        ((1 / 2 : ℝ) • UA + (1 / 2 : ℝ) • UB) ≤
      2 * (((1 / 2 : ℝ) ^ 2 *
          covariantJetNormSq (I := I) (M := M) g 1 UA) +
        (1 / 2 : ℝ) ^ 2 *
          covariantJetNormSq (I := I) (M := M) g 1 UB) := hadd
    _ ≤ C * JP * JW := by
      nlinarith


omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem mcd_sub_eq
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g -
        metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU g =
      (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
        metricLoweredConnectionDifference (I := I) (M := M) g gU g) +
      (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
        LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) := by
  rw [LieCorrection.ZeroOrder.Coefficient.metricConnectionDifferenceLoweredCoefficient_eq_lowered_add_correction (I := I) (M := M) g gT g T hTtie,
    LieCorrection.ZeroOrder.Coefficient.metricConnectionDifferenceLoweredCoefficient_eq_lowered_add_correction (I := I) (M := M) g gU g U hUtie]
  module



private theorem fullSlot1_h2
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gm)) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  obtain ⟨K₀, hK₀, hsharp⟩ :=
    DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.sharp_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := fr ^ 1 * K₀
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg hfr 1) hK₀
  refine ⟨K, hK, ?_⟩
  intro gm P hP htie δ hδ_le hδ0 hδ
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)) ≤
      fr ^ 1 * covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)) := by
      simpa only [fr] using
        endo_slot_h2 (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)
    _ = fr ^ 1 * covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gm) := by
      rw [sharp_eq_slot0 (I := I) (M := M) g gm]
    _ ≤ fr ^ 1 * (K₀ *
        (1 + covariantJetNormSq (I := I) (M := M) g 2 P)) :=
      mul_le_mul_of_nonneg_left
        (hsharp gm P hP htie hδ_le hδ0 hδ) (pow_nonneg hfr 1)
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
      simp only [K]
      ring


theorem exists_metricLoweredConnectionDifference_covariantJetNormSq_two_sub_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gT gU g_bg : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU),
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
            metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 U) *
          covariantJetNormSq (I := I) (M := M) g 3 (T - U) := by
  obtain ⟨Cr, hCr, hraise⟩ :=
    raiseLast_h2 (I := I) (M := M) hDim g
  obtain ⟨Ks, hKs, hslot⟩ :=
    full_slot_h2 (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Kk, hKk, hkappa⟩ :=
    kappa_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨Kc, hKc, hcorr⟩ :=
    correction_diff_h2 (I := I) (M := M) hDim g hδ₀0 hδ₀
  let K : ℝ := 2 * Cr * Ks * (Kk + Kc)
  have hK : 0 ≤ K :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hCr) hKs)
      (add_nonneg hKk hKc)
  refine ⟨K, hK, ?_⟩
  intro gT gU g_bg T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
  let JT : ℝ := covariantJetNormSq (I := I) (M := M) g 3 T
  let JU : ℝ := covariantJetNormSq (I := I) (M := M) g 3 U
  let JD : ℝ := covariantJetNormSq (I := I) (M := M) g 3 (T - U)
  let X : SmoothCcTensor g 0 3 :=
    DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
      DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g
  let Y : SmoothCcTensor g 0 3 :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U)
  have hbg :
      metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
          metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg =
        Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU := by
    simp only [metricLoweredConnectionDifference]
    module
  have hexact :
      metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
          metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg =
        raiseLast (I := I) (M := M) g gU (X - Y) := by
    rw [hbg]
    exact (moving_correction (I := I) (M := M) g gT gU T U
      hTtie hUtie).symm
  have hJT : 0 ≤ JT := covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hJU : 0 ≤ JU := covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hJD : 0 ≤ JD := covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hX : covariantJetNormSq (I := I) (M := M) g 2 X ≤ Kk * JD := by
    simpa only [X, JD] using
      hkappa gT gU T U hT hU hTtie hUtie
  have hY :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
        Kc * (1 + JT) * JD := by
    simpa only [Y, JT, JD] using
      hcorr gT T U hT hTtie hδT_le hδT0 hδT
  have hX0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 X :=
    covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hY0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 Y :=
    covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hk_up : Kk * JD ≤ Kk * (1 + JT) * JD := by
    calc
      Kk * JD = Kk * 1 * JD := by ring
      _ ≤ Kk * (1 + JT) * JD :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hJT) hKk) hJD
  have hsum :
      covariantJetNormSq (I := I) (M := M) g 2 X +
          covariantJetNormSq (I := I) (M := M) g 2 Y ≤
        (Kk + Kc) * (1 + JT) * JD := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 X +
          covariantJetNormSq (I := I) (M := M) g 2 Y ≤
        Kk * JD + Kc * (1 + JT) * JD := add_le_add hX hY
      _ ≤ Kk * (1 + JT) * JD + Kc * (1 + JT) * JD :=
        add_le_add hk_up (le_refl _)
      _ = (Kk + Kc) * (1 + JT) * JD := by ring
  have hinner :
      covariantJetNormSq (I := I) (M := M) g 2 (X - Y) ≤
        2 * (Kk + Kc) * (1 + JT) * JD := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (X - Y) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 X +
          covariantJetNormSq (I := I) (M := M) g 2 Y) :=
            DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 X Y
      _ ≤ 2 * ((Kk + Kc) * (1 + JT) * JD) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 2 * (Kk + Kc) * (1 + JT) * JD := by ring
  have hinner0 :
      0 ≤ covariantJetNormSq (I := I) (M := M) g 2 (X - Y) :=
    covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hJU23 := covariantJetNormSq_mono (I := I) (M := M) g
    (by omega : 2 ≤ 3) U
  have hslot2 :
      covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gU) ≤
        Ks * (1 + JU) := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gU) ≤
        Ks * (1 + covariantJetNormSq (I := I) (M := M) g 2 U) :=
          hslot gU U hU hUtie hδU_le hδU0 hδU
      _ ≤ Ks * (1 + JU) :=
        mul_le_mul_of_nonneg_left (by
          dsimp only [JU]
          exact add_le_add (le_refl 1) hJU23) hKs
  have hslot0 :
      0 ≤ covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gU) :=
    covariantJetNormSq_nonneg (I := I) (M := M) g _
  rw [hexact]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (raiseLast (I := I) (M := M) g gU (X - Y)) ≤
      Cr * covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gU) *
        covariantJetNormSq (I := I) (M := M) g 2 (X - Y) :=
      hraise gU (X - Y)
    _ ≤ Cr * (Ks * (1 + JU)) *
        covariantJetNormSq (I := I) (M := M) g 2 (X - Y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hslot2 hCr) hinner0
    _ ≤ Cr * (Ks * (1 + JU)) *
        (2 * (Kk + Kc) * (1 + JT) * JD) :=
      mul_le_mul_of_nonneg_left hinner
        (mul_nonneg hCr
          (mul_nonneg hKs (by linarith)))
    _ = K * (1 + JT) * (1 + JU) * JD := by
      simp only [K]
      ring


theorem exists_metricLoweredConnectionDifference_covariantJetNormSq_one_sub_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU g_bg : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
            metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg) ≤
        (B0 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨Cr, hCr, hraise⟩ :=
    raiseLast_h1 (I := I) (M := M) hDim g
  obtain ⟨Ks, hKs, hslot⟩ :=
    full_slot_h2 (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Kk, hKk, hkappa⟩ :=
    kappa_pair_h1 (I := I) (M := M) hDim g
  obtain ⟨Kc, hKc, hcorr⟩ :=
    correction_diff_h2_low (I := I) (M := M) hDim g hδ₀0 hδ₀
  let Q0 : ℝ → ℝ := fun R =>
    2 * Cr * Ks * (1 + R ^ 2) * (Kk + Kc)
  let Q1 : ℝ → ℝ := fun R =>
    2 * Cr * Ks * (1 + R ^ 2) * Kc
  let B0 : ℝ → ℝ := fun R => Real.sqrt (Q0 R)
  let B1 : ℝ → ℝ := fun R => Real.sqrt (Q1 R)
  have hQ0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q0 R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hCr) hKs)
        (by positivity))
      (add_nonneg hKk hKc)
  have hQ1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q1 R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hCr) hKs)
        (by positivity))
      hKc
  refine ⟨B0, B1, fun R hR => Real.sqrt_nonneg _,
    fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro gT gU g_bg T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 hR hA hD2 hU2 hT3 hTU2
  let JT : ℝ := covariantJetNormSq (I := I) (M := M) g 3 T
  let JD : ℝ := covariantJetNormSq (I := I) (M := M) g 2 (T - U)
  let X : SmoothCcTensor g 0 3 :=
    DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
      DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g
  let Y : SmoothCcTensor g 0 3 :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U)
  have hbg :
      metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
          metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg =
        Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU := by
    simp only [metricLoweredConnectionDifference]
    module
  have hexact :
      metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
          metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg =
        raiseLast (I := I) (M := M) g gU (X - Y) := by
    rw [hbg]
    exact (moving_correction (I := I) (M := M) g gT gU T U
      hTtie hUtie).symm
  have hJT0 : 0 ≤ JT := covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hJD0 : 0 ≤ JD := covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hX :
      covariantJetNormSq (I := I) (M := M) g 1 X ≤ Kk * JD := by
    simpa only [X, JD] using
      hkappa gT gU T U hT hU hTtie hUtie
  have hY2 :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
        Kc * (1 + JT) * JD := by
    simpa only [Y, JT, JD] using
      hcorr gT T U hT hTtie hδT_le hδT0 hδT
  have hY1 :
      covariantJetNormSq (I := I) (M := M) g 1 Y ≤
        Kc * (1 + JT) * JD := by
    exact (covariantJetNormSq_mono (I := I) (M := M) g
      (by omega : 1 ≤ 2) Y).trans hY2
  have hsum :
      covariantJetNormSq (I := I) (M := M) g 1 X +
          covariantJetNormSq (I := I) (M := M) g 1 Y ≤
        (Kk + Kc * (1 + JT)) * JD := by
    calc
      _ ≤ Kk * JD + (Kc * (1 + JT) * JD) :=
        add_le_add hX hY1
      _ = (Kk + Kc * (1 + JT)) * JD := by ring
  have hinner :
      covariantJetNormSq (I := I) (M := M) g 1 (X - Y) ≤
        2 * (Kk + Kc * (1 + JT)) * JD := by
    calc
      covariantJetNormSq (I := I) (M := M) g 1 (X - Y) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 1 X +
            covariantJetNormSq (I := I) (M := M) g 1 Y) :=
        DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 1 X Y
      _ ≤ 2 * ((Kk + Kc * (1 + JT)) * JD) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 2 * (Kk + Kc * (1 + JT)) * JD := by ring
  have hinner0 :
      0 ≤ covariantJetNormSq (I := I) (M := M) g 1 (X - Y) :=
    covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hslot2 :
      covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gU) ≤
        Ks * (1 + R ^ 2) := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gU) ≤
        Ks * (1 + covariantJetNormSq (I := I) (M := M) g 2 U) :=
          hslot gU U hU hUtie hδU_le hδU0 hδU
      _ ≤ Ks * (1 + R ^ 2) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [add_comm] using add_le_add_left hU2 1) hKs
  have hJT3 : JT ≤ A ^ 2 := by
    simpa only [JT] using hT3
  have hJD2 : JD ≤ D2 ^ 2 := by
    simpa only [JD] using hTU2
  have hpart :
      Kk + Kc * (1 + JT) ≤
        Kk + Kc * (1 + A ^ 2) := by
    calc
      Kk + Kc * (1 + JT) = Kc * (JT + 1) + Kk := by ring
      _ ≤ Kc * (A ^ 2 + 1) + Kk :=
        add_le_add_left
          (mul_le_mul_of_nonneg_left (add_le_add_left hJT3 1) hKc) Kk
      _ = Kk + Kc * (1 + A ^ 2) := by ring
  have hpart0 : 0 ≤ Kk + Kc * (1 + A ^ 2) := by
    exact add_nonneg hKk
      (mul_nonneg hKc (by positivity))
  have hinnerA :
      2 * (Kk + Kc * (1 + JT)) * JD ≤
        2 * (Kk + Kc * (1 + A ^ 2)) * D2 ^ 2 := by
    calc
      2 * (Kk + Kc * (1 + JT)) * JD ≤
          2 * (Kk + Kc * (1 + A ^ 2)) * JD :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpart (by norm_num)) hJD0
      _ ≤ 2 * (Kk + Kc * (1 + A ^ 2)) * D2 ^ 2 :=
        mul_le_mul_of_nonneg_left hJD2
          (mul_nonneg (by norm_num) hpart0)
  have hfactor :
      0 ≤ Cr * (Ks * (1 + R ^ 2)) :=
    mul_nonneg hCr
      (mul_nonneg hKs (by positivity))
  have hout :
      covariantJetNormSq (I := I) (M := M) g 1
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
            metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg) ≤
        (Q0 R + Q1 R * A ^ 2) * D2 ^ 2 := by
    rw [hexact]
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (raiseLast (I := I) (M := M) g gU (X - Y)) ≤
        Cr * covariantJetNormSq (I := I) (M := M) g 2
            (fullSlot3 (I := I) (M := M) g gU) *
          covariantJetNormSq (I := I) (M := M) g 1 (X - Y) :=
        hraise gU (X - Y)
      _ ≤ Cr * (Ks * (1 + R ^ 2)) *
          covariantJetNormSq (I := I) (M := M) g 1 (X - Y) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hslot2 hCr) hinner0
      _ ≤ Cr * (Ks * (1 + R ^ 2)) *
          (2 * (Kk + Kc * (1 + JT)) * JD) :=
        mul_le_mul_of_nonneg_left hinner hfactor
      _ ≤ Cr * (Ks * (1 + R ^ 2)) *
          (2 * (Kk + Kc * (1 + A ^ 2)) * D2 ^ 2) :=
        mul_le_mul_of_nonneg_left hinnerA hfactor
      _ = (Q0 R + Q1 R * A ^ 2) * D2 ^ 2 := by
        simp only [Q0, Q1]
        ring
  have hB0sq : (B0 R) ^ 2 = Q0 R := by
    simpa only [B0] using Real.sq_sqrt (hQ0 R hR)
  have hB1sq : (B1 R) ^ 2 = Q1 R := by
    simpa only [B1] using Real.sq_sqrt (hQ1 R hR)
  have ha0 : 0 ≤ B0 R * D2 :=
    mul_nonneg (Real.sqrt_nonneg _) hD2
  have hb0 : 0 ≤ B1 R * A * D2 :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA) hD2
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
          metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg) ≤
      (Q0 R + Q1 R * A ^ 2) * D2 ^ 2 := hout
    _ = (B0 R * D2) ^ 2 + (B1 R * A * D2) ^ 2 := by
      rw [add_mul, mul_pow, mul_pow, mul_pow, hB0sq, hB1sq]
    _ ≤ (B0 R * D2 + B1 R * A * D2) ^ 2 :=
      Analysis.sq_add_sq_le_sq_add_of_nonneg ha0 hb0


theorem exists_connectionSecondOrder_pairing_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g) ≤
        (B0 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_one_sub_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 hR hA hD2 hU2 hT3 hTU2
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
          ConnectionDifference.connectionDifferenceSection (I := I) gU g) =
      covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU) :=
      connSec_h1_eq (I := I) (M := M) g gT gU
    _ = covariantJetNormSq (I := I) (M := M) g 1
        (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
          metricLoweredConnectionDifference (I := I) (M := M) g gU g) := by
      congr 1
      simp only [metricLoweredConnectionDifference]
      module
    _ ≤ (B0 R * D2 + B1 R * A * D2) ^ 2 :=
      hpair gT gU g T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU
        R A D2 hR hA hD2 hU2 hT3 hTU2


theorem exists_metricCorrection_pairing_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2),
      covariantJetNormSq (I := I) (M := M) g 1
          (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
            LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤
        C *
          (covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
              covariantJetNormSq (I := I) (M := M) g 1
                (metricLoweredConnectionDifference (I := I) (M := M) g gT g) +
            covariantJetNormSq (I := I) (M := M) g 2 U *
              covariantJetNormSq (I := I) (M := M) g 1
                (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
                  metricLoweredConnectionDifference (I := I) (M := M) g gU g)) := by
  obtain ⟨C0, hC0, hmul⟩ :=
    correction_h1_mul (I := I) (M := M) hDim g
  let C : ℝ := 2 * C0
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hC0
  refine ⟨C, hC, ?_⟩
  intro gT gU T U
  let WT : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifference (I := I) (M := M) g gT g
  let WU : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifference (I := I) (M := M) g gU g
  let X : SmoothCcTensor g 0 3 :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U)
  let Y : SmoothCcTensor g 0 3 :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g U -
      LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U
  let A : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
      covariantJetNormSq (I := I) (M := M) g 1 WT
  let B : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2 U *
      covariantJetNormSq (I := I) (M := M) g 1 (WT - WU)
  have hA : 0 ≤ A := mul_nonneg
    (covariantJetNormSq_nonneg (I := I) (M := M) g (T - U))
    (covariantJetNormSq_nonneg (I := I) (M := M) g WT)
  have hB : 0 ≤ B := mul_nonneg
    (covariantJetNormSq_nonneg (I := I) (M := M) g U)
    (covariantJetNormSq_nonneg (I := I) (M := M) g (WT - WU))
  have hX :
      covariantJetNormSq (I := I) (M := M) g 1 X ≤ C0 * A := by
    simpa only [X, A, WT, mul_assoc] using hmul gT g (T - U)
  have hWcross :
      metricLoweredConnectionDifference (I := I) (M := M) g gU gT = -(WT - WU) := by
    simp only [WT, WU, metricLoweredConnectionDifference]
    module
  have hY :
      covariantJetNormSq (I := I) (M := M) g 1 Y ≤ C0 * B := by
    change covariantJetNormSq (I := I) (M := M) g 1
      (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g U -
        LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤ C0 * B
    rw [correction_cross (I := I) (M := M) g gT gU U,
      covariantJetNormSq_neg (I := I) (M := M) g 1]
    have hraw := hmul gU gT U
    rw [hWcross, covariantJetNormSq_neg (I := I) (M := M) g 1] at hraw
    simpa only [B, WT, WU, mul_assoc] using hraw
  rw [correction_tel (I := I) (M := M) g gT gU T U]
  change covariantJetNormSq (I := I) (M := M) g 1 (X + Y) ≤ C * (A + B)
  calc
    covariantJetNormSq (I := I) (M := M) g 1 (X + Y) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 1 X +
          covariantJetNormSq (I := I) (M := M) g 1 Y) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 1 X Y
    _ ≤ 2 * (C0 * A + C0 * B) :=
      mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num)
    _ = C * (A + B) := by
      simp only [C]
      ring


theorem exists_metricConnectionDifference_pairing_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g -
            metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU g) ≤
        (B0 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨W0, W1, hW0, hW1, hwp⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_one_sub_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Kw, hKw, hwlow⟩ :=
    wXi_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Cc, hCc, hcp⟩ :=
    exists_metricCorrection_pairing_h1_bound (I := I) (M := M) hDim g
  let Q0 : ℝ → ℝ := fun R =>
    2 * (2 * (W0 R) ^ 2 + Cc * (Kw + R ^ 2 * (2 * (W0 R) ^ 2)))
  let Q1 : ℝ → ℝ := fun R =>
    2 * (2 * (W1 R) ^ 2 + Cc * (Kw + R ^ 2 * (2 * (W1 R) ^ 2)))
  have hQ0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q0 R := by
    intro R hR
    have : 0 ≤ Cc * (Kw + R ^ 2 * (2 * (W0 R) ^ 2)) :=
      mul_nonneg hCc (by positivity)
    positivity
  have hQ1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q1 R := by
    intro R hR
    have : 0 ≤ Cc * (Kw + R ^ 2 * (2 * (W1 R) ^ 2)) :=
      mul_nonneg hCc (by positivity)
    positivity
  refine ⟨fun R => Real.sqrt (Q0 R), fun R => Real.sqrt (Q1 R),
    fun R hR => Real.sqrt_nonneg _, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 hR hA hD2 hU2 hT3 hTU2
  have hwd : covariantJetNormSq (I := I) (M := M) g 1
      (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
        metricLoweredConnectionDifference (I := I) (M := M) g gU g) ≤
      (W0 R * D2 + W1 R * A * D2) ^ 2 :=
    hwp gT gU g T U hT hU hTtie hUtie
      hδT_le hδT0 hδT hδU_le hδU0 hδU R A D2 hR hA hD2 hU2 hT3 hTU2
  have hws : covariantJetNormSq (I := I) (M := M) g 1
      (metricLoweredConnectionDifference (I := I) (M := M) g gT g) ≤ Kw * (1 + A ^ 2) := by
    have h2 := hwlow gT T hT hTtie hδT_le hδT0 hδT
    have hmono : covariantJetNormSq (I := I) (M := M) g 1
        (metricLoweredConnectionDifference (I := I) (M := M) g gT g) ≤
        covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) :=
      covariantJetNormSq_mono (I := I) (M := M) g (by norm_num) _
    refine hmono.trans (h2.trans ?_)
    have : 1 + covariantJetNormSq (I := I) (M := M) g 3 T ≤ 1 + A ^ 2 := by
      linarith [hT3]
    exact mul_le_mul_of_nonneg_left this hKw
  have hcd : covariantJetNormSq (I := I) (M := M) g 1
      (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
        LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤
      Cc * (D2 ^ 2 * (Kw * (1 + A ^ 2)) +
        R ^ 2 * (W0 R * D2 + W1 R * A * D2) ^ 2) := by
    refine (hcp gT gU T U).trans
      (mul_le_mul_of_nonneg_left ?_ hCc)
    have hx : covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
        covariantJetNormSq (I := I) (M := M) g 1
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) ≤
        D2 ^ 2 * (Kw * (1 + A ^ 2)) :=
      mul_le_mul hTU2 hws
        (covariantJetNormSq_nonneg (I := I) (M := M) g _) (sq_nonneg _)
    have hy : covariantJetNormSq (I := I) (M := M) g 2 U *
        covariantJetNormSq (I := I) (M := M) g 1
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
            metricLoweredConnectionDifference (I := I) (M := M) g gU g) ≤
        R ^ 2 * (W0 R * D2 + W1 R * A * D2) ^ 2 :=
      mul_le_mul hU2 hwd
        (covariantJetNormSq_nonneg (I := I) (M := M) g _) (sq_nonneg _)
    linarith
  have hsub := mcd_sub_eq (I := I) (M := M) g gT gU T U hTtie hUtie
  rw [hsub]
  have hadd := covariantJetNormSq_add_le (I := I) (M := M) g 1
    (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
      metricLoweredConnectionDifference (I := I) (M := M) g gU g)
    (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
      LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U)
  have hcross : (W0 R * D2 + W1 R * A * D2) ^ 2 ≤
      2 * (W0 R) ^ 2 * D2 ^ 2 + 2 * (W1 R) ^ 2 * (A ^ 2 * D2 ^ 2) := by
    calc
      (W0 R * D2 + W1 R * A * D2) ^ 2 ≤
          2 * (W0 R * D2) ^ 2 + 2 * (W1 R * A * D2) ^ 2 :=
        Tensor.NormEstimates.Gradient.sq_add_le_two_mul_sq_add_sq _ _
      _ = 2 * (W0 R) ^ 2 * D2 ^ 2 +
          2 * (W1 R) ^ 2 * (A ^ 2 * D2 ^ 2) := by ring
  have hs0 : Real.sqrt (Q0 R) ^ 2 = Q0 R :=
    Real.sq_sqrt (hQ0 R hR)
  have hs1 : Real.sqrt (Q1 R) ^ 2 = Q1 R :=
    Real.sq_sqrt (hQ1 R hR)
  have hrhs : (Real.sqrt (Q0 R) * D2 + Real.sqrt (Q1 R) * (A * D2)) ^ 2 =
      Q0 R * D2 ^ 2 + Q1 R * (A ^ 2 * D2 ^ 2) +
        2 * (Real.sqrt (Q0 R) * Real.sqrt (Q1 R)) * (A * D2 ^ 2) := by
    have : (Real.sqrt (Q0 R) * D2 + Real.sqrt (Q1 R) * (A * D2)) ^ 2 =
        Real.sqrt (Q0 R) ^ 2 * D2 ^ 2 +
          Real.sqrt (Q1 R) ^ 2 * (A ^ 2 * D2 ^ 2) +
          2 * (Real.sqrt (Q0 R) * Real.sqrt (Q1 R)) * (A * D2 ^ 2) := by
      ring
    rw [this, hs0, hs1]
  have hcross0 : 0 ≤
      2 * (Real.sqrt (Q0 R) * Real.sqrt (Q1 R)) * (A * D2 ^ 2) := by
    have h1 : 0 ≤ Real.sqrt (Q0 R) * Real.sqrt (Q1 R) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ A * D2 ^ 2 := mul_nonneg hA (sq_nonneg _)
    positivity
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        ((metricLoweredConnectionDifference (I := I) (M := M) g gT g -
            metricLoweredConnectionDifference (I := I) (M := M) g gU g) +
          (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
            LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U)) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g 1
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
            metricLoweredConnectionDifference (I := I) (M := M) g gU g) +
        covariantJetNormSq (I := I) (M := M) g 1
          (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
            LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U)) := hadd
    _ ≤ 2 * ((W0 R * D2 + W1 R * A * D2) ^ 2 +
        Cc * (D2 ^ 2 * (Kw * (1 + A ^ 2)) +
          R ^ 2 * (W0 R * D2 + W1 R * A * D2) ^ 2)) := by
      linarith [hwd, hcd]
    _ ≤ Q0 R * D2 ^ 2 + Q1 R * (A ^ 2 * D2 ^ 2) := by
      have hexp : Cc * (D2 ^ 2 * (Kw * (1 + A ^ 2)) +
          R ^ 2 * (W0 R * D2 + W1 R * A * D2) ^ 2) ≤
          Cc * (D2 ^ 2 * (Kw * (1 + A ^ 2)) +
            R ^ 2 * (2 * (W0 R) ^ 2 * D2 ^ 2 +
              2 * (W1 R) ^ 2 * (A ^ 2 * D2 ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hCc
        exact add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left hcross (sq_nonneg R))
      calc
        2 * ((W0 R * D2 + W1 R * A * D2) ^ 2 +
            Cc * (D2 ^ 2 * (Kw * (1 + A ^ 2)) +
              R ^ 2 * (W0 R * D2 + W1 R * A * D2) ^ 2)) ≤
          2 * ((2 * (W0 R) ^ 2 * D2 ^ 2 +
              2 * (W1 R) ^ 2 * (A ^ 2 * D2 ^ 2)) +
            Cc * (D2 ^ 2 * (Kw * (1 + A ^ 2)) +
              R ^ 2 * (2 * (W0 R) ^ 2 * D2 ^ 2 +
                2 * (W1 R) ^ 2 * (A ^ 2 * D2 ^ 2)))) :=
          mul_le_mul_of_nonneg_left (add_le_add hcross hexp) (by norm_num)
        _ = Q0 R * D2 ^ 2 + Q1 R * (A ^ 2 * D2 ^ 2) := by
          simp only [Q0, Q1]
          ring
    _ ≤ (Real.sqrt (Q0 R) * D2 + Real.sqrt (Q1 R) * (A * D2)) ^ 2 := by
      rw [hrhs]
      linarith [hcross0]
    _ = (Real.sqrt (Q0 R) * D2 + Real.sqrt (Q1 R) * A * D2) ^ 2 := by
      ring


theorem exists_fullSlot_deTurckLie_pairing_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gT) -
            Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gU)) ≤
        (B0 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨K, hK, hfull⟩ :=
    fullSlot1_h2 (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Cm, hCm, happ⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_covariantJetNormSq_one_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  let fr : ℝ := Module.finrank ℝ E
  have hfr : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  let Z : ℝ := Cm ^ 2 * K ^ 2 * fr
  have hZ : 0 ≤ Z :=
    mul_nonneg (mul_nonneg (sq_nonneg Cm) (sq_nonneg K)) hfr
  let Q : ℝ → ℝ := fun R => 2 * Z * (1 + R ^ 2)
  let B : ℝ → ℝ := fun R => Real.sqrt (Q R)
  have hQ : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q R := by
    intro R hR
    exact mul_nonneg (mul_nonneg (by norm_num) hZ) (by positivity)
  refine ⟨B, B, fun R hR => Real.sqrt_nonneg _,
    fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 hR hA hD2 hU2 hT3 hTU2
  have hsymm : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g (T - U) = T - U := by
    rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_sub, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g T hT,
      DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g U hU]
  have hdiff :
      metricComparisonEndomorphismField (I := I) (M := M) g gT -
          metricComparisonEndomorphismField (I := I) (M := M) g gU =
        metricComparisonDifferenceEndomorphismField (I := I) g gT -
          metricComparisonDifferenceEndomorphismField (I := I) g gU := by
    apply ContMDiffSection.ext
    intro x
    rw [ContMDiffSection.coe_sub, Pi.sub_apply,
      ContMDiffSection.coe_sub, Pi.sub_apply]
    apply ContinuousLinearMap.ext
    intro v
    rw [sub_apply, sub_apply,
      metricComparisonEndomorphismField_apply, metricComparisonEndomorphismField_apply,
      show metricComparisonDifferenceEndomorphismField (I := I) g gT x =
        DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g gT x from rfl,
      show metricComparisonDifferenceEndomorphismField (I := I) g gU x =
        DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g gU x from rfl,
      metricComparisonEndomorphism_eq_diff_add_id (I := I) g gT x v,
      metricComparisonEndomorphism_eq_diff_add_id (I := I) g gU x v]
    abel
  have hslot :
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gT) -
          Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gU) =
        inverseMetricDifferenceSlotCoefficient (I := I) g gT -
          inverseMetricDifferenceSlotCoefficient (I := I) g gU := by
    rw [Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gT,
      Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gU,
      ← EndomorphismInsertion.slotInsertEndoCc_sub, ← EndomorphismInsertion.slotInsertEndoCc_sub, hdiff]
  have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ A ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) (m := 2) (n := 3) g
      (by norm_num) T).trans hT3
  have hbdU : covariantJetNormSq (I := I) (M := M) g 2
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g gU)) ≤
      K * (1 + R ^ 2) :=
    (hfull gU U hU hUtie hδU_le hδU0 hδU).trans
      (mul_le_mul_of_nonneg_left (by linarith) hK)
  have hbdT2 : covariantJetNormSq (I := I) (M := M) g 2
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g gT)) ≤
      K * (1 + A ^ 2) :=
    (hfull gT T hT hTtie hδT_le hδT0 hδT).trans
      (mul_le_mul_of_nonneg_left (by linarith) hK)
  have hbdT1 : covariantJetNormSq (I := I) (M := M) g 1
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g gT)) ≤
      K * (1 + A ^ 2) :=
    (covariantJetNormSq_mono (I := I) (M := M) (m := 1) (n := 2) g
      (by norm_num) _).trans hbdT2
  have hbdP : covariantJetNormSq (I := I) (M := M) g 2
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
        (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U))) ≤
      fr * D2 ^ 2 := by
    have h1 := endo_slot_h2 (I := I) (M := M) g 1
      (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U))
    have h2 : covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
          (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U))) =
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
      rw [show Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
          (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U)) =
          perturb0 (I := I) (M := M) g (T - U) from rfl]
      exact perturb_h2_eq (I := I) (M := M) g (T - U) hsymm
    rw [h2] at h1
    refine h1.trans ?_
    simp only [fr, pow_one]
    exact mul_le_mul_of_nonneg_left hTU2 (Nat.cast_nonneg _)
  have harith : ∀ a b c y w : ℝ,
      w ≤ Cm * a * y → y ≤ Cm * b * c →
      a ≤ K * (1 + R ^ 2) → b ≤ fr * D2 ^ 2 →
      c ≤ K * (1 + A ^ 2) →
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ y →
      w ≤ Z * ((1 + R ^ 2) * ((1 + A ^ 2) * D2 ^ 2)) := by
    intro a b c y w hw hyb haR hbD hcA ha hb hc hy
    have hA1 : Cm * a ≤ Cm * (K * (1 + R ^ 2)) :=
      mul_le_mul_of_nonneg_left haR hCm
    have hB1 : Cm * b * c ≤
        Cm * (fr * D2 ^ 2) * (K * (1 + A ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hbD hCm) hcA hc
        (mul_nonneg hCm (mul_nonneg hfr (sq_nonneg D2)))
    have hy' : y ≤ Cm * (fr * D2 ^ 2) * (K * (1 + A ^ 2)) :=
      hyb.trans hB1
    have hprod : Cm * a * y ≤
        Cm * (K * (1 + R ^ 2)) *
          (Cm * (fr * D2 ^ 2) * (K * (1 + A ^ 2))) :=
      mul_le_mul hA1 hy' hy
        (mul_nonneg hCm (mul_nonneg hK (by positivity)))
    refine hw.trans (hprod.trans (le_of_eq ?_))
    simp only [Z]
    ring
  have hinner := happ
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
      (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U)))
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gT))
  have houter := happ
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gU))
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
        (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U)))
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g gT)))
  rw [hslot,
    inverseMetricDifferenceSlotCoefficient_sub_eq_neg_comp (I := I) (M := M) g gT gU T U hTtie hUtie,
    covariantJetNormSq_neg]
  refine (harith _ _ _ _ _ houter hinner hbdU hbdP hbdT1
    (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
    (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
    (covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _)
    (covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _)).trans ?_
  have hBsq : (B R) ^ 2 = Q R := by
    simpa only [B] using Real.sq_sqrt (hQ R hR)
  have hexp : (B R * D2 + B R * A * D2) ^ 2 =
      Q R * (D2 ^ 2 * (1 + A) ^ 2) := by
    have h : (B R * D2 + B R * A * D2) ^ 2 =
        (B R) ^ 2 * (D2 ^ 2 * (1 + A) ^ 2) := by ring
    rw [h, hBsq]
  rw [hexp]
  have hA2 : 1 + A ^ 2 ≤ (1 + A) ^ 2 := by
    simpa only [one_pow] using Analysis.sq_add_sq_le_sq_add_of_nonneg zero_le_one hA
  have hstep : Z * ((1 + R ^ 2) * ((1 + A ^ 2) * D2 ^ 2)) ≤
      Z * ((1 + R ^ 2) * ((1 + A) ^ 2 * D2 ^ 2)) := by
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hA2 (sq_nonneg D2))
        (by positivity)) hZ
  have hnn : 0 ≤ Z * ((1 + R ^ 2) * ((1 + A) ^ 2 * D2 ^ 2)) :=
    mul_nonneg hZ (mul_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  refine hstep.trans ?_
  simp only [Q]
  calc
    Z * ((1 + R ^ 2) * ((1 + A) ^ 2 * D2 ^ 2)) ≤
        Z * ((1 + R ^ 2) * ((1 + A) ^ 2 * D2 ^ 2)) +
          Z * ((1 + R ^ 2) * ((1 + A) ^ 2 * D2 ^ 2)) := by
      exact le_add_of_nonneg_right hnn
    _ = 2 * Z * (1 + R ^ 2) * (D2 ^ 2 * (1 + A) ^ 2) := by ring



omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
theorem connectionSecondOrder_covariantJetNormSq_two_bound
    (g gm : SmoothRiemannianMetric I M) :
    covariantJetNormSq (I := I) (M := M) g 2
        (ConnectionDifference.connectionDifferenceSection (I := I) gm g) =
      covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifference (I := I) (M := M) g gm g) := by
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ConnectionDifference.connectionDifferenceSection (I := I) gm g) =
      covariantJetNormSq (I := I) (M := M) g 2
        (ConnectionDifference.connectionDifferenceSection (I := I) gm g -
          ConnectionDifference.connectionDifferenceSection (I := I) g g) := by
            rw [ConnectionDifference.connectionDifferenceSection_self (I := I) (M := M) g, sub_zero]
    _ = covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gm -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g g) :=
      connSec_h2_eq (I := I) (M := M) g gm g
    _ = covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifference (I := I) (M := M) g gm g) := rfl


private theorem correction_pair_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2),
      covariantJetNormSq (I := I) (M := M) g 2
          (LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
            LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤
        C *
          (covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
              covariantJetNormSq (I := I) (M := M) g 2
                (metricLoweredConnectionDifference (I := I) (M := M) g gT g) +
            covariantJetNormSq (I := I) (M := M) g 2 U *
              covariantJetNormSq (I := I) (M := M) g 2
                (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
                  metricLoweredConnectionDifference (I := I) (M := M) g gU g)) := by
  obtain ⟨C0, hC0, hmul⟩ :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection_sobolev_two_mul_bound (I := I) (M := M) hDim g
  obtain ⟨C1, hC1, hmove⟩ :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection_metric_difference_sobolev_two_bound (I := I) (M := M) hDim g
  let C : ℝ := 2 * max C0 C1
  have hCmax : 0 ≤ max C0 C1 := hC0.trans (le_max_left C0 C1)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hCmax
  refine ⟨C, hC, ?_⟩
  intro gT gU T U
  let X : SmoothCcTensor g 0 3 :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U)
  let Y : SmoothCcTensor g 0 3 :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g U -
      LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U
  let A : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
      covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifference (I := I) (M := M) g gT g)
  let B : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2 U *
      covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
          metricLoweredConnectionDifference (I := I) (M := M) g gU g)
  have hA : 0 ≤ A := mul_nonneg
    (covariantJetNormSq_nonneg (I := I) (M := M) g (T - U))
    (covariantJetNormSq_nonneg (I := I) (M := M) g
      (metricLoweredConnectionDifference (I := I) (M := M) g gT g))
  have hB : 0 ≤ B := mul_nonneg
    (covariantJetNormSq_nonneg (I := I) (M := M) g U)
    (covariantJetNormSq_nonneg (I := I) (M := M) g
      (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
        metricLoweredConnectionDifference (I := I) (M := M) g gU g))
  have hX :
      covariantJetNormSq (I := I) (M := M) g 2 X ≤ C0 * A := by
    simpa only [covariantJetNormSq, Nat.reduceAdd, X, A, mul_assoc] using
      hmul gT g (T - U)
  have hY :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤ C1 * B := by
    simpa only [covariantJetNormSq, Nat.reduceAdd, Y, B, mul_assoc] using
      hmove gT gU g U
  rw [correction_tel (I := I) (M := M) g gT gU T U]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (X + Y) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 X +
          covariantJetNormSq (I := I) (M := M) g 2 Y) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 X Y
    _ ≤ 2 * (C0 * A + C1 * B) :=
      mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num)
    _ ≤ 2 * (max C0 C1 * A + max C0 C1 * B) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left C0 C1) hA)
          (mul_le_mul_of_nonneg_right (le_max_right C0 C1) hB))
        (by norm_num)
    _ = (2 * max C0 C1) * (A + B) := by ring
    _ = C * (A + B) := rfl


private theorem one_add_sq_mul_sq_le_add_mul_sq
    {A D : ℝ} (hA : 0 ≤ A) :
    (1 + A ^ 2) * D ^ 2 ≤ (D + A * D) ^ 2 := by
  calc
    (1 + A ^ 2) * D ^ 2 ≤ (1 + A) ^ 2 * D ^ 2 :=
      mul_le_mul_of_nonneg_right
        (by simpa only [one_pow] using
          Analysis.sq_add_sq_le_sq_add_of_nonneg zero_le_one hA) (sq_nonneg D)
    _ = (D + A * D) ^ 2 := by ring


omit [I.Boundaryless] in
private theorem insert_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 1 2) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 S))
          connectionDifferenceContractionInputCycleZeroTwoOne) ≤
      9 * covariantJetNormSq (I := I) (M := M) g 2 S := by
  classical
  have hper : ∀ i : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 i
          (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 S))
            connectionDifferenceContractionInputCycleZeroTwoOne)‖ ≤
        3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 i S‖ := by
    intro i
    rw [Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M),
      Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq (I := I) (M := M)]
    calc
      _ ≤ Real.sqrt (Module.finrank ℝ E) *
          ‖CovariantGradient.iteratedCovGrad (I := I) g 2 3 i
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 S)‖ :=
        slotExt_norm_le (I := I) (M := M) g 2 3 i _
      _ ≤ Real.sqrt (Module.finrank ℝ E) *
          (Real.sqrt (Module.finrank ℝ E) *
            ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 i S‖) :=
        mul_le_mul_of_nonneg_left
          (slotExt_norm_le (I := I) (M := M) g 1 2 i S)
          (Real.sqrt_nonneg _)
      _ = 3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 i S‖ := by
        rw [hDim]
        have hs : Real.sqrt (3 : ℝ) ^ 2 = 3 :=
          Real.sq_sqrt (by norm_num)
        calc
          Real.sqrt (3 : ℝ) *
              (Real.sqrt (3 : ℝ) *
                ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 i S‖) =
              Real.sqrt (3 : ℝ) ^ 2 *
                ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 i S‖ := by ring
          _ = 3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 i S‖ := by rw [hs]
  have hsq : ∀ i : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 i
          (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 S))
            connectionDifferenceContractionInputCycleZeroTwoOne)‖ ^ 2 ≤
        9 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 i S‖ ^ 2 := by
    intro i
    have h := pow_le_pow_left₀ (norm_nonneg _) (hper i) 2
    nlinarith
  unfold covariantJetNormSq
  calc
    (∑ i ∈ Finset.range (2 + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 i
          (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 S))
            connectionDifferenceContractionInputCycleZeroTwoOne)‖ ^ 2) ≤
      ∑ i ∈ Finset.range (2 + 1),
        9 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 i S‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hsq i
    _ = 9 * (∑ i ∈ Finset.range (2 + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 i S‖ ^ 2) := by
      rw [Finset.mul_sum]


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem connIns_sub_eq
    (g gT gU : SmoothRiemannianMetric I M) :
    connectionDifferenceContravariantInsertionField (I := I) g gT -
        connectionDifferenceContravariantInsertionField (I := I) g gU =
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2
            (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
              ConnectionDifference.connectionDifferenceSection (I := I) gU g)))
        connectionDifferenceContractionInputCycleZeroTwoOne := by
  rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
      (I := I) (M := M) g gT,
    connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
      (I := I) (M := M) g gU,
    ← reindex_sub_c1 (I := I) (M := M) g,
    ← OperatorField.Basic.Spectral.slotExtend_sub, ← OperatorField.Basic.Spectral.slotExtend_sub]
  rw [show RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation = connectionDifferenceContractionInputCycleZeroTwoOne from rfl]


noncomputable def kerOfIns
    (g : SmoothRiemannianMetric I M)
    (Q : SmoothCcTensor g 3 4) : SmoothCcTensor g 3 4 :=
  -(Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
          (permCoeff (I := I) (M := M) g kernelOutputSlotCycleOneThreeTwo) Q) kernelInputSlotSwapZeroOne
    + Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
          (permCoeff (I := I) (M := M) g kernelOutputSlotSwapOneTwo) Q) kernelInputSlotCycleZeroOneTwo
    + OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
        (permCoeff (I := I) (M := M) g RicciLinearization.ConnectionDifference.permutationFinFourSwapBlocks) Q
    + Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
          (permCoeff (I := I) (M := M) g RicciLinearization.ConnectionDifference.permutationFinFourCycleZeroOneThreeTwo) Q) kernelInputSlotSwapZeroOne
    + Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
          (permCoeff (I := I) (M := M) g RicciLinearization.ConnectionDifference.permutationFinFourCycleZeroOneTwo) Q) kernelInputSlotCycleZeroOneTwo)


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricciKer_eq
    (g gm : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gm =
      kerOfIns (I := I) (M := M) g
        (connectionDifferenceContravariantInsertionField (I := I) g gm) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rfl


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
theorem kerOfIns_sub
    (g : SmoothRiemannianMetric I M)
    (A B : SmoothCcTensor g 3 4) :
    kerOfIns (I := I) (M := M) g (A - B) =
      kerOfIns (I := I) (M := M) g A -
        kerOfIns (I := I) (M := M) g B := by
  simp only [kerOfIns, OperatorField.ccOperatorFieldComp_sub_right,
    reindex_sub_c1 (I := I) (M := M)]
  module


omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem outPerm_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (Q : SmoothCcTensor g 3 4)
    (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
            (permCoeff (I := I) (M := M) g σ) Q)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 3 4 q Q).toSection x) := by
  refine DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
    (I := I) (M := M) g 3 4 σ Q
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
      (permCoeff (I := I) (M := M) g σ) Q)
    (fun y d => ?_) q x
  have hy :
      (show Tensor0SSpace 3 I y →L[ℝ] Tensor0SSpace 4 I y from
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
          (permCoeff (I := I) (M := M) g σ) Q).toSection y) d =
        RicciLinearization.ConnectionDifference.slotPermCLM (I := I) σ y
          ((show Tensor0SSpace 3 I y →L[ℝ] Tensor0SSpace 4 I y from
            Q.toSection y) d) := rfl
  rw [hy, RicciLinearization.ConnectionDifference.slotPermCLM_apply, Tensor0SSpace.toModel_ofModel]


omit [I.Boundaryless] in
private theorem outPerm_norm
    (g : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (Q : SmoothCcTensor g 3 4)
    (q : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
          (permCoeff (I := I) (M := M) g σ) Q)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 q Q‖ := by
  refine DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x =>
      outPerm_riemannianFiberNormSq (I := I) (M := M) g σ Q q x)


omit [I.Boundaryless] in
private theorem fullPerm_norm
    (g : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    (Q : SmoothCcTensor g 3 4) (q : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
        (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
            (permCoeff (I := I) (M := M) g σ) Q) ρ)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 q Q‖ := by
  calc
    _ = ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
          (permCoeff (I := I) (M := M) g σ) Q)‖ := by
      rw [Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M),
        Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq (I := I) (M := M)]
    _ = _ := outPerm_norm (I := I) (M := M) g σ Q q


omit [I.Boundaryless] in
private theorem kerOfIns_h2
    (g : SmoothRiemannianMetric I M)
    (Q : SmoothCcTensor g 3 4) :
    covariantJetNormSq (I := I) (M := M) g 2
        (kerOfIns (I := I) (M := M) g Q) ≤
      25 * covariantJetNormSq (I := I) (M := M) g 2 Q := by
  classical
  have hper : ∀ i : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 i
          (kerOfIns (I := I) (M := M) g Q)‖ ≤
        5 * ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 i Q‖ := by
    intro i
    simp only [kerOfIns, iteratedCovGrad_neg, norm_neg,
      iteratedCovGrad_add]
    exact norm_add_five_le_of_norm_eq
      (fullPerm_norm (I := I) (M := M) g kernelOutputSlotCycleOneThreeTwo kernelInputSlotSwapZeroOne Q i)
      (fullPerm_norm (I := I) (M := M) g kernelOutputSlotSwapOneTwo kernelInputSlotCycleZeroOneTwo Q i)
      (outPerm_norm (I := I) (M := M) g RicciLinearization.ConnectionDifference.permutationFinFourSwapBlocks Q i)
      (fullPerm_norm (I := I) (M := M) g RicciLinearization.ConnectionDifference.permutationFinFourCycleZeroOneThreeTwo kernelInputSlotSwapZeroOne Q i)
      (fullPerm_norm (I := I) (M := M) g RicciLinearization.ConnectionDifference.permutationFinFourCycleZeroOneTwo kernelInputSlotCycleZeroOneTwo Q i)
  have hsq : ∀ i : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 i
          (kerOfIns (I := I) (M := M) g Q)‖ ^ 2 ≤
        25 * ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 i Q‖ ^ 2 := by
    intro i
    have h := pow_le_pow_left₀ (norm_nonneg _) (hper i) 2
    nlinarith
  unfold covariantJetNormSq
  calc
    (∑ i ∈ Finset.range (2 + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 i
          (kerOfIns (I := I) (M := M) g Q)‖ ^ 2) ≤
      ∑ i ∈ Finset.range (2 + 1),
        25 * ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 i Q‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hsq i
    _ = 25 * (∑ i ∈ Finset.range (2 + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 i Q‖ ^ 2) := by
      rw [Finset.mul_sum]


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem ricciKer_sub_eq
    (g gT gU : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gT -
        linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gU =
      kerOfIns (I := I) (M := M) g
        (connectionDifferenceContravariantInsertionField (I := I) g gT -
          connectionDifferenceContravariantInsertionField (I := I) g gU) := by
  rw [ricciKer_eq (I := I) (M := M) g gT,
    ricciKer_eq (I := I) (M := M) g gU,
    ← kerOfIns_sub (I := I) (M := M) g]


theorem exists_metricLoweredConnectionDifference_covariantJetNormSq_two_sub_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU g_bg : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
            metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨Cr, hCr, hraise⟩ :=
    raiseLast_h2 (I := I) (M := M) hDim g
  obtain ⟨Ks, hKs, hslot⟩ :=
    full_slot_h2 (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Kk, hKk, hkappa⟩ :=
    kappa_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨Cc, hCc, hcorr⟩ :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection_sobolev_two_mul_bound (I := I) (M := M) hDim g
  obtain ⟨Kw, hKw, hwXi⟩ :=
    wXi_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  let Q0 : ℝ → ℝ := fun R =>
    2 * Cr * Ks * (1 + R ^ 2) * Kk
  let Q1 : ℝ → ℝ := fun R =>
    2 * Cr * Ks * (1 + R ^ 2) * (Cc * Kw)
  let B0 : ℝ → ℝ := fun R => Real.sqrt (Q0 R)
  let B1 : ℝ → ℝ := fun R => Real.sqrt (Q1 R)
  have hQ0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q0 R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hCr) hKs)
          (by positivity))
      hKk
  have hQ1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q1 R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hCr) hKs)
          (by positivity))
      (mul_nonneg hCc hKw)
  refine ⟨B0, B1, fun R _ => Real.sqrt_nonneg _,
    fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro gT gU g_bg T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  let X : SmoothCcTensor g 0 3 :=
    DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
      DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g
  let Y : SmoothCcTensor g 0 3 :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g (T - U)
  have hbg :
      metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
          metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg =
        Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU := by
    simp only [metricLoweredConnectionDifference]
    module
  have hexact :
      metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
          metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg =
        raiseLast (I := I) (M := M) g gU (X - Y) := by
    rw [hbg]
    exact (moving_correction (I := I) (M := M) g gT gU T U
      hTtie hUtie).symm
  have hX :
      covariantJetNormSq (I := I) (M := M) g 2 X ≤ Kk * D3 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 X ≤
          Kk * covariantJetNormSq (I := I) (M := M) g 3 (T - U) := by
        simpa only [X] using
          hkappa gT gU T U hT hU hTtie hUtie
      _ ≤ Kk * D3 ^ 2 :=
        mul_le_mul_of_nonneg_left hTU3 hKk
  have hW :
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) ≤
        Kw * (1 + A ^ 2) := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) ≤
        Kw * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) :=
          hwXi gT T hT hTtie hδT_le hδT0 hδT
      _ ≤ Kw * (1 + A ^ 2) :=
        mul_le_mul_of_nonneg_left
          (by linarith) hKw
  have hY :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
        Cc * Kw * (D2 ^ 2 + A ^ 2 * D2 ^ 2) := by
    have hraw :
        covariantJetNormSq (I := I) (M := M) g 2 Y ≤
          Cc * covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
            covariantJetNormSq (I := I) (M := M) g 2
              (metricLoweredConnectionDifference (I := I) (M := M) g gT g) := by
      simpa only [Y, covariantJetNormSq, Nat.reduceAdd] using
        hcorr gT g (T - U)
    have hleft :
        Cc * covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤
          Cc * D2 ^ 2 :=
      mul_le_mul_of_nonneg_left hTU2 hCc
    have hW0 :
        0 ≤ covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) :=
      covariantJetNormSq_nonneg (I := I) (M := M) g _
    calc
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
          Cc * covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
            covariantJetNormSq (I := I) (M := M) g 2
              (metricLoweredConnectionDifference (I := I) (M := M) g gT g) := hraw
      _ ≤ Cc * D2 ^ 2 * (Kw * (1 + A ^ 2)) :=
        mul_le_mul hleft hW hW0
          (mul_nonneg hCc (sq_nonneg D2))
      _ = Cc * Kw * (D2 ^ 2 + A ^ 2 * D2 ^ 2) := by
        ring
  have hinner :
      covariantJetNormSq (I := I) (M := M) g 2 (X - Y) ≤
        2 * (Kk * D3 ^ 2 +
          Cc * Kw * (D2 ^ 2 + A ^ 2 * D2 ^ 2)) := by
    exact (DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 X Y).trans
      (mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num))
  have hinner0 :
      0 ≤ covariantJetNormSq (I := I) (M := M) g 2 (X - Y) :=
    covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hslotR :
      covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gU) ≤
        Ks * (1 + R ^ 2) := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (fullSlot3 (I := I) (M := M) g gU) ≤
        Ks * (1 + covariantJetNormSq (I := I) (M := M) g 2 U) :=
          hslot gU U hU hUtie hδU_le hδU0 hδU
      _ ≤ Ks * (1 + R ^ 2) :=
        mul_le_mul_of_nonneg_left
          (by linarith) hKs
  have hfactor :
      0 ≤ Cr * (Ks * (1 + R ^ 2)) :=
    mul_nonneg hCr (mul_nonneg hKs (by positivity))
  have hout :
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
            metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg) ≤
        Q0 R * D3 ^ 2 + Q1 R * D2 ^ 2 +
          Q1 R * A ^ 2 * D2 ^ 2 := by
    rw [hexact]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (raiseLast (I := I) (M := M) g gU (X - Y)) ≤
        Cr * covariantJetNormSq (I := I) (M := M) g 2
            (fullSlot3 (I := I) (M := M) g gU) *
          covariantJetNormSq (I := I) (M := M) g 2 (X - Y) :=
        hraise gU (X - Y)
      _ ≤ Cr * (Ks * (1 + R ^ 2)) *
          covariantJetNormSq (I := I) (M := M) g 2 (X - Y) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hslotR hCr) hinner0
      _ ≤ Cr * (Ks * (1 + R ^ 2)) *
          (2 * (Kk * D3 ^ 2 +
            Cc * Kw * (D2 ^ 2 + A ^ 2 * D2 ^ 2))) :=
        mul_le_mul_of_nonneg_left hinner hfactor
      _ = Q0 R * D3 ^ 2 + Q1 R * D2 ^ 2 +
          Q1 R * A ^ 2 * D2 ^ 2 := by
        simp only [Q0, Q1]
        ring
  have hB0sq : (B0 R) ^ 2 = Q0 R := by
    simpa only [B0] using Real.sq_sqrt (hQ0 R hR)
  have hB1sq : (B1 R) ^ 2 = Q1 R := by
    simpa only [B1] using Real.sq_sqrt (hQ1 R hR)
  have ha0 : 0 ≤ B0 R * D3 :=
    mul_nonneg (Real.sqrt_nonneg _) hD3
  have hb0 : 0 ≤ B1 R * D2 :=
    mul_nonneg (Real.sqrt_nonneg _) hD2
  have hc0 : 0 ≤ B1 R * A * D2 :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA) hD2
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
          metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg) ≤
      Q0 R * D3 ^ 2 + Q1 R * D2 ^ 2 +
        Q1 R * A ^ 2 * D2 ^ 2 := hout
    _ = (B0 R * D3) ^ 2 + (B1 R * D2) ^ 2 +
        (B1 R * A * D2) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hB0sq, hB1sq]
    _ ≤ (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
      calc
        (B0 R * D3) ^ 2 + (B1 R * D2) ^ 2 +
            (B1 R * A * D2) ^ 2 ≤
          (B0 R * D3 + B1 R * D2) ^ 2 +
            (B1 R * A * D2) ^ 2 :=
          add_le_add (Analysis.sq_add_sq_le_sq_add_of_nonneg ha0 hb0) (le_refl _)
        _ ≤ (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 :=
          Analysis.sq_add_sq_le_sq_add_of_nonneg (add_nonneg ha0 hb0) hc0


theorem exists_connectionSecondOrder_difference_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_two_sub_tame_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
          ConnectionDifference.connectionDifferenceSection (I := I) gU g) =
      covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU) :=
      connSec_h2_eq (I := I) (M := M) g gT gU
    _ = covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
          metricLoweredConnectionDifference (I := I) (M := M) g gU g) := by
      congr 1
      simp only [metricLoweredConnectionDifference]
      module
    _ ≤ (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 :=
      hpair gT gU g T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3


theorem exists_connectionInsertion_difference_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContravariantInsertionField (I := I) g gT -
            connectionDifferenceContravariantInsertionField (I := I) g gU) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨C0, C1, hC0, hC1, hpair⟩ :=
    exists_connectionSecondOrder_difference_tame_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  let B0 : ℝ → ℝ := fun R => 3 * C0 R
  let B1 : ℝ → ℝ := fun R => 3 * C1 R
  refine ⟨B0, B1, fun R hR => mul_nonneg (by norm_num) (hC0 R hR),
    fun R hR => mul_nonneg (by norm_num) (hC1 R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  let X : ℝ := C0 R * D3 + C1 R * D2 + C1 R * A * D2
  have hX :
      covariantJetNormSq (I := I) (M := M) g 2
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g) ≤ X ^ 2 := by
    simpa only [X] using
      hpair gT gU T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have h9 : 0 ≤ (9 : ℝ) := by norm_num
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (connectionDifferenceContravariantInsertionField (I := I) g gT -
          connectionDifferenceContravariantInsertionField (I := I) g gU) =
      covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2
              (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
                ConnectionDifference.connectionDifferenceSection (I := I) gU g)))
          connectionDifferenceContractionInputCycleZeroTwoOne) := by
            rw [connIns_sub_eq (I := I) (M := M) g gT gU]
    _ ≤ 9 * covariantJetNormSq (I := I) (M := M) g 2
        (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
          ConnectionDifference.connectionDifferenceSection (I := I) gU g) :=
      insert_h2 (I := I) (M := M) hDim g _
    _ ≤ 9 * X ^ 2 := mul_le_mul_of_nonneg_left hX h9
    _ = (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
      simp only [B0, B1, X]
      ring


theorem ricciKer_sub_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gT -
            linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gU) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨C0, C1, hC0, hC1, hpair⟩ :=
    exists_connectionInsertion_difference_tame_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  let B0 : ℝ → ℝ := fun R => 5 * C0 R
  let B1 : ℝ → ℝ := fun R => 5 * C1 R
  refine ⟨B0, B1, fun R hR => mul_nonneg (by norm_num) (hC0 R hR),
    fun R hR => mul_nonneg (by norm_num) (hC1 R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  let X : ℝ := C0 R * D3 + C1 R * D2 + C1 R * A * D2
  have hX :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContravariantInsertionField (I := I) g gT -
            connectionDifferenceContravariantInsertionField (I := I) g gU) ≤ X ^ 2 := by
    simpa only [X] using
      hpair gT gU T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have h25 : 0 ≤ (25 : ℝ) := by norm_num
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gT -
          linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gU) =
      covariantJetNormSq (I := I) (M := M) g 2
        (kerOfIns (I := I) (M := M) g
          (connectionDifferenceContravariantInsertionField (I := I) g gT -
            connectionDifferenceContravariantInsertionField (I := I) g gU)) := by
              rw [ricciKer_sub_eq (I := I) (M := M) g gT gU]
    _ ≤ 25 * covariantJetNormSq (I := I) (M := M) g 2
        (connectionDifferenceContravariantInsertionField (I := I) g gT -
          connectionDifferenceContravariantInsertionField (I := I) g gU) :=
      kerOfIns_h2 (I := I) (M := M) g _
    _ ≤ 25 * X ^ 2 := mul_le_mul_of_nonneg_left hX h25
    _ = (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
      simp only [B0, B1, X]
      ring


theorem exists_metricComparisonEndomorphism_slot_one_covariantJetNormSq_two_bound
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gm)) ≤
        (B R) ^ 2 := by
  obtain ⟨K, hK, hfull⟩ :=
    fullSlot1_h2 (I := I) (M := M) g hδ₀0 hδ₀
  let Q : ℝ → ℝ := fun R => K * (1 + R ^ 2)
  let B : ℝ → ℝ := fun R => Real.sqrt (Q R)
  have hQ : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q R := by
    intro R hR
    exact mul_nonneg hK (by positivity)
  refine ⟨B, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro gm P hP htie δ hδ_le hδ0 hδ R hR hP2
  have hBsq : (B R) ^ 2 = Q R := by
    simpa only [B] using Real.sq_sqrt (hQ R hR)
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)) ≤
      K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) :=
        hfull gm P hP htie hδ_le hδ0 hδ
    _ ≤ Q R := by
      simp only [Q]
      exact mul_le_mul_of_nonneg_left (by linarith) hK
    _ = (B R) ^ 2 := hBsq.symm


theorem exists_metricConnectionDifference_pairing_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g -
            metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU g) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨W0, W1, hW0, hW1, hw⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_two_sub_tame_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Kw, hKw, hwT⟩ :=
    wXi_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Cc, hCc, hcorr⟩ :=
    correction_pair_h2 (I := I) (M := M) hDim g
  let H : ℝ := Real.sqrt Cc
  let Hw : ℝ := Real.sqrt Kw
  let B0 : ℝ → ℝ := fun R =>
    2 * (W0 R + H * R * W0 R)
  let B1 : ℝ → ℝ := fun R =>
    2 * (W1 R + H * (Hw + R * W1 R))
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hHw : 0 ≤ Hw := Real.sqrt_nonneg _
  have hHsq : H ^ 2 = Cc := by
    simpa only [H] using Real.sq_sqrt hCc
  have hHwsq : Hw ^ 2 = Kw := by
    simpa only [Hw] using Real.sq_sqrt hKw
  refine ⟨B0, B1, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg (hW0 R hR)
        (mul_nonneg (mul_nonneg hH hR) (hW0 R hR)))
  · intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg (hW1 R hR)
        (mul_nonneg hH
          (add_nonneg hHw (mul_nonneg hR (hW1 R hR)))))
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  let WD : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifference (I := I) (M := M) g gT g -
      metricLoweredConnectionDifference (I := I) (M := M) g gU g
  let CD : SmoothCcTensor g 0 3 :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
      LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U
  let X : ℝ := W0 R * D3 + W1 R * D2 + W1 R * A * D2
  let S : ℝ := Hw * (D2 + A * D2)
  let Y : ℝ := R * X
  let Z : ℝ := H * S + H * Y
  have hX : 0 ≤ X :=
    add_nonneg
      (add_nonneg (mul_nonneg (hW0 R hR) hD3)
        (mul_nonneg (hW1 R hR) hD2))
      (mul_nonneg (mul_nonneg (hW1 R hR) hA) hD2)
  have hS : 0 ≤ S :=
    mul_nonneg hHw
      (add_nonneg hD2 (mul_nonneg hA hD2))
  have hY : 0 ≤ Y := mul_nonneg hR hX
  have hZ : 0 ≤ Z :=
    add_nonneg (mul_nonneg hH hS) (mul_nonneg hH hY)
  have hWD :
      covariantJetNormSq (I := I) (M := M) g 2 WD ≤ X ^ 2 := by
    simpa only [WD, X] using
      hw gT gU g T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hWT :
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) ≤
        Kw * (1 + A ^ 2) := by
    exact (hwT gT T hT hTtie hδT_le hδT0 hδT).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hT3) hKw)
  have hfirst :
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
          covariantJetNormSq (I := I) (M := M) g 2
            (metricLoweredConnectionDifference (I := I) (M := M) g gT g) ≤
        S ^ 2 := by
    have hscalar :
        (1 + A ^ 2) * D2 ^ 2 ≤ (D2 + A * D2) ^ 2 := by
      exact one_add_sq_mul_sq_le_add_mul_sq hA
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
          covariantJetNormSq (I := I) (M := M) g 2
            (metricLoweredConnectionDifference (I := I) (M := M) g gT g) ≤
        D2 ^ 2 * (Kw * (1 + A ^ 2)) :=
          mul_le_mul hTU2 hWT
            (covariantJetNormSq_nonneg (I := I) (M := M) g
              (metricLoweredConnectionDifference (I := I) (M := M) g gT g))
            (sq_nonneg D2)
      _ = Hw ^ 2 * ((1 + A ^ 2) * D2 ^ 2) := by
        rw [hHwsq]
        ring
      _ ≤ Hw ^ 2 * (D2 + A * D2) ^ 2 :=
        mul_le_mul_of_nonneg_left hscalar (sq_nonneg Hw)
      _ = S ^ 2 := by
        simp only [S]
        ring
  have hsecond :
      covariantJetNormSq (I := I) (M := M) g 2 U *
          covariantJetNormSq (I := I) (M := M) g 2 WD ≤ Y ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 U *
          covariantJetNormSq (I := I) (M := M) g 2 WD ≤
        R ^ 2 * X ^ 2 :=
          mul_le_mul hU2 hWD
            (covariantJetNormSq_nonneg (I := I) (M := M) g WD)
            (sq_nonneg R)
      _ = Y ^ 2 := by
        simp only [Y]
        ring
  have hCD :
      covariantJetNormSq (I := I) (M := M) g 2 CD ≤ Z ^ 2 := by
    have hraw := hcorr gT gU T U
    change covariantJetNormSq (I := I) (M := M) g 2 CD ≤
      Cc * (covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
          covariantJetNormSq (I := I) (M := M) g 2
            (metricLoweredConnectionDifference (I := I) (M := M) g gT g) +
        covariantJetNormSq (I := I) (M := M) g 2 U *
          covariantJetNormSq (I := I) (M := M) g 2 WD) at hraw
    calc
      covariantJetNormSq (I := I) (M := M) g 2 CD ≤
          Cc * (covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
              covariantJetNormSq (I := I) (M := M) g 2
                (metricLoweredConnectionDifference (I := I) (M := M) g gT g) +
            covariantJetNormSq (I := I) (M := M) g 2 U *
              covariantJetNormSq (I := I) (M := M) g 2 WD) := hraw
      _ ≤ Cc * (S ^ 2 + Y ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hCc
      _ = (H * S) ^ 2 + (H * Y) ^ 2 := by
        rw [← hHsq]
        ring
      _ ≤ Z ^ 2 := by
        dsimp only [Z]
        exact Analysis.sq_add_sq_le_sq_add_of_nonneg
          (mul_nonneg hH hS) (mul_nonneg hH hY)
  rw [mcd_sub_eq (I := I) (M := M) g gT gU T U hTtie hUtie]
  change covariantJetNormSq (I := I) (M := M) g 2 (WD + CD) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (WD + CD) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 WD +
          covariantJetNormSq (I := I) (M := M) g 2 CD) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 WD CD
    _ ≤ 2 * (X ^ 2 + Z ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hWD hCD) (by norm_num)
    _ ≤ (2 * (X + Z)) ^ 2 := by
      simpa only [mul_one] using
        Analysis.two_mul_sq_add_sq_le_sq_two_mul_add_of_nonneg hX hZ zero_le_one
    _ = (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
      simp only [B0, B1, Z, S, Y, X]
      ring


theorem metric_connection_difference_coefficient_sobolev_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨Kw, hKw, hw⟩ :=
    wXi_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Cc, hCc, hmul⟩ :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection_sobolev_two_mul_bound (I := I) (M := M) hDim g
  let Q : ℝ → ℝ := fun R => 2 * Kw * (1 + Cc * R ^ 2)
  let B : ℝ → ℝ := fun R => Real.sqrt (Q R)
  have hQ : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q R := by
    intro R hR
    exact mul_nonneg (mul_nonneg (by norm_num) hKw)
      (add_nonneg (by norm_num) (mul_nonneg hCc (sq_nonneg R)))
  refine ⟨B, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro gm P hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3
  let X : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifference (I := I) (M := M) g gm g
  let Y : SmoothCcTensor g 0 3 :=
    LieCorrection.ZeroOrder.Coefficient.metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gm g P
  have hX :
      covariantJetNormSq (I := I) (M := M) g 2 X ≤
        Kw * (1 + A ^ 2) := by
    exact (hw gm P hP htie hδ_le hδ0 hδ).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP3) hKw)
  have hY :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
        Cc * R ^ 2 * (Kw * (1 + A ^ 2)) := by
    have hraw := hmul gm g P
    change covariantJetNormSq (I := I) (M := M) g 2 Y ≤
      Cc * covariantJetNormSq (I := I) (M := M) g 2 P *
        covariantJetNormSq (I := I) (M := M) g 2 X at hraw
    exact hraw.trans
      (mul_le_mul
        (mul_le_mul_of_nonneg_left hP2 hCc) hX
        (covariantJetNormSq_nonneg (I := I) (M := M) g X)
        (mul_nonneg hCc (sq_nonneg R)))
  rw [LieCorrection.ZeroOrder.Coefficient.metricConnectionDifferenceLoweredCoefficient_eq_lowered_add_correction (I := I) (M := M) g gm g P htie]
  change covariantJetNormSq (I := I) (M := M) g 2 (X + Y) ≤ _
  have hBsq : (B R) ^ 2 = Q R := by
    simpa only [B] using Real.sq_sqrt (hQ R hR)
  have hscalar : 1 + A ^ 2 ≤ (1 + A) ^ 2 := by
    simpa only [one_pow] using Analysis.sq_add_sq_le_sq_add_of_nonneg zero_le_one hA
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (X + Y) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 X +
          covariantJetNormSq (I := I) (M := M) g 2 Y) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 X Y
    _ ≤ 2 * (Kw * (1 + A ^ 2) +
        Cc * R ^ 2 * (Kw * (1 + A ^ 2))) :=
      mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num)
    _ = Q R * (1 + A ^ 2) := by
      simp only [Q]
      ring
    _ ≤ Q R * (1 + A) ^ 2 :=
      mul_le_mul_of_nonneg_left hscalar (hQ R hR)
    _ = (B R * (1 + A)) ^ 2 := by
      rw [mul_pow, hBsq]


omit [I.Boundaryless] in
theorem exists_reverseSlot_deTurckLie_pairing_h2_bound
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (hU : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g U x u v =
        ccTensorBilin (I := I) g U x v u)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2
            (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
          Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2
            (metricComparisonEndomorphismField (I := I) (M := M) gU g)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
  have hsymm :
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g (T - U) = T - U := by
    rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_sub, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g T hT,
      DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g U hU]
  rw [← EndomorphismInsertion.slotInsertEndoCc_sub,
    DifferentialGeometry.Analysis.Spectral.reverseMetricSlot_sub (I := I) (M := M) g gT gU T U hTtie hUtie]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2
          (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U))) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
            (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U))) :=
      endo_slot_h2 (I := I) (M := M) g 2
        (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U))
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
      rw [show
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
            (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U)) =
          perturb0 (I := I) (M := M) g (T - U) from rfl,
        perturb_h2_eq (I := I) (M := M) g (T - U) hsymm]


omit [I.Boundaryless] in
theorem reverse_slot_sobolev_two_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2
            (metricComparisonEndomorphismField (I := I) (M := M) gm g)) ≤
        (C * (1 + R)) ^ 2 := by
  let A0 : SmoothCcTensor g 3 3 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2
      (metricComparisonEndomorphismField (I := I) (M := M) g g)
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 2 A0
  let fr : ℝ := Module.finrank ℝ E
  let Z : ℝ := 2 * (fr ^ 2 + J0)
  let C : ℝ := Real.sqrt Z
  have hJ0 : 0 ≤ J0 :=
    covariantJetNormSq_nonneg (I := I) (M := M) g A0
  have hZ : 0 ≤ Z :=
    mul_nonneg (by norm_num)
      (add_nonneg (sq_nonneg fr) hJ0)
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro gm P hP htie R hR hP2
  have hzero :
      ∀ (x : M) (u v : TangentSpace I x),
        ccTensorBilin (I := I) g
            (0 : SmoothCcTensor g 0 2) x u v =
          ccTensorBilin (I := I) g
            (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
  have hzeroTie :
      ∀ (x : M) (u v : TangentSpace I x),
        g.inner x u v =
          g.inner x u v +
            ccTensorBilinSymm (I := I) g
              (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero,
      Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
    ring
  let A : SmoothCcTensor g 3 3 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2
      (metricComparisonEndomorphismField (I := I) (M := M) gm g)
  have hpair :
      covariantJetNormSq (I := I) (M := M) g 2 (A - A0) ≤
        fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 P := by
    simpa only [A, A0, fr, sub_zero] using
      exists_reverseSlot_deTurckLie_pairing_h2_bound (I := I) (M := M)
        g gm g P (0 : SmoothCcTensor g 0 2)
        hP hzero htie hzeroTie
  have hpairR :
      covariantJetNormSq (I := I) (M := M) g 2 (A - A0) ≤
        fr ^ 2 * R ^ 2 :=
    hpair.trans (mul_le_mul_of_nonneg_left hP2 (sq_nonneg fr))
  have hRdom : R ^ 2 ≤ (1 + R) ^ 2 := by
    nlinarith
  have hone : (1 : ℝ) ≤ (1 + R) ^ 2 := by
    nlinarith [sq_nonneg R]
  have hdom :
      2 * (fr ^ 2 * R ^ 2 + J0) ≤ Z * (1 + R) ^ 2 := by
    calc
      2 * (fr ^ 2 * R ^ 2 + J0) ≤
          2 * (fr ^ 2 * (1 + R) ^ 2 +
            J0 * (1 + R) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add
            (mul_le_mul_of_nonneg_left hRdom (sq_nonneg fr))
            (by simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hone hJ0))
          (by norm_num)
      _ = Z * (1 + R) ^ 2 := by
        simp only [Z]
        ring
  have hCsq : C ^ 2 = Z := by
    simpa only [C] using Real.sq_sqrt hZ
  have hAeq : A = (A - A0) + A0 := by module
  change covariantJetNormSq (I := I) (M := M) g 2 A ≤
    (C * (1 + R)) ^ 2
  rw [hAeq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 ((A - A0) + A0) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 (A - A0) +
          covariantJetNormSq (I := I) (M := M) g 2 A0) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 (A - A0) A0
    _ ≤ 2 * (fr ^ 2 * R ^ 2 + J0) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hpairR le_rfl) (by norm_num)
    _ ≤ Z * (1 + R) ^ 2 := hdom
    _ = (C * (1 + R)) ^ 2 := by
      rw [mul_pow, hCsq]


end DifferentialGeometry.Analysis.Sobolev

end
