module

public import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.InverseMetricDifferenceCoefficientLipschitz
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.SecondOrderCoefficientBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.MetricComparisonEndomorphismDifference
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Coefficient.L2JetBound
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.SmoothCoreIdentification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.SecondOrder
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Coefficient.DimensionBound
public import DifferentialGeometry.Geometry.Operator.Tensor.SlotPassZero
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm
public import DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.Covariant
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricSlotDifferenceFactor
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.H2
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.H2
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.InverseH2
import all DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Coefficients

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

private lemma two_sum_le_four {a b z : ℝ} (ha : a ≤ z) (hb : b ≤ z) :
    2 * (a + b) ≤ 4 * z := by
  linarith

private lemma two_sum_le_ten {a b z : ℝ} (ha : a ≤ 4 * z) (hb : b ≤ z) :
    2 * (a + b) ≤ 10 * z := by
  linarith

private lemma ten_mul_sq_le_four_mul_sq (K N : ℝ) :
    10 * (K * N) ^ 2 ≤ (4 * K * N) ^ 2 := by
  calc
    10 * (K * N) ^ 2 ≤ 16 * (K * N) ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (K * N))
    _ = (4 * K * N) ^ 2 := by ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem cc_toFun_ext
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (A B : SmoothCcTensor g r s)
    (h : A.toFun = B.toFun) :
    A = B := by
  rcases A with ⟨⟨a, ha⟩, hA⟩
  rcases B with ⟨⟨b, hb⟩, hB⟩
  have hab : a = b := by
    funext x
    apply (show Function.Injective (fun T : TensorRSSpace _ _ I _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective)
    exact congrFun h x
  subst b
  rfl

private noncomputable def fullSlot2
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 2 :=
  Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
    (metricComparisonEndomorphismField (I := I) (M := M) g gm)

private noncomputable def perturbSlot2
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 2 2 :=
  Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
    (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g T)

omit [I.Boundaryless] in
private theorem slot_jet_c2
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (A : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s A) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2 A := by
  simp only [covariantJetNormSq, Nat.reduceAdd]
  calc
    (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g (r + 1) (s + 1) j
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s A)‖ ^ 2) ≤
      ∑ j ∈ Finset.range 3, (Module.finrank ℝ E : ℝ) *
        ‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 := by
      exact Finset.sum_le_sum fun j _ =>
        slotIteratedCovGradSq (I := I) (M := M) g r s j A
    _ = (Module.finrank ℝ E : ℝ) *
        ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 := by
      rw [Finset.mul_sum]

omit [I.Boundaryless] in
private theorem slot4_jet_c2
    (g : SmoothRiemannianMetric I M)
    (A : SmoothCcTensor g 0 2) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 4 A) ≤
      (Module.finrank ℝ E : ℝ) ^ 4 *
        covariantJetNormSq (I := I) (M := M) g 2 A := by
  change covariantJetNormSq (I := I) (M := M) g 2
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 3 5
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 4
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 A)))) ≤ _
  have hfr : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  calc
    _ ≤ (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 4
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 A))) :=
      slot_jet_c2 (I := I) (M := M) g 3 5 _
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          covariantJetNormSq (I := I) (M := M) g 2
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 A))) :=
      mul_le_mul_of_nonneg_left
        (slot_jet_c2 (I := I) (M := M) g 2 4 _) hfr
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) *
            covariantJetNormSq (I := I) (M := M) g 2
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 A))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (slot_jet_c2 (I := I) (M := M) g 1 3 _) hfr) hfr
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) *
            ((Module.finrank ℝ E : ℝ) *
              covariantJetNormSq (I := I) (M := M) g 2 A))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (slot_jet_c2 (I := I) (M := M) g 0 2 A) hfr) hfr) hfr
    _ = (Module.finrank ℝ E : ℝ) ^ 4 *
        covariantJetNormSq (I := I) (M := M) g 2 A := by ring

omit [I.Boundaryless] in
private theorem rsperm_jet_c2
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (σ : Equiv.Perm (Fin s)) (A : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g r s σ A) =
      covariantJetNormSq (I := I) (M := M) g 2 A := by
  simp only [covariantJetNormSq, Nat.reduceAdd]
  apply Finset.sum_congr rfl
  intro i _
  exact rspermSq (I := I) (M := M) g σ A i

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem slot4_sub_c2
    (g : SmoothRiemannianMetric I M)
    (A B : SmoothCcTensor g 0 2) :
    Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 4 (A - B) =
      Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 4 A -
        Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 4 B := by
  change
    OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 3 5
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 4
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 (A - B)))) =
      OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 3 5
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 4
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 A))) -
        OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 3 5
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 4
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 B)))
  rw [OperatorField.Basic.Spectral.slotExtend_sub, OperatorField.Basic.Spectral.slotExtend_sub, OperatorField.Basic.Spectral.slotExtend_sub, OperatorField.Basic.Spectral.slotExtend_sub]

private noncomputable def monoExtC2
    (g : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 4))
    (S : SmoothCcTensor g 0 2) : SmoothCcTensor g 4 6 :=
  Tensor.rsDomDomCongrSection (I := I) (M := M) g 4 6
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.monoPerm σ)
    (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 4 S)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem monoExt_sub_c2
    (g : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 4))
    (S R : SmoothCcTensor g 0 2) :
    monoExtC2 (I := I) (M := M) g σ (S - R) =
      monoExtC2 (I := I) (M := M) g σ S -
        monoExtC2 (I := I) (M := M) g σ R := by
  rw [monoExtC2, slot4_sub_c2, Tensor.rsDomDomCongr_sub]
  rfl

omit [I.Boundaryless] in
private theorem monoExt_jet_c2
    (g : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 4))
    (S : SmoothCcTensor g 0 2) :
    covariantJetNormSq (I := I) (M := M) g 2
        (monoExtC2 (I := I) (M := M) g σ S) ≤
      (Module.finrank ℝ E : ℝ) ^ 4 *
        covariantJetNormSq (I := I) (M := M) g 2 S := by
  rw [monoExtC2, rsperm_jet_c2]
  exact slot4_jet_c2 (I := I) (M := M) g S

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private theorem symm_jet_c2
    (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) :
    covariantJetNormSq (I := I) (M := M) g 2
        (ccTensor02Symm (I := I) (M := M) g T) ≤
      covariantJetNormSq (I := I) (M := M) g 2 T := by
  simp only [covariantJetNormSq, Nat.reduceAdd]
  exact Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _)
      (Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.symm_iteratedCovGrad_norm (I := I) (M := M) g T i) 2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem unitModel_sub_c2
    (g : SmoothRiemannianMetric I M)
    (A B : SmoothCcTensor g 0 2) (x : M) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 (A - B) x =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 A x -
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 B x := by
  simp only [Tensor.CovGrad.UnitModel.unitModel]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem domperm_sub_c2
    (g : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 2)) (A B : SmoothCcTensor g 0 2) :
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ (A - B) =
      Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ A -
        Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ B := by
  refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel
    (I := I) (M := M) g (fun x => ?_)
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    unitModel_sub_c2 (I := I) (M := M) g A B x,
    unitModel_sub_c2 (I := I) (M := M) g
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ A)
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ B) x,
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel]
  refine ContinuousMultilinearMap.ext (fun w => ?_)
  rw [ContinuousMultilinearMap.domDomCongr_apply,
    sub_apply,
    sub_apply,
    ContinuousMultilinearMap.domDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem ccTensor02Symm_sub_c2
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) :
    ccTensor02Symm (I := I) (M := M) g (T - U) =
      ccTensor02Symm (I := I) (M := M) g T -
        ccTensor02Symm (I := I) (M := M) g U := by
  simp only [ccTensor02Symm]
  rw [domperm_sub_c2]
  module

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet3_smul_c2
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (a : ℝ) (A : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g 2 (a • A) =
      a ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 A := by
  simp only [covariantJetNormSq, Nat.reduceAdd]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs]
  rw [mul_pow, sq_abs]

omit [I.Boundaryless] in
private theorem insert1_iteratedCovGrad_le
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (i : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ)‖ ≤
      3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖ := by
  classical
  set F : M → ℝ := fun x => 3 *
    riemannianFiberNormSq (I := I) (M := M) g 1 (1 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)).toSection x)
  have hFint : MeasureTheory.Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (Analysis.Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g 1 (1 + i)
        (CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ))).const_mul _
  have hpt : ∀ x,
      riemannianFiberNormSq (I := I) (M := M) g 2 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ)).toSection x) ≤
        F x := by
    intro x
    have h := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
      (I := I) (M := M) g 1 Λ i x
    rw [hDim] at h
    norm_num at h
    simpa only [F, Nat.reduceAdd] using h
  have hsq := Analysis.Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 2 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ)) F hFint hpt
  have hint :
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g 1 (1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      Analysis.Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g 1 (1 + i)]
  rw [MeasureTheory.integral_const_mul, hint] at hsq
  refine le_of_sq_le_sq ?_
    (mul_nonneg (by norm_num) (norm_nonneg _))
  calc
    ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ)‖ ^ 2
        ≤ 3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖ ^ 2 := hsq
    _ ≤ (3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖) ^ 2 := by
      nlinarith [sq_nonneg
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖]

omit [I.Boundaryless] in
private theorem perturbSlot2_iteratedCovGrad_le
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (i : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (perturbSlot2 (I := I) (M := M) g T)‖ ≤
      3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i T‖ := by
  let Λ := SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g T
  have hslot := insert1_iteratedCovGrad_le (I := I) (M := M) hDim g i Λ
  have hbase :
      ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖ ≤
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i T‖ := by
    rw [show Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ =
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (ccTensor02Symm (I := I) (M := M) g T)) from by
      simpa only [Λ] using SymmetricEndomorphism.insert_symmRaise_eq (I := I) (M := M) g T]
    calc
      _ = ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (ccTensor02Symm (I := I) (M := M) g T))‖ := by
            simpa only [Nat.zero_add, Nat.reduceAdd] using
              DeTurckVectorField.EndomorphismInsertion.norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
                (I := I) (M := M) g 0
                (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
                  (Equiv.swap (0 : Fin 2) 1)
                  (ccTensor02Symm (I := I) (M := M) g T)) i
      _ = ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i
          (ccTensor02Symm (I := I) (M := M) g T)‖ :=
        Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.perm_iteratedCovGrad_norm (I := I) (M := M) g
          (Equiv.swap (0 : Fin 2) 1)
          (ccTensor02Symm (I := I) (M := M) g T) i
      _ ≤ _ := Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.symm_iteratedCovGrad_norm (I := I) (M := M) g T i
  exact hslot.trans
    (mul_le_mul_of_nonneg_left hbase (by norm_num))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem fullSlot2_decomp
    (g gm : SmoothRiemannianMetric I M) :
    fullSlot2 (I := I) (M := M) g gm =
      inverseMetricDifferenceSlotCoefficient (I := I) g gm +
        fullSlot2 (I := I) (M := M) g g := by
  rw [fullSlot2, metricComparisonEndomorphismField_diff_split (I := I) (M := M) g gm,
    slotInsertEndoCc_add_local,
    Analysis.Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gm]
  rfl


omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet3_sub_c2
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (A B : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g 2 (A - B) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g 2 A +
        covariantJetNormSq (I := I) (M := M) g 2 B) := by
  have h := covariantJetNormSq_add_le (I := I) (M := M) g 2 A (-B)
  simpa only [covariantJetNormSq, Nat.reduceAdd, sub_eq_add_neg, iteratedCovGrad_neg, norm_neg] using h


omit [BoundarylessManifold I M] in
private theorem jet3_fiber_c2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : SmoothCcTensor g r s) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g r s x
            (A.toSection x) ≤
          C ^ 2 * (∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g r s
  refine ⟨C, hC, ?_⟩
  intro A x
  have hrange :
      Finset.range (Module.finrank ℝ E / 2 + 2) =
        Finset.range 3 := by
    rw [hDim]
  simpa only [hrange] using hbound A x

private theorem perturbSlot2_jet
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor g 0 2,
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
          (perturbSlot2 (I := I) (M := M) g T)‖ ^ 2) ≤
        (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2 := by
  obtain ⟨Chs, hChs, hhs⟩ := hs2_low2 (I := I) (M := M) g 2
  refine ⟨3 * Chs, mul_nonneg (by norm_num) hChs, ?_⟩
  intro T
  calc
    (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
          (perturbSlot2 (I := I) (M := M) g T)‖ ^ 2) ≤
        ∑ j ∈ Finset.range 3,
          (3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact pow_le_pow_left₀ (norm_nonneg _)
        (perturbSlot2_iteratedCovGrad_le (I := I) (M := M) hDim g T j) 2
    _ = 9 * (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ 9 * (Chs *
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (hhs T) (by norm_num)
    _ = (3 * Chs *
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2 := by
      ring

private theorem curvMono_h2_lip
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g U y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (S R : SmoothCcTensor g 0 2)
          (σ : Equiv.Perm (Fin 4)) (A D : ℝ),
          0 ≤ A → 0 ≤ D →
          covariantJetNormSq (I := I) (M := M) g 2 S ≤ A ^ 2 →
          covariantJetNormSq (I := I) (M := M) g 2 (S - R) ≤ D ^ 2 →
          covariantJetNormSq (I := I) (M := M) g 2
              (Curvature.curvatureDecompositionMonomialCoeffField
                  (I := I) (M := M) g gT
                  (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g S)
                  (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff
                    (I := I) (M := M) g S) σ -
                Curvature.curvatureDecompositionMonomialCoeffField
                  (I := I) (M := M) g gU
                  (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g R)
                  (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff
                    (I := I) (M := M) g R) σ) ≤
            (C * (A *
              ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
                (T - U)‖ + D)) ^ 2 := by
  obtain ⟨ρ₁, Cp, hρ₁, hCp, hpair⟩ :=
    exists_deTurckLiePairTrace_pairing_h2_bound (I := I) (M := M) hDim g
  obtain ⟨ρ₂, Bp, hρ₂, hBp, hbpair⟩ :=
    exists_deTurckLiePairTrace_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 4 6 2
  let ρ : ℝ := min ρ₁ ρ₂
  let K₁ : ℝ := 9 * Ca * Cp
  let K₂ : ℝ := 9 * Ca * Bp
  let C : ℝ := 2 * (K₁ + K₂)
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hK₁ : 0 ≤ K₁ :=
    mul_nonneg (mul_nonneg (by norm_num) hCa) hCp
  have hK₂ : 0 ≤ K₂ :=
    mul_nonneg (mul_nonneg (by norm_num) hCa) hBp
  have hC : 0 ≤ C :=
    mul_nonneg (by norm_num) (add_nonneg hK₁ hK₂)
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU S R σ A D hA hD hS hSR
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let P : SmoothRiemannianMetric I M → SmoothCcTensor g 6 2 :=
    fun gm => RicciLinearization.PalatiniDecomposition.cometricDoublePairTraceCoefficient (I := I) (M := M) g gm
  let X : SmoothCcTensor g 0 2 → SmoothCcTensor g 4 6 :=
    fun W => monoExtC2 (I := I) (M := M) g σ W
  let Q₁ : SmoothCcTensor g 4 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 6 2
      (P gT - P gU) (X S)
  let Q₂ : SmoothCcTensor g 4 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 6 2
      (P gU) (X S - X R)
  have hN : 0 ≤ N := norm_nonneg _
  have hT₁ :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ₁ :=
    hT.trans (min_le_left _ _)
  have hU₁ :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ₁ :=
    hU.trans (min_le_left _ _)
  have hU₂ :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ₂ :=
    hU.trans (min_le_right _ _)
  have hPdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (P gT - P gU) ≤
        (Cp * N) ^ 2 := by
    simpa only [P, N] using
      hpair T U gT gU hTtie hUtie hT₁ hU₁
  have hPend :
      covariantJetNormSq (I := I) (M := M) g 2 (P gU) ≤ Bp ^ 2 := by
    simpa only [P] using hbpair U gU hUtie hU₂
  have hXS :
      covariantJetNormSq (I := I) (M := M) g 2 (X S) ≤ (9 * A) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (X S) ≤
          (Module.finrank ℝ E : ℝ) ^ 4 *
            covariantJetNormSq (I := I) (M := M) g 2 S := by
        simpa only [X] using
          monoExt_jet_c2 (I := I) (M := M) g σ S
      _ ≤ (Module.finrank ℝ E : ℝ) ^ 4 * A ^ 2 :=
        mul_le_mul_of_nonneg_left hS (pow_nonneg (Nat.cast_nonneg _) 4)
      _ = (9 * A) ^ 2 := by
        rw [hDim]
        norm_num
        ring
  have hXdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (X S - X R) ≤
        (9 * D) ^ 2 := by
    rw [← monoExt_sub_c2 (I := I) (M := M) g σ S R]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (monoExtC2 (I := I) (M := M) g σ (S - R)) ≤
          (Module.finrank ℝ E : ℝ) ^ 4 *
            covariantJetNormSq (I := I) (M := M) g 2 (S - R) :=
        monoExt_jet_c2 (I := I) (M := M) g σ (S - R)
      _ ≤ (Module.finrank ℝ E : ℝ) ^ 4 * D ^ 2 :=
        mul_le_mul_of_nonneg_left hSR (pow_nonneg (Nat.cast_nonneg _) 4)
      _ = (9 * D) ^ 2 := by
        rw [hDim]
        norm_num
        ring
  have hQ₁ :
      covariantJetNormSq (I := I) (M := M) g 2 Q₁ ≤
        (K₁ * (A * N)) ^ 2 := by
    have h := happ (P gT - P gU) (X S)
      (Cp * N) (9 * A)
      (mul_nonneg hCp hN) (mul_nonneg (by norm_num) hA)
      hPdiff hXS
    simpa only [covariantJetNormSq, Nat.reduceAdd, Q₁] using
      (show (Ca * (Cp * N) * (9 * A)) ^ 2 =
          (K₁ * (A * N)) ^ 2 by
        dsimp only [K₁]
        ring ▸ h)
  have hQ₂ :
      covariantJetNormSq (I := I) (M := M) g 2 Q₂ ≤
        (K₂ * D) ^ 2 := by
    have h := happ (P gU) (X S - X R)
      Bp (9 * D) hBp (mul_nonneg (by norm_num) hD)
      hPend hXdiff
    simpa only [covariantJetNormSq, Nat.reduceAdd, Q₂] using
      (show (Ca * Bp * (9 * D)) ^ 2 =
          (K₂ * D) ^ 2 by
        dsimp only [K₂]
        ring ▸ h)
  have hmono :
      Curvature.curvatureDecompositionMonomialCoeffField
          (I := I) (M := M) g gT
          (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g S)
          (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g S) σ -
        Curvature.curvatureDecompositionMonomialCoeffField
          (I := I) (M := M) g gU
          (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g R)
          (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g R) σ =
        Q₁ + Q₂ := by
    rw [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.curvMono_eq (I := I) (M := M) g gT S σ,
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.curvMono_eq (I := I) (M := M) g gU R σ]
    change
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 6 2 (P gT) (X S) -
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 6 2 (P gU) (X R) =
        Q₁ + Q₂
    dsimp only [Q₁, Q₂]
    rw [OperatorField.operatorFieldComposition_sub_left, OperatorField.ccOperatorFieldComp_sub_right]
    abel
  rw [hmono]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (Q₁ + Q₂) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 Q₁ +
          covariantJetNormSq (I := I) (M := M) g 2 Q₂) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 Q₁ Q₂
    _ ≤ 2 * ((K₁ * (A * N)) ^ 2 + (K₂ * D) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hQ₁ hQ₂) (by norm_num)
    _ ≤ (C * (A * N + D)) ^ 2 := by
      have hx : 0 ≤ A * N := mul_nonneg hA hN
      have hxy : 0 ≤ A * N + D := add_nonneg hx hD
      have hK : 0 ≤ K₁ + K₂ := add_nonneg hK₁ hK₂
      have h₁ :
          K₁ * (A * N) ≤ (K₁ + K₂) * (A * N + D) := by
        calc
          K₁ * (A * N) ≤ (K₁ + K₂) * (A * N) :=
            mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right hK₂) hx
          _ ≤ (K₁ + K₂) * (A * N + D) :=
            mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right hD) hK
      have h₂ :
          K₂ * D ≤ (K₁ + K₂) * (A * N + D) := by
        calc
          K₂ * D ≤ (K₁ + K₂) * D :=
            mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_left hK₁) hD
          _ ≤ (K₁ + K₂) * (A * N + D) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) hK
      have hs₁ := pow_le_pow_left₀
        (mul_nonneg hK₁ hx) h₁ 2
      have hs₂ := pow_le_pow_left₀
        (mul_nonneg hK₂ hD) h₂ 2
      dsimp only [C]
      calc
        2 * ((K₁ * (A * N)) ^ 2 + (K₂ * D) ^ 2) ≤
            2 * (((K₁ + K₂) * (A * N + D)) ^ 2 +
              ((K₁ + K₂) * (A * N + D)) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hs₁ hs₂) (by norm_num)
        _ = (2 * (K₁ + K₂) * (A * N + D)) ^ 2 := by ring

theorem curv_pair_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S R : SmoothCcTensor g 0 2) (σ : Equiv.Perm (Fin 4))
        (D : ℝ), 0 ≤ D →
        covariantJetNormSq (I := I) (M := M) g 2 (S - R) ≤ D ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (Curvature.curvatureDecompositionMonomialCoeffField
                (I := I) (M := M) g g
                (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g S)
                (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff
                  (I := I) (M := M) g S) σ -
              Curvature.curvatureDecompositionMonomialCoeffField
                (I := I) (M := M) g g
                (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g R)
                (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff
                  (I := I) (M := M) g R) σ) ≤
          (C * D) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hlip⟩ :=
    curvMono_h2_lip (I := I) (M := M) hDim g
  refine ⟨C, hC, ?_⟩
  intro S R σ D hD hSR
  change covariantJetNormSq (I := I) (M := M) g 2 (S - R) ≤ D ^ 2 at hSR
  let A : ℝ := Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 S)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hS : covariantJetNormSq (I := I) (M := M) g 2 S ≤ A ^ 2 := by
    exact (Real.sq_sqrt
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g S)).symm.le
  have hzero_app : ∀ (y : M) (v w : TangentSpace I y),
      ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2) y v w = 0 := by
    intro y v w
    have hz : (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) :=
      (zero_smul ℝ _).symm
    rw [hz, Intrinsic.MetricRealization.Reconstruction.ccTensorBilinSymm_smul]
    ring
  have hzero_tie : ∀ (y : M) (v w : TangentSpace I y),
      g.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) y v w := by
    intro y v w
    rw [hzero_app, add_zero]
  have hcc0 :
      CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (0 : SmoothCcTensor g 0 2) = 0 := by
    rw [show (0 : SmoothCcTensor g 0 2) =
      (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
      CovariantJet.ccTensorToHs_smul, zero_smul]
  have hzero_norm :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (0 : SmoothCcTensor g 0 2)‖ ≤ ρ := by
    rw [hcc0, norm_zero]
    exact le_of_lt hρ
  have hraw := hlip
    (0 : SmoothCcTensor g 0 2) (0 : SmoothCcTensor g 0 2) g g
    hzero_tie hzero_tie hzero_norm hzero_norm S R σ A D hA hD hS hSR
  simpa only [sub_self, hcc0, norm_zero, mul_zero, zero_add] using hraw

private theorem lieSecondOrderExpansion_pairing_lipschitz_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2) {δ : ℝ},
        (hδlt : δ < 1) →
        (hTδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ) →
        (hUδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ) →
        (hZδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
          covariantJetNormSq (I := I) (M := M) g 2
              (Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g T hTδ hZδ s -
                Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g U hUδ hZδ s) ≤
            (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
              (T - U)‖) ^ 2 := by
  obtain ⟨ρm, Cm, hρm, hCm, hmono⟩ :=
    curvMono_h2_lip (I := I) (M := M) hDim g
  obtain ⟨Chs, hChs, hhs⟩ :=
    hs2_low2 (I := I) (M := M) g 2
  let ρ : ℝ := min ρm 1
  let K : ℝ := Cm * Chs * (ρ + 1)
  let C : ℝ := 4 * K
  have hρ : 0 < ρ := lt_min hρm (by norm_num)
  have hρ0 : 0 ≤ ρ := le_of_lt hρ
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg hCm hChs)
      (add_nonneg hρ0 (by norm_num))
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hK
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U δ hδlt hTδ hUδ hZδ hT hU s hs
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let P : SmoothCcTensor g 0 2 :=
    convexPerturbation (I := I) g T 0 s
  let Q : SmoothCcTensor g 0 2 :=
    convexPerturbation (I := I) g U 0 s
  let gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hTδ hZδ s
  let gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hUδ hZδ s
  have hN : 0 ≤ N := norm_nonneg _
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδlt hδlt hs
  have hP_eq : P = s • T := by
    simp only [P, convexPerturbation, smul_zero, zero_add]
  have hQ_eq : Q = s • U := by
    simp only [Q, convexPerturbation, smul_zero, zero_add]
  have hPtie : ∀ (x : M) (v w : TangentSpace I x),
      gmT.inner x v w =
        g.inner x v w + ccTensorBilinSymm (I := I) g P x v w := by
    intro x v w
    exact metricPerturbationPath_inner_of_mem
      (I := I) g T 0 hTδ hZδ hs_mem x v w
  have hQtie : ∀ (x : M) (v w : TangentSpace I x),
      gmU.inner x v w =
        g.inner x v w + ccTensorBilinSymm (I := I) g Q x v w := by
    intro x v w
    exact metricPerturbationPath_inner_of_mem
      (I := I) g U 0 hUδ hZδ hs_mem x v w
  have hPnorm :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρm := by
    rw [hP_eq, CovariantJet.ccTensorToHs_smul, norm_smul]
    calc
      ‖s‖ *
          ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤
          1 * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ :=
        mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)
      _ ≤ ρ := by simpa using hT
      _ ≤ ρm := min_le_left _ _
  have hQnorm :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρm := by
    rw [hQ_eq, CovariantJet.ccTensorToHs_smul, norm_smul]
    calc
      ‖s‖ *
          ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
          1 * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ :=
        mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)
      _ ≤ ρ := by simpa using hU
      _ ≤ ρm := min_le_left _ _
  have hPQ :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have heq : P - Q = s • (T - U) := by
      rw [hP_eq, hQ_eq]
      module
    rw [heq, CovariantJet.ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs hN).trans (by simp)
  let A : ℝ := Chs * ρ
  let D : ℝ := Chs * N
  have hA : 0 ≤ A := mul_nonneg hChs hρ0
  have hD : 0 ≤ D := mul_nonneg hChs hN
  have hsymmT :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccTensor02Symm (I := I) (M := M) g T) ≤ A ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (ccTensor02Symm (I := I) (M := M) g T) ≤
          covariantJetNormSq (I := I) (M := M) g 2 T :=
        symm_jet_c2 (I := I) (M := M) g T
      _ ≤ (Chs *
          ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs T
      _ ≤ (Chs * ρ) ^ 2 := by
        exact pow_le_pow_left₀
          (mul_nonneg hChs (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hT hChs) 2
      _ = A ^ 2 := rfl
  have hsymmDiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccTensor02Symm (I := I) (M := M) g T -
            ccTensor02Symm (I := I) (M := M) g U) ≤ D ^ 2 := by
    rw [← ccTensor02Symm_sub_c2 (I := I) (M := M) g T U]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (ccTensor02Symm (I := I) (M := M) g (T - U)) ≤
          covariantJetNormSq (I := I) (M := M) g 2 (T - U) :=
        symm_jet_c2 (I := I) (M := M) g (T - U)
      _ ≤ (Chs * N) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd, N] using hhs (T - U)
      _ = D ^ 2 := rfl
  let V : Fin 3 → SmoothCcTensor g 4 2 := fun i =>
    Curvature.curvatureDecompositionMonomialCoeffField (I := I) (M := M) g gmT
        (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g
          (ccTensor02Symm (I := I) (M := M) g T))
        (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g
          (ccTensor02Symm (I := I) (M := M) g T)) (Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ i) -
      Curvature.curvatureDecompositionMonomialCoeffField (I := I) (M := M) g gmU
        (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g
          (ccTensor02Symm (I := I) (M := M) g U))
        (RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g
          (ccTensor02Symm (I := I) (M := M) g U)) (Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ i)
  let W : Fin 3 → SmoothCcTensor g 4 2 := fun i =>
    Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps i • V i
  have hV (i : Fin 3) :
      covariantJetNormSq (I := I) (M := M) g 2 (V i) ≤ (K * N) ^ 2 := by
    have hraw := hmono P Q gmT gmU hPtie hQtie hPnorm hQnorm
      (ccTensor02Symm (I := I) (M := M) g T)
      (ccTensor02Symm (I := I) (M := M) g U)
      (Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ i) A D hA hD hsymmT hsymmDiff
    have hinside :
        A *
            ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ +
              D ≤
          Chs * (ρ + 1) * N := by
      calc
        A *
              ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ +
            D ≤ A * N + D :=
          add_le_add (mul_le_mul_of_nonneg_left hPQ hA) le_rfl
        _ = Chs * (ρ + 1) * N := by
          dsimp only [A, D]
          ring
    have hmul :
        Cm * (A *
              ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ +
            D) ≤
          Cm * (Chs * (ρ + 1) * N) :=
      mul_le_mul_of_nonneg_left hinside hCm
    have hout := hraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hCm (add_nonneg
          (mul_nonneg hA (norm_nonneg _)) hD)) hmul 2)
    simpa only [V] using
      (show (Cm * (Chs * (ρ + 1) * N)) ^ 2 =
          (K * N) ^ 2 by
        dsimp only [K]
        ring ▸ hout)
  have hW (i : Fin 3) :
      covariantJetNormSq (I := I) (M := M) g 2 (W i) ≤ (K * N) ^ 2 := by
    dsimp only [W]
    rw [jet3_smul_c2]
    have heps : Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps i ^ 2 = (1 : ℝ) := by
      fin_cases i <;> norm_num [Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps]
    rw [heps, one_mul]
    exact hV i
  have hdecomposition :
      Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g T hTδ hZδ s -
          Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g U hUδ hZδ s =
        s • (W 0 + W 1 + W 2) := by
    rw [Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2, Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2,
      RicciLinearization.PalatiniDecomposition.deTurckLieCovariantDerivativeDecompositionC2Family_eq_ccTensor02Symm_weight,
      RicciLinearization.PalatiniDecomposition.deTurckLieCovariantDerivativeDecompositionC2Family_eq_ccTensor02Symm_weight]
    simp only [Fin.sum_univ_three, W, V, gmT, gmU]
    module
  have h01 :
      covariantJetNormSq (I := I) (M := M) g 2 (W 0 + W 1) ≤
        4 * (K * N) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (W 0 + W 1) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 (W 0) +
            covariantJetNormSq (I := I) (M := M) g 2 (W 1)) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 (W 0) (W 1)
      _ ≤ 4 * (K * N) ^ 2 := by
        exact two_sum_le_four (hW 0) (hW 1)
  have hsum :
      covariantJetNormSq (I := I) (M := M) g 2 (W 0 + W 1 + W 2) ≤
        10 * (K * N) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (W 0 + W 1 + W 2) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 (W 0 + W 1) +
            covariantJetNormSq (I := I) (M := M) g 2 (W 2)) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 (W 0 + W 1) (W 2)
      _ ≤ 10 * (K * N) ^ 2 := by
        exact two_sum_le_ten h01 (hW 2)
  rw [hdecomposition, jet3_smul_c2]
  have hs2 : s ^ 2 ≤ (1 : ℝ) := (sq_le_one_iff₀ hs.1).mpr hs.2
  calc
    s ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 (W 0 + W 1 + W 2) ≤
        covariantJetNormSq (I := I) (M := M) g 2 (W 0 + W 1 + W 2) :=
      mul_le_of_le_one_left
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (W 0 + W 1 + W 2)) hs2
    _ ≤ 10 * (K * N) ^ 2 := hsum
    _ ≤ (C * N) ^ 2 := by
      dsimp only [C]
      exact ten_mul_sq_le_four_mul_sq K N

private theorem fullSlot_h2_bdd
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (gT : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (fullSlot2 (I := I) (M := M) g gT) ≤ B ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hlip⟩ :=
    invCoeff_h2_lip (I := I) (M := M) hDim g
  let F : SmoothRiemannianMetric I M → SmoothCcTensor g 2 2 :=
    fun gm => fullSlot2 (I := I) (M := M) g gm
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2 (F g)
  let Z : ℝ := 2 * ((C * ρ) ^ 2 + J)
  let B : ℝ := Real.sqrt Z
  have hJ : 0 ≤ J := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (F g)
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    exact mul_nonneg (by norm_num)
      (add_nonneg (sq_nonneg (C * ρ)) hJ)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = Z := by
    simpa only [B] using Real.sq_sqrt hZ
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro T gT hTtie hT
  have hzero_app : ∀ (y : M) (v w : TangentSpace I y),
      ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2) y v w = 0 := by
    intro y v w
    have hz : (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) :=
      (zero_smul ℝ _).symm
    rw [hz, Intrinsic.MetricRealization.Reconstruction.ccTensorBilinSymm_smul]
    ring
  have hzero_tie : ∀ (y : M) (v w : TangentSpace I y),
      g.inner y v w =
        g.inner y v w +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) y v w := by
    intro y v w
    rw [hzero_app, add_zero]
  have hcc0 :
      CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (0 : SmoothCcTensor g 0 2) = 0 := by
    rw [show (0 : SmoothCcTensor g 0 2) =
      (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
      CovariantJet.ccTensorToHs_smul, zero_smul]
  have hzero_norm :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (0 : SmoothCcTensor g 0 2)‖ ≤ ρ := by
    rw [hcc0, norm_zero]
    exact le_of_lt hρ
  have hraw := (hlip T (0 : SmoothCcTensor g 0 2) gT g
    hTtie hzero_tie hT hzero_norm).2
  have hmul :
      C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - 0)‖ ≤ C * ρ := by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hT hC
  have hdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (F gT - F g) ≤
        (C * ρ) ^ 2 := by
    have hd0 : inverseMetricDifferenceSlotCoefficient (I := I) g g = 0 := by
      have hself := fullSlot2_decomp (I := I) (M := M) g g
      have h :
          inverseMetricDifferenceSlotCoefficient (I := I) g g +
              fullSlot2 (I := I) (M := M) g g =
            0 + fullSlot2 (I := I) (M := M) g g := by
        simpa only [zero_add] using hself.symm
      exact add_right_cancel h
    have heq :
        F gT - F g =
          inverseMetricDifferenceSlotCoefficient (I := I) g gT -
            inverseMetricDifferenceSlotCoefficient (I := I) g g := by
      dsimp only [F]
      rw [fullSlot2_decomp (I := I) (M := M) g gT, hd0]
      module
    rw [heq]
    exact hraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hC (norm_nonneg _)) hmul 2)
  rw [hBsq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (F gT) =
        covariantJetNormSq (I := I) (M := M) g 2 ((F gT - F g) + F g) := by
      congr 1
      abel
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 (F gT - F g) +
        covariantJetNormSq (I := I) (M := M) g 2 (F g)) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * ((C * ρ) ^ 2 + J) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiff le_rfl) (by norm_num)
    _ = Z := rfl

private theorem daWeight_pair_lip
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C B : ℝ, 0 < ρ ∧ 0 ≤ C ∧ 0 ≤ B ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g U y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gT T -
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gU U) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gT T) ≤
          B ^ 2 := by
  obtain ⟨ρ₁, Ci, hρ₁, hCi, hinv⟩ :=
    invCoeff_h2_lip (I := I) (M := M) hDim g
  obtain ⟨ρ₂, Bf, hρ₂, hBf, hfull⟩ :=
    fullSlot_h2_bdd (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    operatorFieldApplication_h2_h2_h2 (I := I) (M := M) hDim g 2 2
  obtain ⟨Chs, hChs, hhs⟩ :=
    hs2_low2 (I := I) (M := M) g 2
  let ρ : ℝ := min ρ₁ ρ₂
  let K₁ : ℝ := Ca * Ci * (Chs * ρ)
  let K₂ : ℝ := Ca * Bf * Chs
  let C : ℝ := 2 * (K₁ + K₂)
  let B : ℝ := Ca * Bf * (Chs * ρ)
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hρ0 : 0 ≤ ρ := le_of_lt hρ
  have hK₁ : 0 ≤ K₁ :=
    mul_nonneg (mul_nonneg hCa hCi) (mul_nonneg hChs hρ0)
  have hK₂ : 0 ≤ K₂ :=
    mul_nonneg (mul_nonneg hCa hBf) hChs
  have hC : 0 ≤ C :=
    mul_nonneg (by norm_num) (add_nonneg hK₁ hK₂)
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg hCa hBf) (mul_nonneg hChs hρ0)
  refine ⟨ρ, C, B, hρ, hC, hB, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let F : SmoothRiemannianMetric I M → SmoothCcTensor g 2 2 :=
    fun gm => fullSlot2 (I := I) (M := M) g gm
  let Q₁ : SmoothCcTensor g 0 2 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (F gT - F gU) T
  let Q₂ : SmoothCcTensor g 0 2 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (F gU) (T - U)
  have hN : 0 ≤ N := norm_nonneg _
  have hT₁ :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ₁ :=
    hT.trans (min_le_left _ _)
  have hU₁ :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ₁ :=
    hU.trans (min_le_left _ _)
  have hT₂ :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ₂ :=
    hT.trans (min_le_right _ _)
  have hU₂ :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ₂ :=
    hU.trans (min_le_right _ _)
  have hFdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (F gT - F gU) ≤
        (Ci * N) ^ 2 := by
    have hraw := (hinv T U gT gU hTtie hUtie hT₁ hU₁).2
    have heq :
        F gT - F gU =
          inverseMetricDifferenceSlotCoefficient (I := I) g gT -
            inverseMetricDifferenceSlotCoefficient (I := I) g gU := by
      dsimp only [F]
      have hdecT := fullSlot2_decomp (I := I) (M := M) g gT
      have hdecU := fullSlot2_decomp (I := I) (M := M) g gU
      rw [hdecT, hdecU]
      abel
    rw [heq]
    simpa only [covariantJetNormSq, Nat.reduceAdd, N] using hraw
  have hFT :
      covariantJetNormSq (I := I) (M := M) g 2 (F gT) ≤ Bf ^ 2 := by
    simpa only [F] using hfull T gT hTtie hT₂
  have hFU :
      covariantJetNormSq (I := I) (M := M) g 2 (F gU) ≤ Bf ^ 2 := by
    simpa only [F] using hfull U gU hUtie hU₂
  have hTjet :
      covariantJetNormSq (I := I) (M := M) g 2 T ≤ (Chs * ρ) ^ 2 := by
    have hraw : covariantJetNormSq (I := I) (M := M) g 2 T ≤
        (Chs *
          ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2 := by
      simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs T
    exact hraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hChs (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hT hChs) 2)
  have hDjet :
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤
        (Chs * N) ^ 2 := by
    simpa only [covariantJetNormSq, Nat.reduceAdd, N] using hhs (T - U)
  have hQ₁ :
      covariantJetNormSq (I := I) (M := M) g 2 Q₁ ≤
        (K₁ * N) ^ 2 := by
    have hraw := happ (F gT - F gU) T
      (Ci * N) (Chs * ρ)
      (mul_nonneg hCi hN) (mul_nonneg hChs hρ0)
      hFdiff hTjet
    simpa only [covariantJetNormSq, Nat.reduceAdd, Q₁] using
      (show (Ca * (Ci * N) * (Chs * ρ)) ^ 2 =
          (K₁ * N) ^ 2 by
        dsimp only [K₁]
        ring ▸ hraw)
  have hQ₂ :
      covariantJetNormSq (I := I) (M := M) g 2 Q₂ ≤
        (K₂ * N) ^ 2 := by
    have hraw := happ (F gU) (T - U)
      Bf (Chs * N) hBf (mul_nonneg hChs hN)
      hFU hDjet
    simpa only [covariantJetNormSq, Nat.reduceAdd, Q₂] using
      (show (Ca * Bf * (Chs * N)) ^ 2 =
          (K₂ * N) ^ 2 by
        dsimp only [K₂]
        ring ▸ hraw)
  have hweight :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gT T -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gU U =
        Q₁ + Q₂ := by
    change
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (F gT) T -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (F gU) U =
        Q₁ + Q₂
    dsimp only [Q₁, Q₂]
    rw [OperatorField.Basic.Spectral.operatorFieldApplication_sub_left, OperatorField.Basic.Spectral.operatorFieldApplication_sub_right]
    abel
  have hdiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gT T -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gU U) ≤
        (C * N) ^ 2 := by
    rw [hweight]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (Q₁ + Q₂) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 Q₁ +
            covariantJetNormSq (I := I) (M := M) g 2 Q₂) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 Q₁ Q₂
      _ ≤ 2 * ((K₁ * N) ^ 2 + (K₂ * N) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hQ₁ hQ₂) (by norm_num)
      _ ≤ (C * N) ^ 2 := by
        dsimp only [C]
        exact DifferentialGeometry.Analysis.two_mul_sq_add_sq_le_sq_two_mul_add_of_nonneg hK₁ hK₂ hN
  have hend :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gT T) ≤
        B ^ 2 := by
    change
      covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (F gT) T) ≤ B ^ 2
    have hraw := happ (F gT) T Bf (Chs * ρ)
      hBf (mul_nonneg hChs hρ0) hFT hTjet
    simpa only [covariantJetNormSq, Nat.reduceAdd, B] using hraw
  exact ⟨by simpa only [N] using hdiff, hend⟩

private theorem daTrans_pair_lip
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g U y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gT T -
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gU U) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρw, Cw, Bw, hρw, hCw, hBw, hweight⟩ :=
    daWeight_pair_lip (I := I) (M := M) hDim g
  obtain ⟨ρm, Cm, hρm, hCm, hmono⟩ :=
    curvMono_h2_lip (I := I) (M := M) hDim g
  let K : ℝ := Cm * Cw
  let C : ℝ := 2 * K
  have hK : 0 ≤ K := mul_nonneg hCm hCw
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hK
  refine ⟨ρw, C, hρw, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let S : SmoothCcTensor g 0 2 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gT T
  let R : SmoothCcTensor g 0 2 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gU U
  let V : Equiv.Perm (Fin 4) → SmoothCcTensor g 4 2 := fun σ =>
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g gT T σ -
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g gU U σ
  have hN : 0 ≤ N := norm_nonneg _
  obtain ⟨hSR, hS⟩ := hweight T U gT gU hTtie hUtie hT hU
  have hzero_app : ∀ (y : M) (v w : TangentSpace I y),
      ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2) y v w = 0 := by
    intro y v w
    have hz : (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) :=
      (zero_smul ℝ _).symm
    rw [hz, Intrinsic.MetricRealization.Reconstruction.ccTensorBilinSymm_smul]
    ring
  have hzero_tie : ∀ (y : M) (v w : TangentSpace I y),
      g.inner y v w =
        g.inner y v w +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) y v w := by
    intro y v w
    rw [hzero_app, add_zero]
  have hcc0 :
      CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (0 : SmoothCcTensor g 0 2) = 0 := by
    rw [show (0 : SmoothCcTensor g 0 2) =
      (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
      CovariantJet.ccTensorToHs_smul, zero_smul]
  have hzero_norm :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (0 : SmoothCcTensor g 0 2)‖ ≤ ρm := by
    rw [hcc0, norm_zero]
    exact le_of_lt hρm
  have hV (σ : Equiv.Perm (Fin 4)) :
      covariantJetNormSq (I := I) (M := M) g 2 (V σ) ≤ (K * N) ^ 2 := by
    have hraw := hmono
      (0 : SmoothCcTensor g 0 2) (0 : SmoothCcTensor g 0 2)
      g g hzero_tie hzero_tie hzero_norm hzero_norm
      S R σ Bw (Cw * N) hBw (mul_nonneg hCw hN)
      (by simpa only [S] using hS)
      (by simpa only [S, R, N] using hSR)
    have hzero_diff :
        CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            ((0 : SmoothCcTensor g 0 2) - 0) = 0 := by
      rw [sub_self, hcc0]
    rw [hzero_diff, norm_zero, mul_zero, zero_add] at hraw
    simpa only [V, DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial] using
      (show (Cm * (Cw * N)) ^ 2 = (K * N) ^ 2 by
        dsimp only [K]
        ring ▸ hraw)
  have htrans :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gT T -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gU U =
        V Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation - V DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap := by
    simp only [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient, V]
    abel
  rw [htrans]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (V Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation - V DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g 2
          (V Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation) +
        covariantJetNormSq (I := I) (M := M) g 2
          (V DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap)) :=
      jet3_sub_c2 (I := I) (M := M) g _ _
    _ ≤ 2 * ((K * N) ^ 2 + (K * N) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (hV Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation)
          (hV DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap)) (by norm_num)
    _ = (C * N) ^ 2 := by
      dsimp only [C]
      ring

private theorem daTrans_h2_bdd
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (gT : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gT T) ≤
          B ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hlip⟩ :=
    daTrans_pair_lip (I := I) (M := M) hDim g
  let F : SmoothCcTensor g 4 2 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g g
      (0 : SmoothCcTensor g 0 2)
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2 F
  let Z : ℝ := 2 * ((C * ρ) ^ 2 + J)
  let B : ℝ := Real.sqrt Z
  have hJ : 0 ≤ J := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    exact mul_nonneg (by norm_num)
      (add_nonneg (sq_nonneg (C * ρ)) hJ)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = Z := by
    simpa only [B] using Real.sq_sqrt hZ
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro T gT hTtie hT
  have hzero_app : ∀ (y : M) (v w : TangentSpace I y),
      ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2) y v w = 0 := by
    intro y v w
    have hz : (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) :=
      (zero_smul ℝ _).symm
    rw [hz, Intrinsic.MetricRealization.Reconstruction.ccTensorBilinSymm_smul]
    ring
  have hzero_tie : ∀ (y : M) (v w : TangentSpace I y),
      g.inner y v w =
        g.inner y v w +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) y v w := by
    intro y v w
    rw [hzero_app, add_zero]
  have hcc0 :
      CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (0 : SmoothCcTensor g 0 2) = 0 := by
    rw [show (0 : SmoothCcTensor g 0 2) =
      (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
      CovariantJet.ccTensorToHs_smul, zero_smul]
  have hzero_norm :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (0 : SmoothCcTensor g 0 2)‖ ≤ ρ := by
    rw [hcc0, norm_zero]
    exact le_of_lt hρ
  have hraw := hlip T (0 : SmoothCcTensor g 0 2) gT g
    hTtie hzero_tie hT hzero_norm
  have hmul :
      C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - 0)‖ ≤ C * ρ := by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hT hC
  have hdiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gT T - F) ≤
        (C * ρ) ^ 2 := by
    exact hraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hC (norm_nonneg _)) hmul 2)
  rw [hBsq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gT T) =
      covariantJetNormSq (I := I) (M := M) g 2
        ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gT T - F) +
          F) := by
      congr 1
      abel
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gT T - F) +
        covariantJetNormSq (I := I) (M := M) g 2 F) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * ((C * ρ) ^ 2 + J) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiff le_rfl) (by norm_num)
    _ = Z := rfl

private noncomputable def fullInsert2C2
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2
    (metricComparisonEndomorphismField (I := I) (M := M) g gm)

private noncomputable def koszulOpC2
    (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  (1 / 2 : ℝ) •
    (permCoeff (I := I) (M := M) g (Equiv.swap (0 : Fin 3) 2) +
      permCoeff (I := I) (M := M) g (finRotate 3) -
      permCoeff (I := I) (M := M) g (Equiv.swap (1 : Fin 3) 2))

private theorem fullInsert2_pair
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g U y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (fullInsert2C2 (I := I) (M := M) g gT -
              fullInsert2C2 (I := I) (M := M) g gU) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, Ci, hρ, hCi, hinv⟩ :=
    invCoeff_h2_lip (I := I) (M := M) hDim g
  let C : ℝ := 3 * Ci
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hCi
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) :=
    metricComparisonEndomorphismField (I := I) (M := M) g gT -
      metricComparisonEndomorphismField (I := I) (M := M) g gU
  have hN : 0 ≤ N := norm_nonneg _
  have hraw := (hinv T U gT gU hTtie hUtie hT hU).2
  have hslot₁ :
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ =
        inverseMetricDifferenceSlotCoefficient (I := I) g gT -
          inverseMetricDifferenceSlotCoefficient (I := I) g gU := by
    dsimp only [Λ]
    rw [endoSlotZeroCcTensor_sub]
    change
      fullSlot2 (I := I) (M := M) g gT -
          fullSlot2 (I := I) (M := M) g gU =
        inverseMetricDifferenceSlotCoefficient (I := I) g gT -
          inverseMetricDifferenceSlotCoefficient (I := I) g gU
    have hdecT := fullSlot2_decomp (I := I) (M := M) g gT
    have hdecU := fullSlot2_decomp (I := I) (M := M) g gU
    rw [hdecT, hdecU]
    abel
  have hslot₂ :
      fullInsert2C2 (I := I) (M := M) g gT -
          fullInsert2C2 (I := I) (M := M) g gU =
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2 Λ := by
    dsimp only [fullInsert2C2, Λ]
    rw [endoSlotZeroCcTensor_sub]
  rw [hslot₂]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2 Λ) ≤
      3 * covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ) := by
      simpa only [hDim, Nat.cast_ofNat] using
        covariantJetNormSq_endoSlotZeroCcTensor_succ_le (I := I) (M := M) g 1 Λ
    _ = 3 * covariantJetNormSq (I := I) (M := M) g 2
        (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
          inverseMetricDifferenceSlotCoefficient (I := I) g gU) := by rw [hslot₁]
    _ ≤ 3 * (Ci * N) ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (by simpa only [covariantJetNormSq, Nat.reduceAdd, N] using hraw) (by norm_num)
    _ ≤ (C * N) ^ 2 := by
      dsimp only [C]
      nlinarith [sq_nonneg (Ci * N)]

private theorem fullInsert2_bdd
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (gT : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (fullInsert2C2 (I := I) (M := M) g gT) ≤ B ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hlip⟩ :=
    fullInsert2_pair (I := I) (M := M) hDim g
  let F : SmoothCcTensor g 3 3 :=
    fullInsert2C2 (I := I) (M := M) g g
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2 F
  let Z : ℝ := 2 * ((C * ρ) ^ 2 + J)
  let B : ℝ := Real.sqrt Z
  have hJ : 0 ≤ J := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    exact mul_nonneg (by norm_num)
      (add_nonneg (sq_nonneg (C * ρ)) hJ)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = Z := by
    simpa only [B] using Real.sq_sqrt hZ
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro T gT hTtie hT
  have hzero_app : ∀ (y : M) (v w : TangentSpace I y),
      ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2) y v w = 0 := by
    intro y v w
    have hz : (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) :=
      (zero_smul ℝ _).symm
    rw [hz, Intrinsic.MetricRealization.Reconstruction.ccTensorBilinSymm_smul]
    ring
  have hzero_tie : ∀ (y : M) (v w : TangentSpace I y),
      g.inner y v w =
        g.inner y v w +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) y v w := by
    intro y v w
    rw [hzero_app, add_zero]
  have hcc0 :
      CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (0 : SmoothCcTensor g 0 2) = 0 := by
    rw [show (0 : SmoothCcTensor g 0 2) =
      (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
      CovariantJet.ccTensorToHs_smul, zero_smul]
  have hzero_norm :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (0 : SmoothCcTensor g 0 2)‖ ≤ ρ := by
    rw [hcc0, norm_zero]
    exact le_of_lt hρ
  have hraw := hlip T (0 : SmoothCcTensor g 0 2) gT g
    hTtie hzero_tie hT hzero_norm
  have hmul :
      C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - 0)‖ ≤ C * ρ := by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hT hC
  have hdiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (fullInsert2C2 (I := I) (M := M) g gT - F) ≤
        (C * ρ) ^ 2 :=
    hraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hC (norm_nonneg _)) hmul 2)
  rw [hBsq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (fullInsert2C2 (I := I) (M := M) g gT) =
      covariantJetNormSq (I := I) (M := M) g 2
        ((fullInsert2C2 (I := I) (M := M) g gT - F) + F) := by
      congr 1
      abel
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2
          (fullInsert2C2 (I := I) (M := M) g gT - F) +
        covariantJetNormSq (I := I) (M := M) g 2 F) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * ((C * ρ) ^ 2 + J) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiff le_rfl) (by norm_num)
    _ = Z := rfl

private theorem connLow_pair
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g U y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, Cf, hρ, hCf, hfull⟩ :=
    fullInsert2_pair (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 3 3 3
  let K : SmoothCcTensor g 3 3 :=
    koszulOpC2 (I := I) (M := M) g
  let P : SmoothCcTensor g 3 3 :=
    permCoeff (I := I) (M := M) g RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
  let JK : ℝ := covariantJetNormSq (I := I) (M := M) g 2 K
  let JP : ℝ := covariantJetNormSq (I := I) (M := M) g 2 P
  let AK : ℝ := Real.sqrt JK
  let AP : ℝ := Real.sqrt JP
  let C : ℝ := Ca ^ 2 * AP * Cf * AK
  have hJK : 0 ≤ JK := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g K
  have hJP : 0 ≤ JP := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P
  have hAK : 0 ≤ AK := Real.sqrt_nonneg _
  have hAP : 0 ≤ AP := Real.sqrt_nonneg _
  have hAKsq : AK ^ 2 = JK := by
    simpa only [AK] using Real.sq_sqrt hJK
  have hAPsq : AP ^ 2 = JP := by
    simpa only [AP] using Real.sq_sqrt hJP
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg Ca) hAP) hCf) hAK
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let D : SmoothCcTensor g 3 3 :=
    fullInsert2C2 (I := I) (M := M) g gT -
      fullInsert2C2 (I := I) (M := M) g gU
  let Mid : SmoothCcTensor g 3 3 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 D K
  have hN : 0 ≤ N := norm_nonneg _
  have hD :
      covariantJetNormSq (I := I) (M := M) g 2 D ≤ (Cf * N) ^ 2 := by
    simpa only [D, N] using hfull T U gT gU hTtie hUtie hT hU
  have hK :
      covariantJetNormSq (I := I) (M := M) g 2 K ≤ AK ^ 2 := by
    rw [hAKsq]
  have hP :
      covariantJetNormSq (I := I) (M := M) g 2 P ≤ AP ^ 2 := by
    rw [hAPsq]
  have hMid :
      covariantJetNormSq (I := I) (M := M) g 2 Mid ≤
        (Ca * (Cf * N) * AK) ^ 2 := by
    exact happ D K (Cf * N) AK
      (mul_nonneg hCf hN) hAK hD hK
  have heq :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 P Mid := by
    change
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 P
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3
              (fullInsert2C2 (I := I) (M := M) g gT) K) -
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 P
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3
              (fullInsert2C2 (I := I) (M := M) g gU) K) =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 P Mid
    rw [← OperatorField.ccOperatorFieldComp_sub_right, ← OperatorField.operatorFieldComposition_sub_left]
  rw [heq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 P Mid) ≤
      (Ca * AP * (Ca * (Cf * N) * AK)) ^ 2 :=
        happ P Mid AP (Ca * (Cf * N) * AK)
          hAP
          (mul_nonneg (mul_nonneg hCa (mul_nonneg hCf hN)) hAK)
          hP hMid
    _ = (C * N) ^ 2 := by
      dsimp only [C]
      ring

private theorem connLow_bdd
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (gT : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT) ≤
          B ^ 2 := by
  obtain ⟨ρ, BF, hρ, hBF, hfull⟩ :=
    fullInsert2_bdd (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 3 3 3
  let K : SmoothCcTensor g 3 3 :=
    koszulOpC2 (I := I) (M := M) g
  let P : SmoothCcTensor g 3 3 :=
    permCoeff (I := I) (M := M) g RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
  let JK : ℝ := covariantJetNormSq (I := I) (M := M) g 2 K
  let JP : ℝ := covariantJetNormSq (I := I) (M := M) g 2 P
  let AK : ℝ := Real.sqrt JK
  let AP : ℝ := Real.sqrt JP
  let B : ℝ := Ca ^ 2 * AP * BF * AK
  have hJK : 0 ≤ JK := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g K
  have hJP : 0 ≤ JP := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P
  have hAK : 0 ≤ AK := Real.sqrt_nonneg _
  have hAP : 0 ≤ AP := Real.sqrt_nonneg _
  have hAKsq : AK ^ 2 = JK := by
    simpa only [AK] using Real.sq_sqrt hJK
  have hAPsq : AP ^ 2 = JP := by
    simpa only [AP] using Real.sq_sqrt hJP
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg Ca) hAP) hBF) hAK
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro T gT hTtie hT
  let F : SmoothCcTensor g 3 3 :=
    fullInsert2C2 (I := I) (M := M) g gT
  let Mid : SmoothCcTensor g 3 3 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 F K
  have hF : covariantJetNormSq (I := I) (M := M) g 2 F ≤ BF ^ 2 := by
    simpa only [F] using hfull T gT hTtie hT
  have hK :
      covariantJetNormSq (I := I) (M := M) g 2 K ≤ AK ^ 2 := by
    rw [hAKsq]
  have hP :
      covariantJetNormSq (I := I) (M := M) g 2 P ≤ AP ^ 2 := by
    rw [hAPsq]
  have hMid :
      covariantJetNormSq (I := I) (M := M) g 2 Mid ≤
        (Ca * BF * AK) ^ 2 :=
    happ F K BF AK hBF hAK hF hK
  change covariantJetNormSq (I := I) (M := M) g 2
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 P Mid) ≤ B ^ 2
  calc
    _ ≤ (Ca * AP * (Ca * BF * AK)) ^ 2 :=
      happ P Mid AP (Ca * BF * AK) hAP
        (mul_nonneg (mul_nonneg hCa hBF) hAK) hP hMid
    _ = B ^ 2 := by
      dsimp only [B]
      ring

private theorem dagTop_pair
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g U y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gT -
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gU) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, Cc, hρ, hCc, hconn⟩ :=
    connLow_pair (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 4 4 4
  let P : SmoothCcTensor g 4 4 :=
    permCoeff (I := I) (M := M) g Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation
  let JP : ℝ := covariantJetNormSq (I := I) (M := M) g 2 P
  let AP : ℝ := Real.sqrt JP
  let C : ℝ := Ca * AP * (3 * Cc)
  have hJP : 0 ≤ JP := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P
  have hAP : 0 ≤ AP := Real.sqrt_nonneg _
  have hAPsq : AP ^ 2 = JP := by
    simpa only [AP] using Real.sq_sqrt hJP
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let D : SmoothCcTensor g 3 3 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU
  let S : SmoothCcTensor g 4 4 :=
    OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 3 3 D
  have hN : 0 ≤ N := norm_nonneg _
  have hD :
      covariantJetNormSq (I := I) (M := M) g 2 D ≤ (Cc * N) ^ 2 := by
    simpa only [D, N] using hconn T U gT gU hTtie hUtie hT hU
  have hS :
      covariantJetNormSq (I := I) (M := M) g 2 S ≤
        (3 * Cc * N) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 S ≤
        3 * covariantJetNormSq (I := I) (M := M) g 2 D := by
          simpa only [S, hDim, Nat.cast_ofNat] using
            slot_jet_c2 (I := I) (M := M) g 3 3 D
      _ ≤ 3 * (Cc * N) ^ 2 :=
        mul_le_mul_of_nonneg_left hD (by norm_num)
      _ ≤ (3 * Cc * N) ^ 2 := by
        nlinarith [sq_nonneg (Cc * N)]
  have hP :
      covariantJetNormSq (I := I) (M := M) g 2 P ≤ AP ^ 2 := by
    rw [hAPsq]
  have heq :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gT -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gU =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 4 P S := by
    change
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 4 P
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 3 3
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT)) -
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 4 P
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 3 3
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU)) =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 4 P S
    rw [← OperatorField.ccOperatorFieldComp_sub_right, ← OperatorField.Basic.Spectral.slotExtend_sub]
  rw [heq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 4 P S) ≤
      (Ca * AP * (3 * Cc * N)) ^ 2 :=
        happ P S AP (3 * Cc * N) hAP
          (mul_nonneg (mul_nonneg (by norm_num) hCc) hN) hP hS
    _ = (C * N) ^ 2 := by
      dsimp only [C]
      ring

private theorem dagTop_bdd
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (gT : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gT) ≤
          B ^ 2 := by
  obtain ⟨ρ, Bc, hρ, hBc, hconn⟩ :=
    connLow_bdd (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 4 4 4
  let P : SmoothCcTensor g 4 4 :=
    permCoeff (I := I) (M := M) g Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation
  let JP : ℝ := covariantJetNormSq (I := I) (M := M) g 2 P
  let AP : ℝ := Real.sqrt JP
  let B : ℝ := Ca * AP * (3 * Bc)
  have hJP : 0 ≤ JP := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P
  have hAP : 0 ≤ AP := Real.sqrt_nonneg _
  have hAPsq : AP ^ 2 = JP := by
    simpa only [AP] using Real.sq_sqrt hJP
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro T gT hTtie hT
  let D : SmoothCcTensor g 3 3 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT
  let S : SmoothCcTensor g 4 4 :=
    OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 3 3 D
  have hD :
      covariantJetNormSq (I := I) (M := M) g 2 D ≤ Bc ^ 2 := by
    simpa only [D] using hconn T gT hTtie hT
  have hS :
      covariantJetNormSq (I := I) (M := M) g 2 S ≤
        (3 * Bc) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 S ≤
        3 * covariantJetNormSq (I := I) (M := M) g 2 D := by
          simpa only [S, hDim, Nat.cast_ofNat] using
            slot_jet_c2 (I := I) (M := M) g 3 3 D
      _ ≤ 3 * Bc ^ 2 :=
        mul_le_mul_of_nonneg_left hD (by norm_num)
      _ ≤ (3 * Bc) ^ 2 := by
        nlinarith [sq_nonneg Bc]
  have hP :
      covariantJetNormSq (I := I) (M := M) g 2 P ≤ AP ^ 2 := by
    rw [hAPsq]
  change covariantJetNormSq (I := I) (M := M) g 2
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 4 P S) ≤ B ^ 2
  calc
    _ ≤ (Ca * AP * (3 * Bc)) ^ 2 :=
      happ P S AP (3 * Bc) hAP
        (mul_nonneg (by norm_num) hBc) hP hS
    _ = B ^ 2 := rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ricciConnectionDifferenceDerivativeTransposedCoefficient_smul
    (g gm : SmoothRiemannianMetric I M)
    (s : ℝ) (T : SmoothCcTensor g 0 2) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm (s • T) =
      s • DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T := by
  simp only [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient, DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial,
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight, OperatorField.Basic.Spectral.operatorFieldApplication_smul_right,
    RicciLinearization.PalatiniDecomposition.curvatureDecompositionMonomialCoeffField_unitValue_smul]
  module

private lemma ricciRad_composition_sq_factors (a b c n : ℝ) :
    (a * (b * n) * c) ^ 2 = (a * b * c * n) ^ 2 ∧
      (a * b * (c * n)) ^ 2 = (a * b * c * n) ^ 2 := by
  constructor <;> ring

private lemma ricciRad_scaled_sq_bound {J K N : ℝ}
    (h : J ≤ (2 * K * N) ^ 2) :
    (-2 : ℝ) ^ 2 * J ≤ (4 * K * N) ^ 2 := by
  calc
    (-2 : ℝ) ^ 2 * J ≤ 4 * (2 * K * N) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg (-2 : ℝ))
      norm_num at hmul ⊢
      exact hmul
    _ = (4 * K * N) ^ 2 := by ring

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem ricciRad_topOrder_smul
    (g gm : SmoothRiemannianMetric I M) (s : ℝ)
    (T : SmoothCcTensor g 0 2) :
    (-2 * s : ℝ) •
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
          (I := I) (M := M) g gm T =
      (-2 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient
          (I := I) (M := M) g gm (s • T))
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient
          (I := I) (M := M) g gm) := by
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient,
    ricciConnectionDifferenceDerivativeTransposedCoefficient_smul (I := I) (M := M) g gm s T,
    OperatorField.ccOperatorFieldComp_smul_left, smul_smul]

private theorem ricciRad_pair
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2) {δ : ℝ},
        δ < 1 →
        (hTδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ) →
        (hUδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ) →
        (hZδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
          let gmT := metricPerturbationPath (I := I) g T 0 hTδ hZδ s
          let gmU := metricPerturbationPath (I := I) g U 0 hUδ hZδ s
          covariantJetNormSq (I := I) (M := M) g 2
              ((-2 * s : ℝ) •
                  DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gmT T -
                (-2 * s : ℝ) •
                  DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gmU U) ≤
            (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
              (T - U)‖) ^ 2 := by
  obtain ⟨ρd, Cd, hρd, hCd, hdpair⟩ :=
    daTrans_pair_lip (I := I) (M := M) hDim g
  obtain ⟨ρdb, Bd, hρdb, hBd, hdbdd⟩ :=
    daTrans_h2_bdd (I := I) (M := M) hDim g
  obtain ⟨ρg, Cg, hρg, hCg, hgpair⟩ :=
    dagTop_pair (I := I) (M := M) hDim g
  obtain ⟨ρgb, Background, hρgb, hBackground, hgbdd⟩ :=
    dagTop_bdd (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 4 4 2
  let ρ : ℝ := min (min ρd ρdb) (min ρg ρgb)
  let K₁ : ℝ := Ca * Cd * Background
  let K₂ : ℝ := Ca * Bd * Cg
  let C : ℝ := 4 * (K₁ + K₂)
  have hρ : 0 < ρ :=
    lt_min (lt_min hρd hρdb) (lt_min hρg hρgb)
  have hK₁ : 0 ≤ K₁ := mul_nonneg (mul_nonneg hCa hCd) hBackground
  have hK₂ : 0 ≤ K₂ := mul_nonneg (mul_nonneg hCa hBd) hCg
  have hC : 0 ≤ C :=
    mul_nonneg (by norm_num) (add_nonneg hK₁ hK₂)
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U δ hδlt hTδ hUδ hZδ hT hU s hs
  let P : SmoothCcTensor g 0 2 := s • T
  let Q : SmoothCcTensor g 0 2 := s • U
  let gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hTδ hZδ s
  let gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hUδ hZδ s
  let DT : SmoothCcTensor g 4 2 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gmT P
  let DU : SmoothCcTensor g 4 2 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gmU Q
  let GT : SmoothCcTensor g 4 4 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gmT
  let GU : SmoothCcTensor g 4 4 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gmU
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let Q₁ : SmoothCcTensor g 4 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 (DT - DU) GT
  let Q₂ : SmoothCcTensor g 4 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 DU (GT - GU)
  have hN : 0 ≤ N := norm_nonneg _
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hPρ :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ := by
    rw [show P = s • T from rfl, CovariantJet.ccTensorToHs_smul, norm_smul]
    calc
      ‖s‖ * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤
          1 * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ :=
        mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)
      _ ≤ ρ := by
        rw [one_mul]
        exact hT
  have hQρ :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρ := by
    rw [show Q = s • U from rfl, CovariantJet.ccTensorToHs_smul, norm_smul]
    calc
      ‖s‖ * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
          1 * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ :=
        mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)
      _ ≤ ρ := by
        rw [one_mul]
        exact hU
  have hPQ :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have heq : P - Q = s • (T - U) := (smul_sub s T U).symm
    rw [heq, CovariantJet.ccTensorToHs_smul, norm_smul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsabs hN
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδlt hδlt hs
  have hPtie : ∀ (x : M) (v w : TangentSpace I x),
      gmT.inner x v w =
        g.inner x v w + ccTensorBilinSymm (I := I) g P x v w := by
    intro x v w
    simpa only [gmT, P, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g T 0 hTδ hZδ hs_mem x v w
  have hQtie : ∀ (x : M) (v w : TangentSpace I x),
      gmU.inner x v w =
        g.inner x v w + ccTensorBilinSymm (I := I) g Q x v w := by
    intro x v w
    simpa only [gmU, Q, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g U 0 hUδ hZδ hs_mem x v w
  have hρd' : ρ ≤ ρd :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hρdb' : ρ ≤ ρdb :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hρg' : ρ ≤ ρg :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hρgb' : ρ ≤ ρgb :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hDTraw :
      covariantJetNormSq (I := I) (M := M) g 2 (DT - DU) ≤
        (Cd * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (P - Q)‖) ^ 2 := by
    exact hdpair P Q gmT gmU hPtie hQtie
        (hPρ.trans hρd') (hQρ.trans hρd')
  have hDT :
      covariantJetNormSq (I := I) (M := M) g 2 (DT - DU) ≤
        (Cd * N) ^ 2 :=
    hDTraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hCd (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hPQ hCd) 2)
  have hGTraw :
      covariantJetNormSq (I := I) (M := M) g 2 (GT - GU) ≤
        (Cg * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (P - Q)‖) ^ 2 := by
    exact hgpair P Q gmT gmU hPtie hQtie
        (hPρ.trans hρg') (hQρ.trans hρg')
  have hGT :
      covariantJetNormSq (I := I) (M := M) g 2 (GT - GU) ≤
        (Cg * N) ^ 2 :=
    hGTraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hCg (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hPQ hCg) 2)
  have hDU :
      covariantJetNormSq (I := I) (M := M) g 2 DU ≤ Bd ^ 2 := by
    exact hdbdd Q gmU hQtie (hQρ.trans hρdb')
  have hGTend :
      covariantJetNormSq (I := I) (M := M) g 2 GT ≤ Background ^ 2 := by
    exact hgbdd P gmT hPtie (hPρ.trans hρgb')
  have hQ₁ :
      covariantJetNormSq (I := I) (M := M) g 2 Q₁ ≤
        (K₁ * N) ^ 2 := by
    have hraw := happ (DT - DU) GT (Cd * N) Background
      (mul_nonneg hCd hN) hBackground hDT hGTend
    exact (ricciRad_composition_sq_factors Ca Cd Background N).1 ▸ hraw
  have hQ₂ :
      covariantJetNormSq (I := I) (M := M) g 2 Q₂ ≤
        (K₂ * N) ^ 2 := by
    have hraw := happ DU (GT - GU) Bd (Cg * N)
      hBd (mul_nonneg hCg hN) hDU hGT
    exact (ricciRad_composition_sq_factors Ca Bd Cg N).2 ▸ hraw
  have hprod :
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 DT GT -
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 DU GU =
        Q₁ + Q₂ := by
    dsimp only [Q₁, Q₂]
    rw [OperatorField.operatorFieldComposition_sub_left, OperatorField.ccOperatorFieldComp_sub_right]
    exact (sub_add_sub_cancel _ _ _).symm
  have hricT :
      (-2 * s : ℝ) •
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gmT T =
        (-2 : ℝ) •
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 DT GT := by
    exact ricciRad_topOrder_smul (I := I) (M := M) g gmT s T
  have hricU :
      (-2 * s : ℝ) •
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gmU U =
        (-2 : ℝ) •
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 DU GU := by
    exact ricciRad_topOrder_smul (I := I) (M := M) g gmU s U
  have hrad :
      (-2 * s : ℝ) •
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gmT T -
          (-2 * s : ℝ) •
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gmU U =
        (-2 : ℝ) • (Q₁ + Q₂) := by
    rw [hricT, hricU, ← smul_sub, hprod]
  change covariantJetNormSq (I := I) (M := M) g 2
      ((-2 * s : ℝ) •
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gmT T -
        (-2 * s : ℝ) •
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gmU U) ≤
    (C * N) ^ 2
  rw [hrad, jet3_smul_c2]
  have hsum :
      covariantJetNormSq (I := I) (M := M) g 2 (Q₁ + Q₂) ≤
        (2 * (K₁ + K₂) * N) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (Q₁ + Q₂) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 Q₁ +
            covariantJetNormSq (I := I) (M := M) g 2 Q₂) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 Q₁ Q₂
      _ ≤ 2 * ((K₁ * N) ^ 2 + (K₂ * N) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hQ₁ hQ₂) (by norm_num)
      _ ≤ (2 * (K₁ + K₂) * N) ^ 2 := by
        exact DifferentialGeometry.Analysis.two_mul_sq_add_sq_le_sq_two_mul_add_of_nonneg hK₁ hK₂ hN
  exact ricciRad_scaled_sq_bound hsum

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem reindex_jet_c2
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (A : SmoothCcTensor g r s) (ρ : Equiv.Perm (Fin r)) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g r s A ρ) =
      covariantJetNormSq (I := I) (M := M) g 2 A := by
  simp only [covariantJetNormSq, Nat.reduceAdd]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M) g r s A ρ i,
    norm_reindexCoefficientInputSlots_eq (I := I) (M := M) g r (s + i)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem reindex_sub_c2
    (g : SmoothRiemannianMetric I M)
    (A B : SmoothCcTensor g 4 2) (ρ : Equiv.Perm (Fin 4)) :
    Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 (A - B) ρ =
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 A ρ -
        Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 B ρ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    Tensor.reindexCoefficientInputSlots_toSection, Tensor.reindexCoefficientInputSlots_toSection,
    Tensor.reindexCoefficientInputSlots_toSection, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply]
  apply ContinuousLinearMap.ext
  intro D
  rw [sub_apply, Tensor.reindexCoefficientInputSlotsFiber_apply,
    Tensor.reindexCoefficientInputSlotsFiber_apply, Tensor.reindexCoefficientInputSlotsFiber_apply,
    sub_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem pcc_pair_eq
    (g gT gU : SmoothRiemannianMetric I M) :
    Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g gT -
        Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g gU =
      pureTrace (I := I) (M := M) g gT 2 -
        pureTrace (I := I) (M := M) g gU 2 := by
  rw [Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff, Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff,
    pure_eq (I := I) (M := M) g gT,
    pure_eq (I := I) (M := M) g g,
    pure_eq (I := I) (M := M) g gU]
  abel

private noncomputable def pccDiff
    (g gT gU : SmoothRiemannianMetric I M) : SmoothCcTensor g 4 2 :=
  Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g gT -
    Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g gU

private noncomputable def traceDiff
    (g gT gU : SmoothRiemannianMetric I M) : SmoothCcTensor g 4 2 :=
  Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
    (pccDiff (I := I) (M := M) g gT gU) RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm

private noncomputable def ricci2Diff
    (g gT gU : SmoothRiemannianMetric I M) : SmoothCcTensor g 4 2 :=
  let D := pccDiff (I := I) (M := M) g gT gU
  Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 D koszulSlotPerm +
    Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g 4 2
        (Equiv.swap (0 : Fin 2) 1) D) koszulSlotPerm -
    D

private noncomputable def phiDiff
    (g gT gU : SmoothRiemannianMetric I M) : SmoothCcTensor g 4 2 :=
  let H := traceDiff (I := I) (M := M) g gT gU
  Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 H
      (RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermA) +
    Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 H
      (RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermATranspose) -
    ricci2Diff (I := I) (M := M) g gT gU

private theorem sub_base_alg
    {V : Type*} [AddCommGroup V] (A B Z : V) :
    A - B = (A - Z) - (B - Z) := by
  abel

private theorem pair_base_alg
    {V : Type*} [AddCommGroup V] (A B Z : V) :
    (A + A) - (B + B) =
      ((A - Z) + (A - Z)) - ((B - Z) + (B - Z)) := by
  abel

private theorem tri_sub_alg
    {V : Type*} [AddCommGroup V] (A B C D E F : V) :
    (A + B - C) - (D + E - F) =
      (A - D) + (B - E) - (C - F) := by
  abel

private theorem kernel_pair_alg
    {V : Type*} [AddCommGroup V]
    (AT BT AU BU K LT PT RT LU PU RU : V)
    (hT : AT + BT - K = LT + (PT - K) + RT)
    (hU : AU + BU - K = LU + (PU - K) + RU) :
    (AT + BT) - (AU + BU) =
      (LT - LU) + (PT - PU) + (RT - RU) := by
  calc
    (AT + BT) - (AU + BU) =
        (AT + BT - K) - (AU + BU - K) := by abel
    _ = (LT + (PT - K) + RT) -
        (LU + (PU - K) + RU) := by rw [hT, hU]
    _ = (LT - LU) + (PT - PU) + (RT - RU) := by abel

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem metricPrincipalDefect_diff_eq
    (g gT gU : SmoothRiemannianMetric I M) :
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gT -
        deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gU =
      phiDiff (I := I) (M := M) g gT gU := by
  let PT := Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g gT
  let PU := Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g gU
  let D := pccDiff (I := I) (M := M) g gT gU
  let HT := RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g gT
  let HU := RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g gU
  let H0 := RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g g
  let RT := ricciDeTurckPrincipalCoefficient (I := I) (M := M) g gT
  let RU := ricciDeTurckPrincipalCoefficient (I := I) (M := M) g gU
  let R0 := ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g
  have hHT0 : HT - H0 =
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 PT
        RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm := by
    simpa only [HT, H0, PT] using
      RicciDeTurck.Coefficient.traceCoeff_sub_eq (I := I) (M := M) g gT
  have hHU0 : HU - H0 =
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 PU
        RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm := by
    simpa only [HU, H0, PU] using
      RicciDeTurck.Coefficient.traceCoeff_sub_eq (I := I) (M := M) g gU
  have hH : HT - HU =
      traceDiff (I := I) (M := M) g gT gU := by
    rw [sub_base_alg HT HU H0,
      hHT0, hHU0]
    rw [← reindex_sub_c2]
    rfl
  have hRT0 : (RT - R0) + (RT - R0) =
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 PT koszulSlotPerm +
        Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g 4 2
            (Equiv.swap (0 : Fin 2) 1) PT) koszulSlotPerm -
        PT := by
    simpa only [RT, R0, PT] using
      Intrinsic.DeTurck.PrincipalCometric.ricciDeTurckPrincipalCoefficient_sub_add_self_eq_reindex_sum
        (I := I) (M := M) g gT
  have hRU0 : (RU - R0) + (RU - R0) =
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 PU koszulSlotPerm +
        Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g 4 2
            (Equiv.swap (0 : Fin 2) 1) PU) koszulSlotPerm -
        PU := by
    simpa only [RU, R0, PU] using
      Intrinsic.DeTurck.PrincipalCometric.ricciDeTurckPrincipalCoefficient_sub_add_self_eq_reindex_sum
        (I := I) (M := M) g gU
  have hR : (RT + RT) - (RU + RU) =
      ricci2Diff (I := I) (M := M) g gT gU := by
    rw [pair_base_alg RT RU R0,
      hRT0, hRU0]
    dsimp only [ricci2Diff, D, pccDiff]
    rw [reindex_sub_c2, Tensor.rsDomDomCongr_sub, reindex_sub_c2]
    exact tri_sub_alg _ _ _ _ _ _
  calc
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gT -
          deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gU =
        (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 HT
            (RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermA) -
          Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 HU
            (RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermA)) +
        (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 HT
            (RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermATranspose) -
          Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 HU
            (RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermATranspose)) -
        ((RT + RT) - (RU + RU)) := by
      rw [deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g gT,
        deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g gU]
      dsimp only [HT, HU, RT, RU]
      exact tri_sub_alg _ _ _ _ _ _
    _ =
        Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 (HT - HU)
            (RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermA) +
          Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 (HT - HU)
            (RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermATranspose) -
          ((RT + RT) - (RU + RU)) := by
      rw [reindex_sub_c2, reindex_sub_c2]
    _ = phiDiff (I := I) (M := M) g gT gU := by
      rw [hH, hR]
      rfl

private theorem metricPrincipalDefect_pair_lip
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g U y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gT -
              deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gU) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, Ct, hρ, hCt, htrace⟩ :=
    exists_deTurckLieTraceTwoFour_pairing_h2_lipschitz_bound (I := I) (M := M) hDim g
  let C : ℝ := 6 * Ct
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hCt
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  let D := pccDiff (I := I) (M := M) g gT gU
  let Hc := traceDiff (I := I) (M := M) g gT gU
  let A := Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 Hc
    (RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermA)
  let B := Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 Hc
    (RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermATranspose)
  let R1 := Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 D koszulSlotPerm
  let R2 := Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
    (Tensor.rsDomDomCongrSection (I := I) (M := M) g 4 2
      (Equiv.swap (0 : Fin 2) 1) D) koszulSlotPerm
  let R := R1 + R2 - D
  let N := ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hD :
      covariantJetNormSq (I := I) (M := M) g 2 D ≤ (Ct * N) ^ 2 := by
    have h := (htrace T U gT gU hTtie hUtie hT hU).1
    dsimp only [D, pccDiff]
    rw [pcc_pair_eq (I := I) (M := M) g gT gU]
    simpa only [N] using h
  have hHc :
      covariantJetNormSq (I := I) (M := M) g 2 Hc =
        covariantJetNormSq (I := I) (M := M) g 2 D := by
    dsimp only [Hc, traceDiff]
    exact reindex_jet_c2 (I := I) (M := M) g 4 2 D RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm
  have hA :
      covariantJetNormSq (I := I) (M := M) g 2 A =
        covariantJetNormSq (I := I) (M := M) g 2 D := by
    dsimp only [A]
    rw [reindex_jet_c2, hHc]
  have hB :
      covariantJetNormSq (I := I) (M := M) g 2 B =
        covariantJetNormSq (I := I) (M := M) g 2 D := by
    dsimp only [B]
    rw [reindex_jet_c2, hHc]
  have hR1 :
      covariantJetNormSq (I := I) (M := M) g 2 R1 =
        covariantJetNormSq (I := I) (M := M) g 2 D := by
    exact reindex_jet_c2 (I := I) (M := M) g 4 2 D koszulSlotPerm
  have hR2 :
      covariantJetNormSq (I := I) (M := M) g 2 R2 =
        covariantJetNormSq (I := I) (M := M) g 2 D := by
    dsimp only [R2]
    rw [reindex_jet_c2, rsperm_jet_c2]
  have hAB :
      covariantJetNormSq (I := I) (M := M) g 2 (A + B) ≤
        4 * covariantJetNormSq (I := I) (M := M) g 2 D := by
    calc
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 A +
          covariantJetNormSq (I := I) (M := M) g 2 B) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 A B
      _ = 4 * covariantJetNormSq (I := I) (M := M) g 2 D := by
        rw [hA, hB]
        ring
  have hR12 :
      covariantJetNormSq (I := I) (M := M) g 2 (R1 + R2) ≤
        4 * covariantJetNormSq (I := I) (M := M) g 2 D := by
    calc
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 R1 +
          covariantJetNormSq (I := I) (M := M) g 2 R2) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 R1 R2
      _ = 4 * covariantJetNormSq (I := I) (M := M) g 2 D := by
        rw [hR1, hR2]
        ring
  have hR :
      covariantJetNormSq (I := I) (M := M) g 2 R ≤
        10 * covariantJetNormSq (I := I) (M := M) g 2 D := by
    dsimp only [R]
    calc
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 (R1 + R2) +
          covariantJetNormSq (I := I) (M := M) g 2 D) :=
        jet3_sub_c2 (I := I) (M := M) g (R1 + R2) D
      _ ≤ 2 * (4 * covariantJetNormSq (I := I) (M := M) g 2 D +
          covariantJetNormSq (I := I) (M := M) g 2 D) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hR12 le_rfl) (by norm_num)
      _ = 10 * covariantJetNormSq (I := I) (M := M) g 2 D := by ring
  rw [metricPrincipalDefect_diff_eq (I := I) (M := M) g gT gU]
  change covariantJetNormSq (I := I) (M := M) g 2 (A + B - R) ≤
    (C * N) ^ 2
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (A + B - R) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 (A + B) +
          covariantJetNormSq (I := I) (M := M) g 2 R) :=
      jet3_sub_c2 (I := I) (M := M) g (A + B) R
    _ ≤ 2 * (4 * covariantJetNormSq (I := I) (M := M) g 2 D +
        10 * covariantJetNormSq (I := I) (M := M) g 2 D) :=
      mul_le_mul_of_nonneg_left (add_le_add hAB hR) (by norm_num)
    _ = 28 * covariantJetNormSq (I := I) (M := M) g 2 D := by ring
    _ ≤ 28 * (Ct * N) ^ 2 :=
      mul_le_mul_of_nonneg_left hD (by norm_num)
    _ ≤ (C * N) ^ 2 := by
      dsimp only [C]
      nlinarith [mul_nonneg hCt hN]

noncomputable def secondOrderCoefficientPathKernel
    (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (hTδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hZδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    ℝ → SmoothCcTensor g 4 2 :=
  fun s =>
    Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop (I := I) (M := M) g T hTδ hZδ s +
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g T hTδ hZδ s

theorem secondOrderCoefficientPathKernel_joint
    (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδlt : δ < 1)
    (hTδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hZδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 4
      (secondOrderCoefficientPathKernel (I := I) (M := M) g T hTδ hZδ)
      (δ := δ) (δ' := δ) := by
  exact RicciLinearization.CovariantJetDecomposition.covariantJetJoint_add (I := I) (M := M) g _ _
    (Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop_joint (I := I) (M := M)
      g T hδlt hTδ hZδ)
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.selfTop_joint (I := I) (M := M)
      g T hTδ hZδ)

omit [I.Boundaryless] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private theorem secondOrderCoefficientPathKernel_pair_eq
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) {δ : ℝ}
    (hTδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hUδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hZδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    let gmT := metricPerturbationPath (I := I) g T 0 hTδ hZδ s
    let gmU := metricPerturbationPath (I := I) g U 0 hUδ hZδ s
    secondOrderCoefficientPathKernel (I := I) (M := M) g T hTδ hZδ s -
        secondOrderCoefficientPathKernel (I := I) (M := M) g U hUδ hZδ s =
      (Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g T hTδ hZδ s -
          Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g U hUδ hZδ s) +
        (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gmT -
          deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gmU) +
        ((-2 * s : ℝ) •
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gmT T -
          (-2 * s : ℝ) •
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gmU U) := by
  dsimp only
  apply kernel_pair_alg
    (K := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)
  · exact DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.topKernel_eq
      (I := I) (M := M) g T hTδ hZδ s
  · exact DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.topKernel_eq
      (I := I) (M := M) g U hUδ hZδ s

noncomputable def secondOrderCoefficientDifference
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδlt : δ < 1)
    (hTδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hUδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hZδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 4 2 :=
  Tensor.CovGrad.Parametric.pathIntegralCoeffField (I := I) (M := M) g 4 2
    (fun s =>
      secondOrderCoefficientPathKernel (I := I) (M := M) g T hTδ hZδ s -
        secondOrderCoefficientPathKernel (I := I) (M := M) g U hUδ hZδ s)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ))
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδlt hδlt)
    (RicciLinearization.CovariantJetDecomposition.covariantJetJoint_sub (I := I) (M := M) g _ _
      (secondOrderCoefficientPathKernel_joint (I := I) (M := M)
        g T hδlt hTδ hZδ)
      (secondOrderCoefficientPathKernel_joint (I := I) (M := M)
        g U hδlt hUδ hZδ))

theorem lowerScaleActionCoefficients_secondOrderCoefficient_sub
    (g g_bg : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδlt : δ < 1)
    (hTδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hUδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hZδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M)
        g g_bg T hδlt hTδ hZδ).secondOrderCoefficient -
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M)
          g g_bg U hδlt hUδ hZδ).secondOrderCoefficient =
      secondOrderCoefficientDifference (I := I) (M := M)
        g T U hδlt hTδ hUδ hZδ := by
  classical
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.secondOrderCoefficient_eq, DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.secondOrderCoefficient_eq]
  apply cc_toFun_ext (I := I) (M := M) g
  funext x
  have hsub : ∀ a b : TensorRSSpace 4 2 I x,
      TensorRSSpace.toModel (a - b) =
        TensorRSSpace.toModel a - TensorRSSpace.toModel b :=
    fun a b => (tensorRSSpaceContinuousLinearEquiv (I := I) 4 2 x).map_sub a b
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain (δ := δ) (δ' := δ) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδlt hδlt
  have hRTcont :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 4 2
      (Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop (I := I) (M := M) g T hTδ hZδ)
      (metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop_joint (I := I) (M := M)
        g T hδlt hTδ hZδ) x
  have hRUcont :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 4 2
      (Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop (I := I) (M := M) g U hUδ hZδ)
      (metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop_joint (I := I) (M := M)
        g U hδlt hUδ hZδ) x
  have hSTcont :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 4 2
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g T hTδ hZδ)
      (metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.selfTop_joint (I := I) (M := M)
        g T hTδ hZδ) x
  have hSUcont :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 4 2
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g U hUδ hZδ)
      (metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.selfTop_joint (I := I) (M := M)
        g U hUδ hZδ) x
  have hRTint : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop (I := I) (M := M)
          g T hTδ hZδ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (hRTcont.mono hSI).intervalIntegrable
  have hRUint : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop (I := I) (M := M)
          g U hUδ hZδ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (hRUcont.mono hSI).intervalIntegrable
  have hSTint : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M)
          g T hTδ hZδ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (hSTcont.mono hSI).intervalIntegrable
  have hSUint : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M)
          g U hUδ hZδ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (hSUcont.mono hSI).intervalIntegrable
  simp only [SmoothCcTensor.toFun_apply, DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.selfTopInt,
    Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTopInt, secondOrderCoefficientDifference,
    secondOrderCoefficientPathKernel, Tensor.CovGrad.Parametric.pathIntegralCoeffField_toModel,
    SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
    Pi.add_apply, Pi.sub_apply, TensorRSSpace.toModel_add,
    hsub]
  have hAddT := intervalIntegral.integral_add hRTint hSTint
  have hAddU := intervalIntegral.integral_add hRUint hSUint
  have hSub := intervalIntegral.integral_sub
    (hRTint.add hSTint) (hRUint.add hSUint)
  have hPair := congrArg₂
    (fun a b : TensorRSModel 4 2 ℝ E => a - b)
    hAddT.symm hAddU.symm
  calc
    _ = ((∫ s : ℝ in 0..1,
            TensorRSSpace.toModel
              ((Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop (I := I) (M := M)
                g T hTδ hZδ s).toSection x)) +
          (∫ s : ℝ in 0..1,
            TensorRSSpace.toModel
              ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M)
                g T hTδ hZδ s).toSection x))) -
        ((∫ s : ℝ in 0..1,
            TensorRSSpace.toModel
              ((Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop (I := I) (M := M)
                g U hUδ hZδ s).toSection x)) +
          (∫ s : ℝ in 0..1,
            TensorRSSpace.toModel
              ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M)
                g U hUδ hZδ s).toSection x))) := by
      exact sub_sub_sub_cancel_right _ _ (_ : TensorRSModel 4 2 ℝ E)
    _ = _ := hPair.trans hSub.symm

private theorem kernel_h2_lip
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2) {δ : ℝ},
        δ < 1 →
        (hTδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ) →
        (hUδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ) →
        (hZδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
          covariantJetNormSq (I := I) (M := M) g 2
              (secondOrderCoefficientPathKernel (I := I) (M := M)
                  g T hTδ hZδ s -
                secondOrderCoefficientPathKernel (I := I) (M := M)
                  g U hUδ hZδ s) ≤
            (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
              (T - U)‖) ^ 2 := by
  obtain ⟨ρl, Cl, hρl, hCl, hlie⟩ :=
    lieSecondOrderExpansion_pairing_lipschitz_bound (I := I) (M := M) hDim g
  obtain ⟨ρp, Cp, hρp, hCp, hphi⟩ :=
    metricPrincipalDefect_pair_lip (I := I) (M := M) hDim g
  obtain ⟨ρr, Cr, hρr, hCr, hricci⟩ :=
    ricciRad_pair (I := I) (M := M) hDim g
  let ρ : ℝ := min (min ρl ρp) ρr
  let K : ℝ := Cl + Cp + Cr
  let C : ℝ := 4 * K
  have hρ : 0 < ρ := lt_min (lt_min hρl hρp) hρr
  have hK : 0 ≤ K := add_nonneg (add_nonneg hCl hCp) hCr
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hK
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U δ hδlt hTδ hUδ hZδ hT hU s hs
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let P : SmoothCcTensor g 0 2 := s • T
  let Q : SmoothCcTensor g 0 2 := s • U
  let gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hTδ hZδ s
  let gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hUδ hZδ s
  let L : SmoothCcTensor g 4 2 :=
    Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g T hTδ hZδ s -
      Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g U hUδ hZδ s
  let Φ : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gmT -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gmU
  let R : SmoothCcTensor g 4 2 :=
    (-2 * s : ℝ) •
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gmT T -
      (-2 * s : ℝ) •
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gmU U
  have hN : 0 ≤ N := norm_nonneg _
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδlt hδlt hs
  have hPtie : ∀ (x : M) (v w : TangentSpace I x),
      gmT.inner x v w =
        g.inner x v w + ccTensorBilinSymm (I := I) g P x v w := by
    intro x v w
    simpa only [gmT, P, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g T 0 hTδ hZδ hs_mem x v w
  have hQtie : ∀ (x : M) (v w : TangentSpace I x),
      gmU.inner x v w =
        g.inner x v w + ccTensorBilinSymm (I := I) g Q x v w := by
    intro x v w
    simpa only [gmU, Q, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g U 0 hUδ hZδ hs_mem x v w
  have hPnorm :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρp := by
    rw [show P = s • T from rfl, CovariantJet.ccTensorToHs_smul, norm_smul]
    calc
      ‖s‖ * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤
          1 * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ :=
        mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)
      _ ≤ ρ := by simpa using hT
      _ ≤ ρp := (min_le_left _ _).trans (min_le_right _ _)
  have hQnorm :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρp := by
    rw [show Q = s • U from rfl, CovariantJet.ccTensorToHs_smul, norm_smul]
    calc
      ‖s‖ * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
          1 * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ :=
        mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)
      _ ≤ ρ := by simpa using hU
      _ ≤ ρp := (min_le_left _ _).trans (min_le_right _ _)
  have hPQ :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have heq : P - Q = s • (T - U) := by
      dsimp only [P, Q]
      module
    rw [heq, CovariantJet.ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs hN).trans (by simp)
  have hL : covariantJetNormSq (I := I) (M := M) g 2 L ≤ (Cl * N) ^ 2 := by
    simpa only [L, N] using
      hlie T U hδlt hTδ hUδ hZδ
        (hT.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (hU.trans ((min_le_left _ _).trans (min_le_left _ _))) hs
  have hΦraw :
      covariantJetNormSq (I := I) (M := M) g 2 Φ ≤
        (Cp * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (P - Q)‖) ^ 2 := by
    simpa only [Φ] using
      hphi P Q gmT gmU hPtie hQtie hPnorm hQnorm
  have hΦ : covariantJetNormSq (I := I) (M := M) g 2 Φ ≤ (Cp * N) ^ 2 :=
    hΦraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hCp (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hPQ hCp) 2)
  have hR : covariantJetNormSq (I := I) (M := M) g 2 R ≤ (Cr * N) ^ 2 := by
    simpa only [R, gmT, gmU, N] using
      hricci T U hδlt hTδ hUδ hZδ
        (hT.trans (min_le_right _ _))
        (hU.trans (min_le_right _ _)) hs
  have hClK : Cl * N ≤ K * N := by
    apply mul_le_mul_of_nonneg_right _ hN
    dsimp only [K]
    linarith
  have hCpK : Cp * N ≤ K * N := by
    apply mul_le_mul_of_nonneg_right _ hN
    dsimp only [K]
    linarith
  have hCrK : Cr * N ≤ K * N := by
    apply mul_le_mul_of_nonneg_right _ hN
    dsimp only [K]
    linarith
  have hL' : covariantJetNormSq (I := I) (M := M) g 2 L ≤ (K * N) ^ 2 :=
    hL.trans (pow_le_pow_left₀ (mul_nonneg hCl hN) hClK 2)
  have hΦ' : covariantJetNormSq (I := I) (M := M) g 2 Φ ≤ (K * N) ^ 2 :=
    hΦ.trans (pow_le_pow_left₀ (mul_nonneg hCp hN) hCpK 2)
  have hR' : covariantJetNormSq (I := I) (M := M) g 2 R ≤ (K * N) ^ 2 :=
    hR.trans (pow_le_pow_left₀ (mul_nonneg hCr hN) hCrK 2)
  rw [secondOrderCoefficientPathKernel_pair_eq (I := I) (M := M)
    g T U hTδ hUδ hZδ s]
  change covariantJetNormSq (I := I) (M := M) g 2 (L + Φ + R) ≤ (C * N) ^ 2
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (L + Φ + R) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 (L + Φ) +
          covariantJetNormSq (I := I) (M := M) g 2 R) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 (L + Φ) R
    _ ≤ 2 * (2 * (covariantJetNormSq (I := I) (M := M) g 2 L +
          covariantJetNormSq (I := I) (M := M) g 2 Φ) +
        covariantJetNormSq (I := I) (M := M) g 2 R) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add
          (covariantJetNormSq_add_le (I := I) (M := M) g 2 L Φ) le_rfl)
        (by norm_num)
    _ ≤ 2 * (2 * ((K * N) ^ 2 + (K * N) ^ 2) +
        (K * N) ^ 2) := by
      gcongr
    _ = 10 * (K * N) ^ 2 := by ring
    _ ≤ (4 * K * N) ^ 2 := ten_mul_sq_le_four_mul_sq K N
    _ = (C * N) ^ 2 := by
      dsimp only [C]

private theorem secondOrderCoefficientDifference_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2) {δ : ℝ},
        (hδlt : δ < 1) →
        (hTδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ) →
        (hUδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ) →
        (hZδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (secondOrderCoefficientDifference (I := I) (M := M)
              g T U (δ := δ) hδlt hTδ hUδ hZδ) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hkernel⟩ :=
    kernel_h2_lip (I := I) (M := M) hDim g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U δ hδlt hTδ hUδ hZδ hT hU
  let Φ : ℝ → SmoothCcTensor g 4 2 := fun s =>
    secondOrderCoefficientPathKernel (I := I) (M := M) g T hTδ hZδ s -
      secondOrderCoefficientPathKernel (I := I) (M := M) g U hUδ hZδ s
  let S : Set ℝ := metricPerturbationPathDomain (δ := δ) (δ' := δ)
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hCN : 0 ≤ C * N := mul_nonneg hC hN
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    dsimp only [S]
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδlt hδlt
  have hjoint :
      RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 4 Φ
        (δ := δ) (δ' := δ) := by
    dsimp only [Φ]
    exact RicciLinearization.CovariantJetDecomposition.covariantJetJoint_sub (I := I) (M := M) g _ _
      (secondOrderCoefficientPathKernel_joint (I := I) (M := M)
        g T hδlt hTδ hZδ)
      (secondOrderCoefficientPathKernel_joint (I := I) (M := M)
        g U hδlt hUδ hZδ)
  have hpath := Tensor.CovGrad.Parametric.path_jetL2_le (I := I) (M := M)
    g 4 2 2 Φ S metricPerturbationPathDomain_isOpen hSI hjoint
    (B := C * N)
    (fun s hs => by
      simpa only [Φ, covariantJetNormSq, Nat.reduceAdd, N] using
        hkernel T U hδlt hTδ hUδ hZδ hT hU hs)
  simpa only [covariantJetNormSq, secondOrderCoefficientDifference, Φ, S, N, Nat.reduceAdd] using hpath

theorem secondOrderCoefficient_pairing_lipschitz_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2) {δ : ℝ},
        (hδlt : δ < 1) →
        (hTδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ) →
        (hUδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ) →
        (hZδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        let AT := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M)
          g g_bg T hδlt hTδ hZδ
        let AU := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M)
          g g_bg U hδlt hUδ hZδ
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x
              ((AT.secondOrderCoefficient - AU.secondOrderCoefficient).toSection x) ≤
            (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
              (T - U)‖) ^ 2) ∧
        covariantJetNormSq (I := I) (M := M) g 2 (AT.secondOrderCoefficient - AU.secondOrderCoefficient) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C0, hρ, hC0, hdiff⟩ :=
    secondOrderCoefficientDifference_h2_bound (I := I) (M := M) hDim g
  obtain ⟨Cpt, hCpt, hpoint⟩ :=
    jet3_fiber_c2 (I := I) (M := M) hDim g 4 2
  let C : ℝ := (Cpt + 1) * C0
  have hC : 0 ≤ C :=
    mul_nonneg (add_nonneg hCpt (by norm_num)) hC0
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U δ hδlt hTδ hUδ hZδ hT hU
  dsimp only
  let D : SmoothCcTensor g 4 2 :=
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M)
        g g_bg T hδlt hTδ hZδ).secondOrderCoefficient -
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M)
        g g_bg U hδlt hUδ hZδ).secondOrderCoefficient
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hD_eq :
      D = secondOrderCoefficientDifference (I := I) (M := M)
        g T U hδlt hTδ hUδ hZδ := by
    exact lowerScaleActionCoefficients_secondOrderCoefficient_sub (I := I) (M := M)
      g g_bg T U hδlt hTδ hUδ hZδ
  have hDjet0 :
      covariantJetNormSq (I := I) (M := M) g 2 D ≤ (C0 * N) ^ 2 := by
    rw [hD_eq]
    simpa only [N] using
      hdiff T U hδlt hTδ hUδ hZδ hT hU
  have hC0C : C0 ≤ C := by
    dsimp only [C]
    calc
      C0 = 1 * C0 := by ring
      _ ≤ (Cpt + 1) * C0 :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hCpt) hC0
  have hptC : Cpt * C0 ≤ C := by
    dsimp only [C]
    ring_nf
    exact le_add_of_nonneg_right hC0
  have hjet :
      covariantJetNormSq (I := I) (M := M) g 2 D ≤ (C * N) ^ 2 :=
    hDjet0.trans
      (pow_le_pow_left₀ (mul_nonneg hC0 hN)
        (mul_le_mul_of_nonneg_right hC0C hN) 2)
  refine ⟨?_, ?_⟩
  · intro x
    calc
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          (D.toSection x) ≤
        Cpt ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 D :=
          hpoint D x
      _ ≤ Cpt ^ 2 * (C0 * N) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hDjet0)
          (sq_nonneg Cpt)
      _ = (Cpt * C0 * N) ^ 2 := by ring
      _ ≤ (C * N) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg (mul_nonneg hCpt hC0) hN)
          (mul_le_mul_of_nonneg_right hptC hN) 2
  · simpa only [D, N] using hjet

theorem secondOrderAction_pairing_lipschitz_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2) {δ : ℝ},
        (hδlt : δ < 1) →
        (hTδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ) →
        (hUδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ) →
        (hZδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        let AT := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M)
          g g_bg T hδlt hTδ hZδ
        let AU := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M)
          g g_bg U hδlt hUδ hZδ
        ‖AT.secondOrderActionFourthToSecondOrder (I := I) (M := M) -
            AU.secondOrderActionFourthToSecondOrder (I := I) (M := M)‖ ≤
          C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖ ∧
        ‖AT.secondOrderActionThirdToFirstOrder (I := I) (M := M) -
            AU.secondOrderActionThirdToFirstOrder (I := I) (M := M)‖ ≤
          C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖ := by
  obtain ⟨ρ, C2, hρ, hC2, hc2⟩ :=
    secondOrderCoefficient_pairing_lipschitz_bound (I := I) (M := M) hDim g g_bg
  obtain ⟨Ca, hCa, ha2⟩ :=
    LowRegularity.Action.secondOrderAction_sobolev_extension_difference_bound (I := I) (M := M) hDim g
  let C : ℝ := Ca * C2
  have hC : 0 ≤ C := mul_nonneg hCa hC2
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U δ hδlt hTδ hUδ hZδ hT hU
  dsimp only
  let AT : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M)
      g g_bg T hδlt hTδ hZδ
  let AU : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M)
      g g_bg U hδlt hUδ hZδ
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  obtain ⟨hpoint, hjet⟩ :=
    hc2 T U hδlt hTδ hUδ hZδ hT hU
  have hR : 0 ≤ C2 * N := mul_nonneg hC2 hN
  obtain ⟨hHi, hLo⟩ :=
    ha2 AT AU (C2 * N) hR
      (by simpa only [AT, AU, N] using hpoint)
      (by simpa only [AT, AU, N] using hjet)
  refine ⟨hHi.trans_eq ?_, hLo.trans_eq ?_⟩
  · dsimp only [C]
    ring
  · dsimp only [C]
    ring



theorem connLow_pair_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g U y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hlip⟩ :=
    connLow_pair (I := I) (M := M) hDim g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  simpa only [covariantJetNormSq, Nat.reduceAdd] using
    hlip T U gT gU hTtie hUtie hT hU

theorem low_connection_coefficient_sobolev_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (gT : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT) ≤ B ^ 2 := by
  obtain ⟨ρ, B, hρ, hB, hbdd⟩ :=
    connLow_bdd (I := I) (M := M) hDim g
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro T gT hTtie hT
  simpa only [covariantJetNormSq, Nat.reduceAdd] using
    hbdd T gT hTtie hT



end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Coefficients

end
