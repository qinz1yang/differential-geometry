module

public import DifferentialGeometry.Analysis.Estimates.ProductBounds
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.PreHilbert
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CovariantDerivativeTerm
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Equivalence
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Coefficient.L2JetBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.ComparisonEndomorphismCovariantDerivative
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.InverseMetricDifferenceCoefficient
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.InverseMetricDifferenceCoefficientLipschitz
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.PairTrace
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.OperatorFieldCompositionSobolevBounds
public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Iterated
public import DifferentialGeometry.Geometry.Connection.OperatorField.Basic
public import DifferentialGeometry.Geometry.Connection.OperatorField.Defs
public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Defs
public import DifferentialGeometry.Geometry.Operator.Tensor.CoefficientReindexing
public import DifferentialGeometry.Geometry.Operator.Tensor.SlotPassZero
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Evaluation
public import DifferentialGeometry.Geometry.TensorField.SlotSubstitution
public import Mathlib.Algebra.Order.GroupWithZero.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev


open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Metric.Contraction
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

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem insertSucc_eq_c2
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (s + 1) Λ =
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g (s + 2) (s + 2)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g (s + 2) (s + 2)
          (Equiv.swap (0 : Fin (s + 2)) 1)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s + 1) (s + 1)
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)))
        (Equiv.swap (0 : Fin (s + 2)) 1) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (s + 1) Λ).toSection x) D) m =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g (s + 2) (s + 2)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g (s + 2) (s + 2)
            (Equiv.swap (0 : Fin (s + 2)) 1)
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s + 1) (s + 1)
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)))
          (Equiv.swap (0 : Fin (s + 2)) 1)).toSection x) D) m
  rw [Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection, slotInsertEndoFib_apply_eval]
  rw [Tensor.reindexCoefficientInputSlots_toSection, Tensor.reindexCoefficientInputSlotsFiber_apply,
    Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply, OperatorField.Defs.Spectral.slotExtend_toSection]
  rw [show (fun k : Fin (s + 2) =>
      m ((Equiv.swap (0 : Fin (s + 2)) 1) k)) =
    Fin.cons (m 1) (fun j : Fin (s + 1) =>
      m ((Equiv.swap (0 : Fin (s + 2)) 1) (Fin.succ j))) from by
        funext k
        refine Fin.cases ?_ (fun j => ?_) k
        · simp only [Fin.cons_zero, Equiv.swap_apply_left]
        · simp only [Fin.cons_succ]]
  rw [DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.slotExtendFib_apply_eval]
  rw [Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection, slotInsertEndoFib_apply_eval,
    Multilinear.Bundle.tensor0S_curry_toModel_apply,
    Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  have hswap :
      (Equiv.swap (0 : Fin (s + 2)) 1) (Fin.succ (0 : Fin (s + 1))) = 0 := by
    rw [show (Fin.succ (0 : Fin (s + 1)) : Fin (s + 2)) = 1 from rfl,
      Equiv.swap_apply_right]
  rw [hswap]
  congr 1
  funext k
  refine Fin.cases ?_ (fun k₁ => ?_) k
  · rw [Equiv.swap_apply_left,
      show (1 : Fin (s + 2)) = Fin.succ (0 : Fin (s + 1)) from rfl,
      Fin.cons_succ, Function.update_self, Function.update_self]
  · refine Fin.cases ?_ (fun k₂ => ?_) k₁
    · have h10 : (1 : Fin (s + 2)) ≠ 0 := by
        rw [show (1 : Fin (s + 2)) =
          Fin.succ (0 : Fin (s + 1)) from rfl]
        exact Fin.succ_ne_zero _
      rw [show (Fin.succ (0 : Fin (s + 1)) : Fin (s + 2)) = 1 from rfl,
        Function.update_of_ne h10, Equiv.swap_apply_right, Fin.cons_zero]
    · have hne0 : (Fin.succ (Fin.succ k₂) : Fin (s + 2)) ≠ 0 :=
        Fin.succ_ne_zero _
      have hne1 : (Fin.succ (Fin.succ k₂) : Fin (s + 2)) ≠ 1 := by
        rw [show (1 : Fin (s + 2)) =
          Fin.succ (0 : Fin (s + 1)) from rfl]
        exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
      rw [Function.update_of_ne hne0,
        Equiv.swap_apply_of_ne_of_ne hne0 hne1, Fin.cons_succ,
        Function.update_of_ne (Fin.succ_ne_zero k₂)]
      change m (Fin.succ (Fin.succ k₂)) =
        m ((Equiv.swap (0 : Fin (s + 2)) 1)
          (Fin.succ (Fin.succ k₂)))
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]

omit [I.Boundaryless] in
private theorem insertSucc_iteratedCovGrad_sq
    (g : SmoothRiemannianMetric I M) (s i : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 2) (s + 2) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (s + 1) Λ)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) *
        ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)‖ ^ 2 := by
  let F : M → ℝ := fun x =>
    (Module.finrank ℝ E : ℝ) *
      riemannianFiberNormSq (I := I) (M := M) g
        (s + 1) ((s + 1) + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)).toSection x)
  have hF : MeasureTheory.Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g (s + 1) ((s + 1) + i)
      (CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ))).const_mul _
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g
          (s + 2) ((s + 2) + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g (s + 2) (s + 2) i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (s + 1) Λ)).toSection x) ≤
        F x := by
    intro x
    have heq :
        riemannianFiberNormSq (I := I) (M := M) g
            (s + 2) ((s + 2) + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g (s + 2) (s + 2) i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g
                (s + 1) Λ)).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g
            (s + 2) ((s + 2) + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g (s + 2) (s + 2) i
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s + 1) (s + 1)
                (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ))).toSection x) := by
      rw [insertSucc_eq_c2 (I := I) (M := M) g s Λ]
      simpa only [Nat.add_assoc] using
        riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq
          (I := I) (M := M) g (s + 2) (s + 2)
          (Equiv.swap (0 : Fin (s + 2)) 1)
          (Equiv.swap (0 : Fin (s + 2)) 1)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s + 1) (s + 1)
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)) i x
    rw [heq]
    simpa only [F, Nat.add_assoc] using
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
        (I := I) (M := M) g (s + 1) (s + 1)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ) i x
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g (s + 2) ((s + 2) + i)
    (CovariantGradient.iteratedCovGrad (I := I) g (s + 2) (s + 2) i
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (s + 1) Λ))
    F hF hpt
  have hint :
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g
          (s + 1) ((s + 1) + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g (s + 1) ((s + 1) + i)]
  dsimp only [F] at hsq
  rw [MeasureTheory.integral_const_mul, hint] at hsq
  exact hsq

omit [I.Boundaryless] in
theorem covariantJetNormSq_endoSlotZeroCcTensor_succ_le
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (s + 1) Λ) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ) := by
  simp only [covariantJetNormSq, Nat.reduceAdd]
  calc
    (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 2) (s + 2) j
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (s + 1) Λ)‖ ^ 2) ≤
      ∑ j ∈ Finset.range 3, (Module.finrank ℝ E : ℝ) *
        ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) j
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)‖ ^ 2 := by
        exact Finset.sum_le_sum fun j _ =>
          insertSucc_iteratedCovGrad_sq (I := I) (M := M) g s j Λ
    _ = (Module.finrank ℝ E : ℝ) *
        ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) j
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)‖ ^ 2 := by
      rw [Finset.mul_sum]

omit [I.Boundaryless] in
private theorem insert3_jet_c2
    (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3 Λ) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ) := by
  have hfr : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3 Λ) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2 Λ) :=
      covariantJetNormSq_endoSlotZeroCcTensor_succ_le (I := I) (M := M) g 2 Λ
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          covariantJetNormSq (I := I) (M := M) g 2
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ)) :=
      mul_le_mul_of_nonneg_left
        (covariantJetNormSq_endoSlotZeroCcTensor_succ_le (I := I) (M := M) g 1 Λ) hfr
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ) := by ring

omit [I.Boundaryless] in
private theorem insert5_jet_c2
    (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 5 Λ) ≤
      (Module.finrank ℝ E : ℝ) ^ 4 *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ) := by
  have hfr : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 5 Λ) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 4 Λ) :=
      covariantJetNormSq_endoSlotZeroCcTensor_succ_le (I := I) (M := M) g 4 Λ
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          covariantJetNormSq (I := I) (M := M) g 2
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3 Λ)) :=
      mul_le_mul_of_nonneg_left
        (covariantJetNormSq_endoSlotZeroCcTensor_succ_le (I := I) (M := M) g 3 Λ) hfr
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3 Λ) := by ring
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
        ((Module.finrank ℝ E : ℝ) ^ 2 *
          covariantJetNormSq (I := I) (M := M) g 2
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ)) := by
      exact mul_le_mul_of_nonneg_left
        (insert3_jet_c2 (I := I) (M := M) g Λ)
        (sq_nonneg _)
    _ = (Module.finrank ℝ E : ℝ) ^ 4 *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ) := by ring

theorem exists_deTurckLieTraceTwoFour_pairing_h2_lipschitz_bound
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
            (pureTrace (I := I) (M := M) g gT 2 -
              pureTrace (I := I) (M := M) g gU 2) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
            (pureTrace (I := I) (M := M) g gT 4 -
              pureTrace (I := I) (M := M) g gU 4) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  classical
  obtain ⟨ρ, Cinv, hρ, hCinv, hinv⟩ :=
    invCoeff_h2_lip (I := I) (M := M) hDim g
  obtain ⟨C₂, hC₂, happ₂⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 4 4 2
  obtain ⟨C₄, hC₄, happ₄⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 6 6 4
  let F₂ : SmoothCcTensor g 4 2 :=
    cometricDoubleTraceField (I := I) g 2
  let F₄ : SmoothCcTensor g 6 4 :=
    cometricDoubleTraceField (I := I) g 4
  let J₂ : ℝ := covariantJetNormSq (I := I) (M := M) g 2 F₂
  let J₄ : ℝ := covariantJetNormSq (I := I) (M := M) g 2 F₄
  let A₂ : ℝ := Real.sqrt J₂
  let A₄ : ℝ := Real.sqrt J₄
  let K₂ : ℝ := C₂ * A₂ * (3 * Cinv)
  let K₄ : ℝ := C₄ * A₄ * (9 * Cinv)
  let C : ℝ := K₂ + K₄
  have hJ₂ : 0 ≤ J₂ := by
    exact covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F₂
  have hJ₄ : 0 ≤ J₄ := by
    exact covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F₄
  have hA₂ : 0 ≤ A₂ := Real.sqrt_nonneg _
  have hA₄ : 0 ≤ A₄ := Real.sqrt_nonneg _
  have hA₂sq : A₂ ^ 2 = J₂ := by
    simpa only [A₂] using Real.sq_sqrt hJ₂
  have hA₄sq : A₄ ^ 2 = J₄ := by
    simpa only [A₄] using Real.sq_sqrt hJ₄
  have hK₂ : 0 ≤ K₂ := by
    dsimp only [K₂]
    exact mul_nonneg (mul_nonneg hC₂ hA₂)
      (mul_nonneg (by norm_num) hCinv)
  have hK₄ : 0 ≤ K₄ := by
    dsimp only [K₄]
    exact mul_nonneg (mul_nonneg hC₄ hA₄)
      (mul_nonneg (by norm_num) hCinv)
  have hC : 0 ≤ C := add_nonneg hK₂ hK₄
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let Λ :=
    metricComparisonDifferenceEndomorphismField (I := I) g gT -
      metricComparisonDifferenceEndomorphismField (I := I) g gU
  let D₂ : SmoothCcTensor g 4 4 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3 Λ
  let D₄ : SmoothCcTensor g 6 6 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 5 Λ
  have hN : 0 ≤ N := norm_nonneg _
  have hinvJet :
      covariantJetNormSq (I := I) (M := M) g 2
          (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
            inverseMetricDifferenceSlotCoefficient (I := I) g gU) ≤
        (Cinv * N) ^ 2 := by
    simpa only [covariantJetNormSq, Nat.reduceAdd, N] using
      (hinv T U gT gU hTtie hUtie hT hU).2
  have hslot1 :
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ =
        inverseMetricDifferenceSlotCoefficient (I := I) g gT -
          inverseMetricDifferenceSlotCoefficient (I := I) g gU := by
    dsimp only [Λ]
    rw [endoSlotZeroCcTensor_sub,
      ← Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gT,
      ← Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gU]
  have hD₂ :
      covariantJetNormSq (I := I) (M := M) g 2 D₂ ≤
        (3 * Cinv * N) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 D₂ ≤
          (Module.finrank ℝ E : ℝ) ^ 2 *
            covariantJetNormSq (I := I) (M := M) g 2
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ) := by
        simpa only [D₂] using
          insert3_jet_c2 (I := I) (M := M) g Λ
      _ = 9 * covariantJetNormSq (I := I) (M := M) g 2
            (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
              inverseMetricDifferenceSlotCoefficient (I := I) g gU) := by
        rw [hDim, hslot1]
        norm_num
      _ ≤ 9 * (Cinv * N) ^ 2 :=
        mul_le_mul_of_nonneg_left hinvJet (by norm_num)
      _ = (3 * Cinv * N) ^ 2 := by ring
  have hD₄ :
      covariantJetNormSq (I := I) (M := M) g 2 D₄ ≤
        (9 * Cinv * N) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 D₄ ≤
          (Module.finrank ℝ E : ℝ) ^ 4 *
            covariantJetNormSq (I := I) (M := M) g 2
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ) := by
        simpa only [D₄] using
          insert5_jet_c2 (I := I) (M := M) g Λ
      _ = 81 * covariantJetNormSq (I := I) (M := M) g 2
            (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
              inverseMetricDifferenceSlotCoefficient (I := I) g gU) := by
        rw [hDim, hslot1]
        norm_num
      _ ≤ 81 * (Cinv * N) ^ 2 :=
        mul_le_mul_of_nonneg_left hinvJet (by norm_num)
      _ = (9 * Cinv * N) ^ 2 := by ring
  have htrace₂ :
      pureTrace (I := I) (M := M) g gT 2 -
          pureTrace (I := I) (M := M) g gU 2 =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 F₂ D₂ := by
    rw [pureTrace_split (I := I) (M := M) g gT 2,
      pureTrace_split (I := I) (M := M) g gU 2]
    calc
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 F₂
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3
              (metricComparisonDifferenceEndomorphismField (I := I) g gT)) + F₂) -
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 F₂
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3
              (metricComparisonDifferenceEndomorphismField (I := I) g gU)) + F₂) =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 F₂
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3
              (metricComparisonDifferenceEndomorphismField (I := I) g gT)) -
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 F₂
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3
              (metricComparisonDifferenceEndomorphismField (I := I) g gU)) := by abel
      _ = OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 F₂ D₂ := by
        rw [← OperatorField.ccOperatorFieldComp_sub_right]
        congr 1
        dsimp only [D₂, Λ]
        rw [endoSlotZeroCcTensor_sub]
  have htrace₄ :
      pureTrace (I := I) (M := M) g gT 4 -
          pureTrace (I := I) (M := M) g gU 4 =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 6 6 4 F₄ D₄ := by
    rw [pureTrace_split (I := I) (M := M) g gT 4,
      pureTrace_split (I := I) (M := M) g gU 4]
    calc
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 6 6 4 F₄
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 5
              (metricComparisonDifferenceEndomorphismField (I := I) g gT)) + F₄) -
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 6 6 4 F₄
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 5
              (metricComparisonDifferenceEndomorphismField (I := I) g gU)) + F₄) =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 6 6 4 F₄
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 5
              (metricComparisonDifferenceEndomorphismField (I := I) g gT)) -
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g 6 6 4 F₄
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 5
              (metricComparisonDifferenceEndomorphismField (I := I) g gU)) := by abel
      _ = OperatorField.ccOperatorFieldComp (I := I) (M := M) g 6 6 4 F₄ D₄ := by
        rw [← OperatorField.ccOperatorFieldComp_sub_right]
        congr 1
        dsimp only [D₄, Λ]
        rw [endoSlotZeroCcTensor_sub]
  have hF₂ : covariantJetNormSq (I := I) (M := M) g 2 F₂ ≤ A₂ ^ 2 := by
    rw [hA₂sq]
  have hF₄ : covariantJetNormSq (I := I) (M := M) g 2 F₄ ≤ A₄ ^ 2 := by
    rw [hA₄sq]
  have hout₂ :
      covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gT 2 -
            pureTrace (I := I) (M := M) g gU 2) ≤
        (K₂ * N) ^ 2 := by
    rw [htrace₂]
    have h := happ₂ F₂ D₂ A₂ (3 * Cinv * N)
      hA₂ (mul_nonneg (mul_nonneg (by norm_num) hCinv) hN) hF₂ hD₂
    simpa only [covariantJetNormSq, Nat.reduceAdd, K₂] using
      (show (C₂ * A₂ * (3 * Cinv * N)) ^ 2 =
          (K₂ * N) ^ 2 by
        dsimp only [K₂]
        ring ▸ h)
  have hout₄ :
      covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gT 4 -
            pureTrace (I := I) (M := M) g gU 4) ≤
        (K₄ * N) ^ 2 := by
    rw [htrace₄]
    have h := happ₄ F₄ D₄ A₄ (9 * Cinv * N)
      hA₄ (mul_nonneg (mul_nonneg (by norm_num) hCinv) hN) hF₄ hD₄
    simpa only [covariantJetNormSq, Nat.reduceAdd, K₄] using
      (show (C₄ * A₄ * (9 * Cinv * N)) ^ 2 =
          (K₄ * N) ^ 2 by
        dsimp only [K₄]
        ring ▸ h)
  refine ⟨hout₂.trans ?_, hout₄.trans ?_⟩
  · exact pow_le_pow_left₀ (mul_nonneg hK₂ hN)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₄) hN) 2
  · exact pow_le_pow_left₀ (mul_nonneg hK₄ hN)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₂) hN) 2

theorem exists_deTurckLiePairTrace_pairing_h2_bound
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
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g gT -
              cometricDoublePairTraceCoefficient (I := I) (M := M) g gU) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  classical
  obtain ⟨ρ, Ct, hρ, hCt, htrace⟩ :=
    exists_deTurckLieTraceTwoFour_pairing_h2_lipschitz_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 6 4 2
  let P₂ : SmoothRiemannianMetric I M → SmoothCcTensor g 4 2 :=
    fun gm => pureTrace (I := I) (M := M) g gm 2
  let P₄ : SmoothRiemannianMetric I M → SmoothCcTensor g 6 4 :=
    fun gm => pureTrace (I := I) (M := M) g gm 4
  let J₂ : ℝ := covariantJetNormSq (I := I) (M := M) g 2 (P₂ g)
  let J₄ : ℝ := covariantJetNormSq (I := I) (M := M) g 2 (P₄ g)
  let Z₂ : ℝ := 2 * ((Ct * ρ) ^ 2 + J₂)
  let Z₄ : ℝ := 2 * ((Ct * ρ) ^ 2 + J₄)
  let B₂ : ℝ := Real.sqrt Z₂
  let B₄ : ℝ := Real.sqrt Z₄
  let K₁ : ℝ := Ca * Ct * B₄
  let K₂ : ℝ := Ca * B₂ * Ct
  let C : ℝ := 2 * (K₁ + K₂)
  have hJ₂ : 0 ≤ J₂ :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (P₂ g)
  have hJ₄ : 0 ≤ J₄ :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (P₄ g)
  have hZ₂ : 0 ≤ Z₂ := by
    dsimp only [Z₂]
    exact mul_nonneg (by norm_num)
      (add_nonneg (sq_nonneg (Ct * ρ)) hJ₂)
  have hZ₄ : 0 ≤ Z₄ := by
    dsimp only [Z₄]
    exact mul_nonneg (by norm_num)
      (add_nonneg (sq_nonneg (Ct * ρ)) hJ₄)
  have hB₂ : 0 ≤ B₂ := Real.sqrt_nonneg _
  have hB₄ : 0 ≤ B₄ := Real.sqrt_nonneg _
  have hB₂sq : B₂ ^ 2 = Z₂ := by
    simpa only [B₂] using Real.sq_sqrt hZ₂
  have hB₄sq : B₄ ^ 2 = Z₄ := by
    simpa only [B₄] using Real.sq_sqrt hZ₄
  have hK₁ : 0 ≤ K₁ := by
    dsimp only [K₁]
    exact mul_nonneg (mul_nonneg hCa hCt) hB₄
  have hK₂ : 0 ≤ K₂ := by
    dsimp only [K₂]
    exact mul_nonneg (mul_nonneg hCa hB₂) hCt
  have hC : 0 ≤ C :=
    mul_nonneg (by norm_num) (add_nonneg hK₁ hK₂)
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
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
  have hbase
      (P : SmoothCcTensor g 0 2)
      (gm : SmoothRiemannianMetric I M)
      (htie : ∀ (y : M) (v w : TangentSpace I y),
        gm.inner y v w =
          g.inner y v w +
            ccTensorBilinSymm (I := I) g P y v w)
      (hP : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ) :
      covariantJetNormSq (I := I) (M := M) g 2 (P₂ gm - P₂ g) ≤
          (Ct * ρ) ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2 (P₄ gm - P₄ g) ≤
          (Ct * ρ) ^ 2 := by
    obtain ⟨h₂, h₄⟩ :=
      htrace P (0 : SmoothCcTensor g 0 2) gm g
        htie hzero_tie hP hzero_norm
    have hmul :
        Ct *
            ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
              (P - 0)‖ ≤
          Ct * ρ := by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left hP hCt
    refine ⟨h₂.trans ?_, h₄.trans ?_⟩ <;>
      exact pow_le_pow_left₀
        (mul_nonneg hCt (norm_nonneg _)) hmul 2
  have hend₂
      (P : SmoothCcTensor g 0 2)
      (gm : SmoothRiemannianMetric I M)
      (htie : ∀ (y : M) (v w : TangentSpace I y),
        gm.inner y v w =
          g.inner y v w +
            ccTensorBilinSymm (I := I) g P y v w)
      (hP : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ) :
      covariantJetNormSq (I := I) (M := M) g 2 (P₂ gm) ≤ B₂ ^ 2 := by
    have hb := (hbase P gm htie hP).1
    rw [hB₂sq]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (P₂ gm) =
          covariantJetNormSq (I := I) (M := M) g 2
            ((P₂ gm - P₂ g) + P₂ g) := by
        congr 1
        abel
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 (P₂ gm - P₂ g) +
          covariantJetNormSq (I := I) (M := M) g 2 (P₂ g)) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
      _ ≤ 2 * ((Ct * ρ) ^ 2 + J₂) :=
        mul_le_mul_of_nonneg_left (add_le_add hb le_rfl)
          (by norm_num)
      _ = Z₂ := rfl
  have hend₄
      (P : SmoothCcTensor g 0 2)
      (gm : SmoothRiemannianMetric I M)
      (htie : ∀ (y : M) (v w : TangentSpace I y),
        gm.inner y v w =
          g.inner y v w +
            ccTensorBilinSymm (I := I) g P y v w)
      (hP : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ) :
      covariantJetNormSq (I := I) (M := M) g 2 (P₄ gm) ≤ B₄ ^ 2 := by
    have hb := (hbase P gm htie hP).2
    rw [hB₄sq]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (P₄ gm) =
          covariantJetNormSq (I := I) (M := M) g 2
            ((P₄ gm - P₄ g) + P₄ g) := by
        congr 1
        abel
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 (P₄ gm - P₄ g) +
          covariantJetNormSq (I := I) (M := M) g 2 (P₄ g)) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
      _ ≤ 2 * ((Ct * ρ) ^ 2 + J₄) :=
        mul_le_mul_of_nonneg_left (add_le_add hb le_rfl)
          (by norm_num)
      _ = Z₄ := rfl
  obtain ⟨hd₂, hd₄⟩ :=
    htrace T U gT gU hTtie hUtie hT hU
  let Q₁ : SmoothCcTensor g 6 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 6 4 2
      (P₂ gT - P₂ gU) (P₄ gT)
  let Q₂ : SmoothCcTensor g 6 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 6 4 2
      (P₂ gU) (P₄ gT - P₄ gU)
  have hQ₁ :
      covariantJetNormSq (I := I) (M := M) g 2 Q₁ ≤
        (K₁ * N) ^ 2 := by
    have h := happ (P₂ gT - P₂ gU) (P₄ gT)
      (Ct * N) B₄ (mul_nonneg hCt hN) hB₄
      (by simpa only [N, P₂, covariantJetNormSq, Nat.reduceAdd] using hd₂)
      (hend₄ T gT hTtie hT)
    simpa only [covariantJetNormSq, Nat.reduceAdd, Q₁, K₁] using
      (show (Ca * (Ct * N) * B₄) ^ 2 =
          (K₁ * N) ^ 2 by
        dsimp only [K₁]
        ring ▸ h)
  have hQ₂ :
      covariantJetNormSq (I := I) (M := M) g 2 Q₂ ≤
        (K₂ * N) ^ 2 := by
    have h := happ (P₂ gU) (P₄ gT - P₄ gU)
      B₂ (Ct * N) hB₂ (mul_nonneg hCt hN)
      (hend₂ U gU hUtie hU)
      (by simpa only [N, P₄, covariantJetNormSq, Nat.reduceAdd] using hd₄)
    simpa only [covariantJetNormSq, Nat.reduceAdd, Q₂, K₂] using
      (show (Ca * B₂ * (Ct * N)) ^ 2 =
          (K₂ * N) ^ 2 by
        dsimp only [K₂]
        ring ▸ h)
  have hpair :
      cometricDoublePairTraceCoefficient (I := I) (M := M) g gT -
          cometricDoublePairTraceCoefficient (I := I) (M := M) g gU =
        Q₁ + Q₂ := by
    rw [cometricDoublePairTraceCoefficient_eq_ccOperatorFieldComp_pureTrace (I := I) (M := M) g gT,
      cometricDoublePairTraceCoefficient_eq_ccOperatorFieldComp_pureTrace (I := I) (M := M) g gU]
    dsimp only [Q₁, Q₂, P₂, P₄]
    rw [OperatorField.operatorFieldComposition_sub_left, OperatorField.ccOperatorFieldComp_sub_right]
    abel
  rw [hpair]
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

theorem exists_deTurckLiePairTrace_covariantJetNormSq_two_bound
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
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g gT) ≤ B ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hlip⟩ :=
    exists_deTurckLiePairTrace_pairing_h2_bound (I := I) (M := M) hDim g
  let P : SmoothRiemannianMetric I M → SmoothCcTensor g 6 2 :=
    fun gm => cometricDoublePairTraceCoefficient (I := I) (M := M) g gm
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2 (P g)
  let Z : ℝ := 2 * ((C * ρ) ^ 2 + J)
  let B : ℝ := Real.sqrt Z
  have hJ : 0 ≤ J := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (P g)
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
  have hdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (P gT - P g) ≤
        (C * ρ) ^ 2 := by
    have hraw := hlip T (0 : SmoothCcTensor g 0 2) gT g
      hTtie hzero_tie hT hzero_norm
    have hmul :
        C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
              (T - 0)‖ ≤ C * ρ := by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left hT hC
    exact hraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hC (norm_nonneg _)) hmul 2)
  rw [hBsq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (P gT) =
        covariantJetNormSq (I := I) (M := M) g 2 ((P gT - P g) + P g) := by
      congr 1
      abel
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 (P gT - P g) +
        covariantJetNormSq (I := I) (M := M) g 2 (P g)) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * ((C * ρ) ^ 2 + J) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiff le_rfl) (by norm_num)
    _ = Z := rfl

private theorem trace1_h2_lip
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
            (pureTrace (I := I) (M := M) g gT 1 -
              pureTrace (I := I) (M := M) g gU 1) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  classical
  obtain ⟨ρ, Cinv, hρ, hCinv, hinv⟩ :=
    invCoeff_h2_lip (I := I) (M := M) hDim g
  obtain ⟨C₁, hC₁, happ₁⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 3 3 1
  let F₁ : SmoothCcTensor g 3 1 :=
    cometricDoubleTraceField (I := I) g 1
  let J₁ : ℝ := covariantJetNormSq (I := I) (M := M) g 2 F₁
  let A₁ : ℝ := Real.sqrt J₁
  let K₁ : ℝ := C₁ * A₁ * (2 * Cinv)
  have hJ₁ : 0 ≤ J₁ := by
    exact covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F₁
  have hA₁ : 0 ≤ A₁ := Real.sqrt_nonneg _
  have hA₁sq : A₁ ^ 2 = J₁ := by
    simpa only [A₁] using Real.sq_sqrt hJ₁
  have hK₁ : 0 ≤ K₁ := by
    dsimp only [K₁]
    exact mul_nonneg (mul_nonneg hC₁ hA₁)
      (mul_nonneg (by norm_num) hCinv)
  refine ⟨ρ, K₁, hρ, hK₁, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  set N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let Λ :=
    metricComparisonDifferenceEndomorphismField (I := I) g gT -
      metricComparisonDifferenceEndomorphismField (I := I) g gU
  let D₁ : SmoothCcTensor g 3 3 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2 Λ
  have hN : 0 ≤ N := norm_nonneg _
  have hinvJet :
      covariantJetNormSq (I := I) (M := M) g 2
          (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
            inverseMetricDifferenceSlotCoefficient (I := I) g gU) ≤
        (Cinv * N) ^ 2 := by
    simpa only [covariantJetNormSq, Nat.reduceAdd, N] using
      (hinv T U gT gU hTtie hUtie hT hU).2
  have hslot1 :
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ =
        inverseMetricDifferenceSlotCoefficient (I := I) g gT -
          inverseMetricDifferenceSlotCoefficient (I := I) g gU := by
    dsimp only [Λ]
    rw [endoSlotZeroCcTensor_sub,
      ← Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gT,
      ← Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gU]
  have hD₁ :
      covariantJetNormSq (I := I) (M := M) g 2 D₁ ≤
        (2 * Cinv * N) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 D₁ ≤
          (Module.finrank ℝ E : ℝ) *
            covariantJetNormSq (I := I) (M := M) g 2
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ) := by
        simpa only [D₁, Nat.reduceAdd] using
          covariantJetNormSq_endoSlotZeroCcTensor_succ_le (I := I) (M := M) g 1 Λ
      _ = 3 * covariantJetNormSq (I := I) (M := M) g 2
            (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
              inverseMetricDifferenceSlotCoefficient (I := I) g gU) := by
        rw [hDim, hslot1]
        norm_num
      _ ≤ 3 * (Cinv * N) ^ 2 :=
        mul_le_mul_of_nonneg_left hinvJet (by norm_num)
      _ ≤ (2 * Cinv * N) ^ 2 := by nlinarith [sq_nonneg (Cinv * N)]
  have htrace₁ :
      pureTrace (I := I) (M := M) g gT 1 -
          pureTrace (I := I) (M := M) g gU 1 =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 1 F₁ D₁ := by
    rw [pureTrace_split (I := I) (M := M) g gT 1,
      pureTrace_split (I := I) (M := M) g gU 1]
    calc
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 1 F₁
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2
              (metricComparisonDifferenceEndomorphismField (I := I) g gT)) + F₁) -
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 1 F₁
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2
              (metricComparisonDifferenceEndomorphismField (I := I) g gU)) + F₁) =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 1 F₁
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2
              (metricComparisonDifferenceEndomorphismField (I := I) g gT)) -
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 1 F₁
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2
              (metricComparisonDifferenceEndomorphismField (I := I) g gU)) := by abel
      _ = OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 1 F₁ D₁ := by
        rw [← OperatorField.ccOperatorFieldComp_sub_right]
        congr 1
        dsimp only [D₁, Λ]
        rw [endoSlotZeroCcTensor_sub]
  have hF₁ : covariantJetNormSq (I := I) (M := M) g 2 F₁ ≤ A₁ ^ 2 := by
    rw [hA₁sq]
  rw [htrace₁]
  have h := happ₁ F₁ D₁ A₁ (2 * Cinv * N)
    hA₁ (mul_nonneg (mul_nonneg (by norm_num) hCinv) hN) hF₁ hD₁
  simpa only [covariantJetNormSq, Nat.reduceAdd, K₁] using
    (show (C₁ * A₁ * (2 * Cinv * N)) ^ 2 =
        (K₁ * N) ^ 2 by
      dsimp only [K₁]
      ring ▸ h)

theorem exists_deTurckLieTraceOne_pairing_h2_bound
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
            (pureTrace (I := I) (M := M) g gT 1 -
              pureTrace (I := I) (M := M) g gU 1) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, htrace⟩ :=
    trace1_h2_lip (I := I) (M := M) hDim g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  simpa only [covariantJetNormSq, Nat.reduceAdd] using
    htrace T U gT gU hTtie hUtie hT hU

theorem exists_deTurckLieTraceOne_covariantJetNormSq_two_bound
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
            (pureTrace (I := I) (M := M) g gT 1) ≤ B ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hlip⟩ :=
    exists_deTurckLieTraceOne_pairing_h2_bound (I := I) (M := M) hDim g
  let P : SmoothRiemannianMetric I M → SmoothCcTensor g 3 1 :=
    fun gm => pureTrace (I := I) (M := M) g gm 1
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2 (P g)
  let Z : ℝ := 2 * ((C * ρ) ^ 2 + J)
  let B : ℝ := Real.sqrt Z
  have hJ : 0 ≤ J := by
    dsimp only [J, P]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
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
      C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - 0)‖ ≤
        C * ρ := by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hT hC
  have hdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (P gT - P g) ≤
        (C * ρ) ^ 2 := by
    exact hraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hC (norm_nonneg _)) hmul 2)
  rw [hBsq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (P gT) =
        covariantJetNormSq (I := I) (M := M) g 2 ((P gT - P g) + P g) := by
      rw [show (P gT - P g) + P g = P gT by abel]
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 (P gT - P g) +
          covariantJetNormSq (I := I) (M := M) g 2 (P g)) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * ((C * ρ) ^ 2 + J) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [covariantJetNormSq, Nat.reduceAdd, J] using
        add_le_add hdiff le_rfl
    _ = Z := rfl

omit [I.Boundaryless] in
private theorem insert4_jet_c2
    (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 4 Λ) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ) := by
  have hfr : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 4 Λ) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3 Λ) :=
      covariantJetNormSq_endoSlotZeroCcTensor_succ_le (I := I) (M := M) g 3 Λ
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) ^ 2 *
          covariantJetNormSq (I := I) (M := M) g 2
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ)) :=
      mul_le_mul_of_nonneg_left
        (insert3_jet_c2 (I := I) (M := M) g Λ) hfr
    _ = (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ) := by ring

private theorem trace3_h2_lip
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
            (pureTrace (I := I) (M := M) g gT 3 -
              pureTrace (I := I) (M := M) g gU 3) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  classical
  obtain ⟨ρ, Cinv, hρ, hCinv, hinv⟩ :=
    invCoeff_h2_lip (I := I) (M := M) hDim g
  obtain ⟨C₃, hC₃, happ₃⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 5 5 3
  let F₃ : SmoothCcTensor g 5 3 :=
    cometricDoubleTraceField (I := I) g 3
  let J₃ : ℝ := covariantJetNormSq (I := I) (M := M) g 2 F₃
  let A₃ : ℝ := Real.sqrt J₃
  let K₃ : ℝ := C₃ * A₃ * (6 * Cinv)
  have hJ₃ : 0 ≤ J₃ := by
    exact covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F₃
  have hA₃ : 0 ≤ A₃ := Real.sqrt_nonneg _
  have hA₃sq : A₃ ^ 2 = J₃ := by
    simpa only [A₃] using Real.sq_sqrt hJ₃
  have hK₃ : 0 ≤ K₃ := by
    dsimp only [K₃]
    exact mul_nonneg (mul_nonneg hC₃ hA₃)
      (mul_nonneg (by norm_num) hCinv)
  refine ⟨ρ, K₃, hρ, hK₃, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  set N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let Λ :=
    metricComparisonDifferenceEndomorphismField (I := I) g gT -
      metricComparisonDifferenceEndomorphismField (I := I) g gU
  let D₃ : SmoothCcTensor g 5 5 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 4 Λ
  have hN : 0 ≤ N := norm_nonneg _
  have hinvJet :
      covariantJetNormSq (I := I) (M := M) g 2
          (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
            inverseMetricDifferenceSlotCoefficient (I := I) g gU) ≤
        (Cinv * N) ^ 2 := by
    simpa only [covariantJetNormSq, Nat.reduceAdd, N] using
      (hinv T U gT gU hTtie hUtie hT hU).2
  have hslot1 :
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ =
        inverseMetricDifferenceSlotCoefficient (I := I) g gT -
          inverseMetricDifferenceSlotCoefficient (I := I) g gU := by
    dsimp only [Λ]
    rw [endoSlotZeroCcTensor_sub,
      ← Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gT,
      ← Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gU]
  have hD₃ :
      covariantJetNormSq (I := I) (M := M) g 2 D₃ ≤
        (6 * Cinv * N) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 D₃ ≤
          (Module.finrank ℝ E : ℝ) ^ 3 *
            covariantJetNormSq (I := I) (M := M) g 2
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ) := by
        simpa only [D₃] using
          insert4_jet_c2 (I := I) (M := M) g Λ
      _ = 27 * covariantJetNormSq (I := I) (M := M) g 2
            (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
              inverseMetricDifferenceSlotCoefficient (I := I) g gU) := by
        rw [hDim, hslot1]
        norm_num
      _ ≤ 27 * (Cinv * N) ^ 2 :=
        mul_le_mul_of_nonneg_left hinvJet (by norm_num)
      _ ≤ (6 * Cinv * N) ^ 2 := by nlinarith [sq_nonneg (Cinv * N)]
  have htrace₃ :
      pureTrace (I := I) (M := M) g gT 3 -
          pureTrace (I := I) (M := M) g gU 3 =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 5 5 3 F₃ D₃ := by
    rw [pureTrace_split (I := I) (M := M) g gT 3,
      pureTrace_split (I := I) (M := M) g gU 3]
    calc
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 5 5 3 F₃
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 4
              (metricComparisonDifferenceEndomorphismField (I := I) g gT)) + F₃) -
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 5 5 3 F₃
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 4
              (metricComparisonDifferenceEndomorphismField (I := I) g gU)) + F₃) =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 5 5 3 F₃
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 4
              (metricComparisonDifferenceEndomorphismField (I := I) g gT)) -
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g 5 5 3 F₃
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 4
              (metricComparisonDifferenceEndomorphismField (I := I) g gU)) := by abel
      _ = OperatorField.ccOperatorFieldComp (I := I) (M := M) g 5 5 3 F₃ D₃ := by
        rw [← OperatorField.ccOperatorFieldComp_sub_right]
        congr 1
        dsimp only [D₃, Λ]
        rw [endoSlotZeroCcTensor_sub]
  have hF₃ : covariantJetNormSq (I := I) (M := M) g 2 F₃ ≤ A₃ ^ 2 := by
    rw [hA₃sq]
  rw [htrace₃]
  have h := happ₃ F₃ D₃ A₃ (6 * Cinv * N)
    hA₃ (mul_nonneg (mul_nonneg (by norm_num) hCinv) hN) hF₃ hD₃
  simpa only [covariantJetNormSq, Nat.reduceAdd, K₃] using
    (show (C₃ * A₃ * (6 * Cinv * N)) ^ 2 =
        (K₃ * N) ^ 2 by
      dsimp only [K₃]
      ring ▸ h)

theorem exists_deTurckLieTraceThree_pairing_h2_bound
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
            (pureTrace (I := I) (M := M) g gT 3 -
              pureTrace (I := I) (M := M) g gU 3) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, htrace⟩ :=
    trace3_h2_lip (I := I) (M := M) hDim g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  simpa only [covariantJetNormSq, Nat.reduceAdd] using
    htrace T U gT gU hTtie hUtie hT hU

theorem exists_deTurckLieTraceThree_covariantJetNormSq_two_bound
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
            (pureTrace (I := I) (M := M) g gT 3) ≤ B ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hlip⟩ :=
    exists_deTurckLieTraceThree_pairing_h2_bound (I := I) (M := M) hDim g
  let P : SmoothRiemannianMetric I M → SmoothCcTensor g 5 3 :=
    fun gm => pureTrace (I := I) (M := M) g gm 3
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2 (P g)
  let Z : ℝ := 2 * ((C * ρ) ^ 2 + J)
  let B : ℝ := Real.sqrt Z
  have hJ : 0 ≤ J := by
    dsimp only [J, P]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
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
      C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - 0)‖ ≤
        C * ρ := by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hT hC
  have hdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (P gT - P g) ≤
        (C * ρ) ^ 2 := by
    exact hraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hC (norm_nonneg _)) hmul 2)
  rw [hBsq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (P gT) =
        covariantJetNormSq (I := I) (M := M) g 2 ((P gT - P g) + P g) := by
      rw [show (P gT - P g) + P g = P gT by abel]
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 (P gT - P g) +
          covariantJetNormSq (I := I) (M := M) g 2 (P g)) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * ((C * ρ) ^ 2 + J) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [covariantJetNormSq, Nat.reduceAdd, J] using
        add_le_add hdiff le_rfl
    _ = Z := rfl

theorem exists_deTurckLieTraceTwo_pairing_h2_bound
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
            (pureTrace (I := I) (M := M) g gT 2 -
              pureTrace (I := I) (M := M) g gU 2) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, htrace⟩ :=
    exists_deTurckLieTraceTwoFour_pairing_h2_lipschitz_bound (I := I) (M := M) hDim g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  simpa only [covariantJetNormSq, Nat.reduceAdd] using
    (htrace T U gT gU hTtie hUtie hT hU).1

theorem exists_deTurckLieTraceTwo_covariantJetNormSq_two_bound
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
            (pureTrace (I := I) (M := M) g gT 2) ≤ B ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hlip⟩ :=
    exists_deTurckLieTraceTwo_pairing_h2_bound (I := I) (M := M) hDim g
  let P : SmoothRiemannianMetric I M → SmoothCcTensor g 4 2 :=
    fun gm => pureTrace (I := I) (M := M) g gm 2
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2 (P g)
  let Z : ℝ := 2 * ((C * ρ) ^ 2 + J)
  let B : ℝ := Real.sqrt Z
  have hJ : 0 ≤ J := by
    dsimp only [J, P]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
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
      C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - 0)‖ ≤
        C * ρ := by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hT hC
  have hdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (P gT - P g) ≤
        (C * ρ) ^ 2 := by
    exact hraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hC (norm_nonneg _)) hmul 2)
  rw [hBsq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (P gT) =
        covariantJetNormSq (I := I) (M := M) g 2 ((P gT - P g) + P g) := by
      rw [show (P gT - P g) + P g = P gT by abel]
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 (P gT - P g) +
          covariantJetNormSq (I := I) (M := M) g 2 (P g)) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * ((C * ρ) ^ 2 + J) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [covariantJetNormSq, Nat.reduceAdd, J] using
        add_le_add hdiff le_rfl
    _ = Z := rfl

theorem exists_deTurckLieTraceFour_pairing_h2_bound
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
            (pureTrace (I := I) (M := M) g gT 4 -
              pureTrace (I := I) (M := M) g gU 4) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, htrace⟩ :=
    exists_deTurckLieTraceTwoFour_pairing_h2_lipschitz_bound (I := I) (M := M) hDim g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  simpa only [covariantJetNormSq, Nat.reduceAdd] using
    (htrace T U gT gU hTtie hUtie hT hU).2

theorem exists_deTurckLieTraceFour_covariantJetNormSq_two_bound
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
            (pureTrace (I := I) (M := M) g gT 4) ≤ B ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hlip⟩ :=
    exists_deTurckLieTraceFour_pairing_h2_bound (I := I) (M := M) hDim g
  let P : SmoothRiemannianMetric I M → SmoothCcTensor g 6 4 :=
    fun gm => pureTrace (I := I) (M := M) g gm 4
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2 (P g)
  let Z : ℝ := 2 * ((C * ρ) ^ 2 + J)
  let B : ℝ := Real.sqrt Z
  have hJ : 0 ≤ J := by
    dsimp only [J, P]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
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
      C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - 0)‖ ≤
        C * ρ := by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hT hC
  have hdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (P gT - P g) ≤
        (C * ρ) ^ 2 := by
    exact hraw.trans
      (pow_le_pow_left₀
        (mul_nonneg hC (norm_nonneg _)) hmul 2)
  rw [hBsq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (P gT) =
        covariantJetNormSq (I := I) (M := M) g 2 ((P gT - P g) + P g) := by
      rw [show (P gT - P g) + P g = P gT by abel]
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 (P gT - P g) +
          covariantJetNormSq (I := I) (M := M) g 2 (P g)) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * ((C * ρ) ^ 2 + J) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [covariantJetNormSq, Nat.reduceAdd, J] using
        add_le_add hdiff le_rfl
    _ = Z := rfl

end DifferentialGeometry.Analysis.Sobolev

end
