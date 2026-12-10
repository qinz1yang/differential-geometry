module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Operator.Tensor
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
theorem iteratedCovGrad_slotInsertEndoCc_normSq_le
    (g : SmoothRiemannianMetric I M) (s i : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g s Λ)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) ^ s *
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ^ 2 := by
  let F : M → ℝ := fun x => (Module.finrank ℝ E : ℝ) ^ s *
    riemannianFiberNormSq (I := I) (M := M) g 1 (1 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)).toSection x)
  have hF : MeasureTheory.Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (DifferentialGeometry.Analysis.Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g 1 (1 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ))).const_mul _
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g (s + 1) ((s + 1) + i)
    (CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g s Λ))
    F hF (fun x =>
      riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
        (I := I) (M := M) g s Λ i x)
  have hint :
      (∫ x, riemannianFiberNormSq (I := I) (M := M) g 1 (1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  dsimp only [F] at hsq
  rw [MeasureTheory.integral_const_mul, hint] at hsq
  exact hsq

omit [I.Boundaryless] in
theorem covariantJetNormSq_slotInsertEndoCc_le
    (g : SmoothRiemannianMetric I M) (s m : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g m
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g s Λ) ≤
      (Module.finrank ℝ E : ℝ) ^ s *
        covariantJetNormSq (I := I) (M := M) g m
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by
  unfold covariantJetNormSq
  calc
    ∑ i ∈ Finset.range (m + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g s Λ)‖ ^ 2 ≤
      ∑ i ∈ Finset.range (m + 1), (Module.finrank ℝ E : ℝ) ^ s *
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        iteratedCovGrad_slotInsertEndoCc_normSq_le (I := I) (M := M) g s i Λ
    _ = (Module.finrank ℝ E : ℝ) ^ s *
        ∑ i ∈ Finset.range (m + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ^ 2 := by
      rw [Finset.mul_sum]

noncomputable def symmetrizedSlotInsertion
    (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    SmoothCcTensor g 2 2 :=
  let X := Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1 Λ
  X + reindexCoefficientInputSlots (I := I) (M := M) g 2 2
    (rsDomDomCongrSection (I := I) (M := M) g 2 2
      (Equiv.swap (0 : Fin 2) 1) X)
    (Equiv.swap (0 : Fin 2) 1)

omit [I.Boundaryless] in
theorem covariantJetNormSq_symmetrizedSlotInsertion_le
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g k
        (symmetrizedSlotInsertion (I := I) (M := M) g Λ) ≤
      4 * (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g k
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by
  let X : SmoothCcTensor g 2 2 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1 Λ
  let Y : SmoothCcTensor g 2 2 :=
    reindexCoefficientInputSlots (I := I) (M := M) g 2 2
      (rsDomDomCongrSection (I := I) (M := M) g 2 2
        (Equiv.swap (0 : Fin 2) 1) X)
      (Equiv.swap (0 : Fin 2) 1)
  have hY : covariantJetNormSq (I := I) (M := M) g k Y =
      covariantJetNormSq (I := I) (M := M) g k X := by
    dsimp only [Y]
    rw [covariantJetNormSq_reindexCoefficientInputSlots,
      covariantJetNormSq_rsDomDomCongrSection]
  have hX : covariantJetNormSq (I := I) (M := M) g k X ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g k
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by
    simpa only [X, pow_one] using
      covariantJetNormSq_slotInsertEndoCc_le (I := I) (M := M) g 1 k Λ
  change covariantJetNormSq (I := I) (M := M) g k (X + Y) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g k (X + Y) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g k X +
          covariantJetNormSq (I := I) (M := M) g k Y) :=
      covariantJetNormSq_add_le (I := I) (M := M) g k X Y
    _ = 4 * covariantJetNormSq (I := I) (M := M) g k X := by
      rw [hY]
      ring
    _ ≤ 4 * ((Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g k
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)) :=
      mul_le_mul_of_nonneg_left hX (by norm_num)
    _ = 4 * (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g k
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by ring

end DifferentialGeometry.Analysis.Sobolev

end
