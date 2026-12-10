module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.FibreNorm
public import DifferentialGeometry.Geometry.Operator.RicciDeTurck
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_nonneg)

set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry.Analysis.Spectral
open Bundle Manifold Set DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition

open DifferentialGeometry.Geometry.OperatorField.Defs.Connection
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Metric.Contraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricTrace_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((cometricDoubleTraceField (I := I) g 2).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 6 := by
  let z : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun _ => 0
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g.inner y v w = g.inner y v w + z y v w := by
    intro y v w
    simp only [z, zero_apply, add_zero]
  have hz : gFibreOpBound (I := I) (M := M) g z 0 := by
    intro y v w
    simp only [z, zero_apply, abs_zero, zero_mul, le_refl]
  have htrace := OperatorField.riemannianFiberNormSq_traceHessianFib_le
    (I := I) (M := M) g g z htie
      (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num) hz x
  have hreindex :
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber (I := I) 4 2 traceHessianSlotPerm x
          ((cometricDoubleTraceField (I := I) g 2).toSection x) =
        (show TensorRSSpace 4 2 I x from traceHessianFib (I := I) g x) := by
    apply ContinuousLinearMap.ext
    intro D
    rw [DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber_apply, cometricDoubleTraceField_toSection,
      traceHessianFib, ContinuousLinearMap.comp_apply, domDomCongrFib_apply]
  calc
    riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((cometricDoubleTraceField (I := I) g 2).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber (I := I) 4 2 traceHessianSlotPerm x
          ((cometricDoubleTraceField (I := I) g 2).toSection x)) :=
        (Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
          (I := I) (M := M) g 4 2 x traceHessianSlotPerm
          ((cometricDoubleTraceField (I := I) g 2).toSection x)).symm
    _ = riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (show TensorRSSpace 4 2 I x from traceHessianFib (I := I) g x) := by
          rw [hreindex]
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 6 := by
      convert htrace using 1
      norm_num
      ring

private def traceIdx0 (p : ℕ) : Fin (p + 2 + 1) := ⟨0, by omega⟩

private def traceIdx1 (p : ℕ) : Fin (p + 2 + 1) := ⟨1, by omega⟩

private def traceIdx2 (p : ℕ) : Fin (p + 2 + 1) := ⟨2, by omega⟩

private def traceSuccPerm (p : ℕ) : Equiv.Perm (Fin (p + 2 + 1)) :=
  (Equiv.swap (traceIdx0 p) (traceIdx1 p)).trans
    (Equiv.swap (traceIdx0 p) (traceIdx2 p))

private theorem traceSucc_zero (p : ℕ) :
    traceSuccPerm p (traceIdx0 p) = traceIdx1 p := by
  have h10 : traceIdx1 p ≠ traceIdx0 p := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [traceIdx0, traceIdx1] at hv
  have h12 : traceIdx1 p ≠ traceIdx2 p := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [traceIdx1, traceIdx2] at hv
  simp only [traceSuccPerm, Equiv.trans_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne h10 h12]

private theorem traceSucc_one (p : ℕ) :
    traceSuccPerm p (traceIdx1 p) = traceIdx2 p := by
  simp only [traceSuccPerm, Equiv.trans_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_left]

private theorem traceSucc_two (p : ℕ) :
    traceSuccPerm p (traceIdx2 p) = traceIdx0 p := by
  have h20 : traceIdx2 p ≠ traceIdx0 p := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [traceIdx0, traceIdx2] at hv
  have h21 : traceIdx2 p ≠ traceIdx1 p := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [traceIdx1, traceIdx2] at hv
  simp only [traceSuccPerm, Equiv.trans_apply,
    Equiv.swap_apply_of_ne_of_ne h20 h21, Equiv.swap_apply_right]

private theorem traceSucc_ge (p : ℕ) (i : Fin (p + 2 + 1))
    (hi : 3 ≤ (i : ℕ)) : traceSuccPerm p i = i := by
  have hi0 : i ≠ traceIdx0 p := by
    intro h
    have hv : (i : ℕ) = 0 := by
      simpa only [traceIdx0] using congrArg Fin.val h
    omega
  have hi1 : i ≠ traceIdx1 p := by
    intro h
    have hv : (i : ℕ) = 1 := by
      simpa only [traceIdx1] using congrArg Fin.val h
    omega
  have hi2 : i ≠ traceIdx2 p := by
    intro h
    have hv : (i : ℕ) = 2 := by
      simpa only [traceIdx2] using congrArg Fin.val h
    omega
  simp only [traceSuccPerm, Equiv.trans_apply,
    Equiv.swap_apply_of_ne_of_ne hi0 hi1,
    Equiv.swap_apply_of_ne_of_ne hi0 hi2]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] in
private theorem traceSucc_tuple
    (p : ℕ) (a b : E) (m : Fin (p + 1) → E) :
    (Fin.cons (m 0) (Fin.cons a (Fin.cons b (Fin.tail m)))) ∘ traceSuccPerm p =
      Fin.cons a (Fin.cons b m) := by
  funext i
  refine Fin.cases ?_ (fun i₁ => ?_) i
  · rw [Function.comp_apply,
      show (0 : Fin (p + 2 + 1)) = traceIdx0 p by rfl]
    rw [traceSucc_zero]
    rfl
  refine Fin.cases ?_ (fun i₂ => ?_) i₁
  · rw [Function.comp_apply,
      show (Fin.succ (0 : Fin (p + 2)) : Fin (p + 2 + 1)) = traceIdx1 p by rfl]
    rw [traceSucc_one]
    rfl
  refine Fin.cases ?_ (fun i₃ => ?_) i₂
  · rw [Function.comp_apply,
      show (Fin.succ (Fin.succ (0 : Fin (p + 1))) : Fin (p + 2 + 1)) =
        traceIdx2 p by rfl]
    rw [traceSucc_two]
    rfl
  · have hge : 3 ≤ ((Fin.succ (Fin.succ (Fin.succ i₃)) : Fin (p + 2 + 1)) : ℕ) := by
      simp
    rw [Function.comp_apply, traceSucc_ge p _ hge]
    rfl

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem traceSucc_fib
    (g : SmoothRiemannianMetric I M) (p : ℕ) (x : M) :
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber (I := I) (p + 2 + 1) (p + 1) (traceSuccPerm p) x
        (slotExtendFib (I := I) (M := M) (p + 2) p x
          (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g p x)) =
      CometricDoubleTrace.cometricDoubleTraceFib (I := I) g (p + 1) x := by
  classical
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext fun m => ?_
  rw [show m = Fin.cons (m 0) (Fin.tail m) from (Fin.cons_self_tail m).symm]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber_apply,
    DifferentialGeometry.Geometry.OperatorField.Basic.Connection.slotExtendFib_apply_eval]
  simp only [cometricDoubleTraceFib_toModel, modelDoubleTrace_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Multilinear.Bundle.tensor0S_curry_toModel_apply, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg (Tensor0SSpace.toModel D)
    (traceSucc_tuple p
      (CometricDoubleTrace.cometricLmodel (I := I) g x
        (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis k)))
      ((Module.finBasis ℝ E) k) (Fin.cons (m 0) (Fin.tail m)))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem traceSucc_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M) (p : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g ((p + 1) + 2) (p + 1) x
        ((cometricDoubleTraceField (I := I) g (p + 1)).toSection x) =
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g (p + 2) p x
          ((cometricDoubleTraceField (I := I) g p).toSection x) := by
  rw [cometricDoubleTraceField_toSection, cometricDoubleTraceField_toSection,
    ← traceSucc_fib (I := I) (M := M) g p x,
    Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber]
  exact riemannianFiberNormSq_slotExtendFib_eq (I := I) (M := M) g (p + 2) p x
    (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g p x)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricTrace_riemannianFiberNormSq_p
    (p : ℕ) (g : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g (p + 2) p x
        ((cometricDoubleTraceField (I := I) g p).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ (p + 6) := by
  let d : ℝ := Module.finrank ℝ E
  have hd : (1 : ℝ) ≤ d := by
    dsimp only [d]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hd0 : 0 ≤ d := le_trans (by norm_num) hd
  have hbase :
      riemannianFiberNormSq (I := I) (M := M) g 2 0 x
          ((cometricDoubleTraceField (I := I) g 0).toSection x) ≤ d ^ 6 := by
    have h0 := riemannianFiberNormSq_nonneg (I := I) (M := M) g 2 0 x
      ((cometricDoubleTraceField (I := I) g 0).toSection x)
    have h1 := riemannianFiberNormSq_nonneg (I := I) (M := M) g 3 1 x
      ((cometricDoubleTraceField (I := I) g 1).toSection x)
    have h01 := traceSucc_riemannianFiberNormSq (I := I) (M := M) g 0 x
    have h12 := traceSucc_riemannianFiberNormSq (I := I) (M := M) g 1 x
    have h02 :
        riemannianFiberNormSq (I := I) (M := M) g 2 0 x
            ((cometricDoubleTraceField (I := I) g 0).toSection x) ≤
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            ((cometricDoubleTraceField (I := I) g 2).toSection x) := by
      dsimp only [d] at hd h01 h12
      nlinarith
    exact h02.trans (by
      simpa only [d] using cometricTrace_riemannianFiberNormSq (I := I) (M := M) g x)
  induction p with
  | zero =>
      simpa only [Nat.zero_add] using hbase
  | succ p ih =>
      rw [traceSucc_riemannianFiberNormSq (I := I) (M := M) g p x]
      calc
        (Module.finrank ℝ E : ℝ) *
            riemannianFiberNormSq (I := I) (M := M) g (p + 2) p x
              ((cometricDoubleTraceField (I := I) g p).toSection x) ≤
          d * d ^ (p + 6) := by
            dsimp only [d]
            exact mul_le_mul_of_nonneg_left ih hd0
        _ = d ^ (p + 6) * d := mul_comm _ _
        _ = d ^ ((p + 6) + 1) := (pow_succ d (p + 6)).symm
        _ = d ^ ((p + 1) + 6) := by congr 1

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ricciSelf_twice_eq
    (g : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g +
        Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
          (cometricDoubleTraceField (I := I) g 2) Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulSlotPerm
        + DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g 4 2
              (Equiv.swap (0 : Fin 2) 1)
              (cometricDoubleTraceField (I := I) g 2)) Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulSlotPerm
        - cometricDoubleTraceField (I := I) g 2 := by
  have h :=
    DifferentialGeometry.Geometry.Operator.ricciDeTurckPrincipalCoefficient_self_eq_cometricTrace
      (I := I) (M := M) g
  simp only [h]
  rw [← add_smul]
  norm_num

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricciSelf_eq
    (g : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g =
      (1 / 2 : ℝ) •
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
            (cometricDoubleTraceField (I := I) g 2) Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulSlotPerm
          + DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
              (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g 4 2
                (Equiv.swap (0 : Fin 2) 1)
                (cometricDoubleTraceField (I := I) g 2)) Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulSlotPerm
          - cometricDoubleTraceField (I := I) g 2) :=
  DifferentialGeometry.Geometry.Operator.ricciDeTurckPrincipalCoefficient_self_eq_cometricTrace
    (I := I) (M := M) g

end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition

end
