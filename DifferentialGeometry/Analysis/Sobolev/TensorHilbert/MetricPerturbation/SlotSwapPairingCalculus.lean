module

public import Mathlib.Data.Fin.VecNotation
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Commutation.CovariantDivergence
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.MulAction

public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem unitModel_homTensorRSFieldApply_swap_eq_domDomCongr
    (g : SmoothRiemannianMetric I M) (t : ℕ)
    (F : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 (t + 2) (t + 2) I)
    (hF : ∀ (x : M) (T : TensorRSSpace 0 (t + 2) I x) (D : Tensor0SSpace 0 I x)
      (a b : TangentSpace I x) (m : Fin t → TangentSpace I x),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from
            (show TensorRSSpace 0 (t + 2) I x →L[ℝ] TensorRSSpace 0 (t + 2) I x from F x) T) D)
          (Fin.cons a (Fin.cons b m)) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from T) D)
          (Fin.cons b (Fin.cons a m)))
    (U : SmoothCcTensor g 0 (t + 2)) (y : M) :
    unitModel (I := I) (M := M) g (t + 2)
      (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U) y =
      ContinuousMultilinearMap.domDomCongr
        (Equiv.swap (0 : Fin (t + 2)) (1 : Fin (t + 2)))
        (unitModel (I := I) (M := M) g (t + 2) U y) := by
  refine ContinuousMultilinearMap.ext (fun w => ?_)
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [show w = Fin.cons (w 0) (Matrix.vecTail w) from (Fin.cons_self_tail w).symm]
  rw [show (Matrix.vecTail w) = Fin.cons (Matrix.vecTail w 0) (Matrix.vecTail (Matrix.vecTail w))
    from (Fin.cons_self_tail (Matrix.vecTail w)).symm]
  have hswap : (fun i : Fin (t + 2) => (Fin.cons (w 0) (Fin.cons (Matrix.vecTail w 0) (Matrix.vecTail (Matrix.vecTail w))) : Fin (t + 2) → E) ((Equiv.swap (0 : Fin (t + 2)) (1 : Fin (t + 2))) i)) =
      Fin.cons (Matrix.vecTail w 0) (Fin.cons (w 0) (Matrix.vecTail (Matrix.vecTail w))) := by
    funext i
    simpa only [Matrix.vecCons, Function.comp_apply] using
      congrFun (Matrix.cons_cons_comp_swap_zero_one (w 0) (Matrix.vecTail w 0) (Matrix.vecTail (Matrix.vecTail w))) i
  rw [hswap]
  exact hF y (U.toSection y) (unitTensor (I := I) (M := M) y) (w 0) (Matrix.vecTail w 0)
    (Matrix.vecTail (Matrix.vecTail w))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma homTensorRSFieldApply_add_right_cc (g : SmoothRiemannianMetric I M) (a c : ℕ)
    (Q : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 a c I) (A B : SmoothCcTensor g 0 a) :
    DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 a c Q (A + B) =
      DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 a c Q A + DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M)
        g 0 a c Q B := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 a c Q A +
      DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 a c Q B).toSection x) =
    (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 a c Q A).toSection x +
      (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 a c Q B).toSection x from rfl]
  rw [DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply_toSection, DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply_toSection, DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply_toSection]
  rw [show ((A + B).toSection x : TensorRSSpace 0 a I x) = A.toSection x + B.toSection x from rfl]
  exact ContinuousLinearMap.map_add _ _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem homTensorRSFieldApply_swap_norm_eq (g : SmoothRiemannianMetric I M) (t : ℕ)
    (F : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 (t + 2) (t + 2) I)
    (hF : ∀ (x : M) (T : TensorRSSpace 0 (t + 2) I x) (D : Tensor0SSpace 0 I x)
      (a b : TangentSpace I x) (m : Fin t → TangentSpace I x),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from
            (show TensorRSSpace 0 (t + 2) I x →L[ℝ] TensorRSSpace 0 (t + 2) I x from F x) T) D)
          (Fin.cons a (Fin.cons b m)) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from T) D)
          (Fin.cons b (Fin.cons a m)))
    (U : SmoothCcTensor g 0 (t + 2)) :
    ‖DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U‖ = ‖U‖ := by
  classical
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (t + 2) x
          ((DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 (t + 2) x (U.toSection x) := by
    intro x
    have h := Tensor.CovGrad.Permutation.riemannianFiberNormSq_iteratedCovGrad_eq_of_section_domDomCongr
      (I := I) (M := M) g (t + 2) (Equiv.swap (0 : Fin (t + 2)) (1 : Fin (t + 2))) U
      (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U)
      (fun y => unitModel_homTensorRSFieldApply_swap_eq_domDomCongr (I := I) (M := M) g t F hF U y)
      0 x
    simpa only [CovariantGradient.iteratedCovGrad_zero] using h
  have hsq : ‖DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U‖ ^ 2 = ‖U‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def (I := I) (M := M), SmoothCcTensor.norm_def (I := I) (M := M),
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g 0 (t + 2)
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U),
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g 0 (t + 2) U]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have h1 : (0 : ℝ) ≤ ‖DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U‖ :=
    norm_nonneg _
  have h2 : (0 : ℝ) ≤ ‖U‖ := norm_nonneg _
  rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2, hsq]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem homTensorRSFieldApply_swap_involutive (g : SmoothRiemannianMetric I M) (t : ℕ)
    (F : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 (t + 2) (t + 2) I)
    (hF : ∀ (x : M) (T : TensorRSSpace 0 (t + 2) I x) (D : Tensor0SSpace 0 I x)
      (a b : TangentSpace I x) (m : Fin t → TangentSpace I x),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from
            (show TensorRSSpace 0 (t + 2) I x →L[ℝ] TensorRSSpace 0 (t + 2) I x from F x) T) D)
          (Fin.cons a (Fin.cons b m)) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from T) D)
          (Fin.cons b (Fin.cons a m)))
    (U : SmoothCcTensor g 0 (t + 2)) :
    DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U) = U := by
  refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g (fun x => ?_)
  rw [unitModel_homTensorRSFieldApply_swap_eq_domDomCongr (I := I) (M := M) g t F hF
    (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U) x]
  rw [unitModel_homTensorRSFieldApply_swap_eq_domDomCongr (I := I) (M := M) g t F hF U x]
  refine ContinuousMultilinearMap.ext (fun w => ?_)
  rw [ContinuousMultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext k
  rw [Equiv.swap_apply_self]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem homTensorRSFieldApply_swap_l2Inner_hop (g : SmoothRiemannianMetric I M) (t : ℕ)
    (F : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 (t + 2) (t + 2) I)
    (hF : ∀ (x : M) (T : TensorRSSpace 0 (t + 2) I x) (D : Tensor0SSpace 0 I x)
      (a b : TangentSpace I x) (m : Fin t → TangentSpace I x),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from
            (show TensorRSSpace 0 (t + 2) I x →L[ℝ] TensorRSSpace 0 (t + 2) I x from F x) T) D)
          (Fin.cons a (Fin.cons b m)) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from T) D)
          (Fin.cons b (Fin.cons a m)))
    (A B : SmoothCcTensor g 0 (t + 2)) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (t + 2)
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F A).toFun B.toFun =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (t + 2)
        A.toFun (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F B).toFun := by
  have hinner1 := SmoothCcTensor.inner_def (I := I) (M := M)
    (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F A) B
  have hinner2 := SmoothCcTensor.inner_def (I := I) (M := M)
    A (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F B)
  rw [← hinner1, ← hinner2]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  have hsum : DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F A + B =
      DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F
        (A + DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F B) := by
    rw [homTensorRSFieldApply_add_right_cc (I := I) (M := M) g (t + 2) (t + 2) F A
      (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F B)]
    rw [homTensorRSFieldApply_swap_involutive (I := I) (M := M) g t F hF B]
  rw [hsum]
  rw [homTensorRSFieldApply_swap_norm_eq (I := I) (M := M) g t F hF
    (A + DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F B)]
  rw [homTensorRSFieldApply_swap_norm_eq (I := I) (M := M) g t F hF A]
  rw [homTensorRSFieldApply_swap_norm_eq (I := I) (M := M) g t F hF B]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem unitModel_covGrad_of_unitModel_domDomCongr
    (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : Equiv.Perm (Fin s))
    (S S' : SmoothCcTensor g 0 s)
    (hSS' : ∀ y : M, unitModel (I := I) (M := M) g s S' y =
      ContinuousMultilinearMap.domDomCongr σ (unitModel (I := I) (M := M) g s S y))
    (y : M) :
    unitModel (I := I) (M := M) g (s + 1) (CovariantGradient.covGrad (I := I) (M := M) g 0 s S') y =
      ContinuousMultilinearMap.domDomCongr (Equiv.Perm.decomposeFin.symm (0, σ))
        (unitModel (I := I) (M := M) g (s + 1) (CovariantGradient.covGrad (I := I) (M := M) g 0 s S) y) := by
  classical
  refine ContinuousMultilinearMap.ext (fun w => ?_)
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [unitModel, unitModel]
  rw [CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g 0 s S' y
    (unitTensor (I := I) (M := M) y) w]
  rw [show (fun k : Fin (s + 1) => w ((Equiv.Perm.decomposeFin.symm (0, σ)) k)) =
      Fin.cons (w 0) (fun j : Fin s => Matrix.vecTail w (σ j)) from by
    funext k
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [Equiv.Perm.decomposeFin_symm_apply_zero]
      rfl
    · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
      rfl]
  rw [CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g 0 s S y
    (unitTensor (I := I) (M := M) y)
    (Fin.cons (w 0) (fun j : Fin s => Matrix.vecTail w (σ j)))]
  rw [show Matrix.vecTail (Fin.cons (w 0) (fun j : Fin s => Matrix.vecTail w (σ j))
      : Fin (s + 1) → E) = (fun j : Fin s => Matrix.vecTail w (σ j)) from by
    funext j; simp [Matrix.vecTail, Fin.cons_succ]]
  rw [show (Fin.cons (w 0) (fun j : Fin s => Matrix.vecTail w (σ j))
      : Fin (s + 1) → E) 0 = w 0 from rfl]
  have h := Tensor.CovGrad.Permutation.tensorCovDerivAt_unit_toModel_domDomCongr_of_section (I := I) (M := M)
    g s σ S S' hSS' y
      ((tangentSpaceModelContinuousLinearEquiv (I := I) y).symm (w 0))
  have happ := congrArg (fun T : ContinuousMultilinearMap ℝ
    (fun _ : Fin s => TangentSpace I y) ℝ => T (Matrix.vecTail w)) h
  exact happ

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem homTensorRSFieldApply_swap_rawConnLap_comm (g : SmoothRiemannianMetric I M) (t : ℕ)
    (F : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 (t + 2) (t + 2) I)
    (hF : ∀ (x : M) (T : TensorRSSpace 0 (t + 2) I x) (D : Tensor0SSpace 0 I x)
      (a b : TangentSpace I x) (m : Fin t → TangentSpace I x),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from
            (show TensorRSSpace 0 (t + 2) I x →L[ℝ] TensorRSSpace 0 (t + 2) I x from F x) T) D)
          (Fin.cons a (Fin.cons b m)) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from T) D)
          (Fin.cons b (Fin.cons a m)))
    (U : SmoothCcTensor g 0 (t + 2)) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (t + 2)
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U) =
      DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (t + 2) U) := by
  classical
  set tau : Equiv.Perm (Fin (t + 2)) := Equiv.swap (0 : Fin (t + 2)) (1 : Fin (t + 2)) with htau
  set tau1 : Equiv.Perm (Fin (t + 3)) := Equiv.Perm.decomposeFin.symm (0, tau) with htau1
  set tau2 : Equiv.Perm (Fin (t + 4)) := Equiv.Perm.decomposeFin.symm (0, tau1) with htau2
  have h0 : ∀ y : M, unitModel (I := I) (M := M) g (t + 2)
      (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U) y =
      ContinuousMultilinearMap.domDomCongr tau (unitModel (I := I) (M := M) g (t + 2) U y) :=
    fun y => unitModel_homTensorRSFieldApply_swap_eq_domDomCongr (I := I) (M := M) g t F hF U y
  have h1 : ∀ y : M, unitModel (I := I) (M := M) g (t + 3)
      (CovariantGradient.covGrad (I := I) (M := M) g 0 (t + 2)
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U)) y =
      ContinuousMultilinearMap.domDomCongr tau1
        (unitModel (I := I) (M := M) g (t + 3)
          (CovariantGradient.covGrad (I := I) (M := M) g 0 (t + 2) U) y) :=
    fun y => unitModel_covGrad_of_unitModel_domDomCongr (I := I) (M := M) g (t + 2) tau
      U (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U) h0 y
  have h2 : ∀ y : M, unitModel (I := I) (M := M) g (t + 4)
      (CovariantGradient.covGrad (I := I) (M := M) g 0 (t + 3)
        (CovariantGradient.covGrad (I := I) (M := M) g 0 (t + 2)
          (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U))) y =
      ContinuousMultilinearMap.domDomCongr tau2
        (unitModel (I := I) (M := M) g (t + 4)
          (CovariantGradient.covGrad (I := I) (M := M) g 0 (t + 3)
            (CovariantGradient.covGrad (I := I) (M := M) g 0 (t + 2) U)) y) :=
    fun y => unitModel_covGrad_of_unitModel_domDomCongr (I := I) (M := M) g (t + 3) tau1
      (CovariantGradient.covGrad (I := I) (M := M) g 0 (t + 2) U)
      (CovariantGradient.covGrad (I := I) (M := M) g 0 (t + 2)
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U)) h1 y
  refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g (fun x => ?_)
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  rw [unitModel_rawConnLap_eq_frame_sum_covariantTensor (I := I) g (t + 2)
    (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U) x v]
  rw [unitModel_homTensorRSFieldApply_swap_eq_domDomCongr (I := I) (M := M) g t F hF
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (t + 2) U) x]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [unitModel_rawConnLap_eq_frame_sum_covariantTensor (I := I) g (t + 2) U x (fun k => v (tau k))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h2x := congrArg
    (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin (t + 4) => E) ℝ =>
      T (Fin.cons
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g x i x))
        (Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x i x))
          (fun j => (v j : E))))) (h2 x)
  simp only [ContinuousMultilinearMap.domDomCongr_apply] at h2x
  have hdouble : (fun k : Fin (t + 4) =>
      (Fin.cons
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g x i x))
        (Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x i x))
          (fun j => (v j : E))) : Fin (t + 4) → E)
        ((Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (0, tau))) k)) =
      Fin.cons
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g x i x))
        (Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x i x))
          (fun j => (v (tau j) : E))) := by
    funext k
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [Equiv.Perm.decomposeFin_symm_apply_zero]
      rfl
    · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
      simp only [Equiv.refl_apply, Fin.cons_succ]
      refine Fin.cases ?_ (fun k'' => ?_) k'
      · rw [Equiv.Perm.decomposeFin_symm_apply_zero]
        rfl
      · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
        simp only [Equiv.refl_apply, Fin.cons_succ]
  rw [hdouble] at h2x
  exact h2x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem unitModel_operatorFieldApplication_slotInsertEndoCc_cons
    (g : SmoothRiemannianMetric I M) (s' : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (U : SmoothCcTensor g 0 (s' + 1)) (x : M) (a : E)
    (rest : Fin s' → E) :
    unitModel (I := I) (M := M) g (s' + 1)
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s' + 1) (s' + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s' Λ) U) x
        (Fin.cons a rest) =
      unitModel (I := I) (M := M) g (s' + 1) U x
        (Fin.cons (tangentLinearMapToModel (I := I) (Λ x) a) rest) := by
  rw [unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  rw [show ((show Tensor0SSpace (s' + 1) I x →L[ℝ] Tensor0SSpace (s' + 1) I x from
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s' Λ).toSection x).comp
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s' + 1) I x from
          U.toSection x)) (unitTensor (I := I) (M := M) x) =
      (show Tensor0SSpace (s' + 1) I x →L[ℝ] Tensor0SSpace (s' + 1) I x from
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s' Λ).toSection x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s' + 1) I x from
          U.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection (I := I) (M := M) g s' Λ x]
  rw [slotInsertEndoFib_apply_eval (I := I) (M := M) (s' + 1) 0 x (Λ x)]
  unfold unitModel
  congr 1
  rw [show (Fin.cons a rest : Fin (s' + 1) → E) 0 = a from rfl]
  exact Fin.update_cons_zero _ _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem unitModel_operatorFieldApplication_slotExtend_slotInsertEndoCc_cons
    (g : SmoothRiemannianMetric I M) (s' : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (U : SmoothCcTensor g 0 (s' + 2)) (x : M) (a b : E)
    (m : Fin s' → E) :
    unitModel (I := I) (M := M) g (s' + 2)
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s' + 2) (s' + 2)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s' + 1) (s' + 1)
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s' Λ)) U) x
        (Fin.cons a (Fin.cons b m)) =
      unitModel (I := I) (M := M) g (s' + 2) U x
        (Fin.cons a (Fin.cons (tangentLinearMapToModel (I := I) (Λ x) b) m)) := by
  rw [unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  rw [show ((show Tensor0SSpace (s' + 2) I x →L[ℝ] Tensor0SSpace (s' + 2) I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s' + 1) (s' + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s' Λ)).toSection x).comp
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s' + 2) I x from
          U.toSection x)) (unitTensor (I := I) (M := M) x) =
      (show Tensor0SSpace (s' + 2) I x →L[ℝ] Tensor0SSpace (s' + 2) I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s' + 1) (s' + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s' Λ)).toSection x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s' + 2) I x from
          U.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [OperatorField.Defs.Spectral.slotExtend_toSection]
  rw [OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) (s' + 1) (s' + 1) x _ _
    a (Fin.cons b m)]
  rw [show (show Tensor0SSpace (s' + 1) I x →L[ℝ] Tensor0SSpace (s' + 1) I x from
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s' Λ).toSection x) =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s' + 1) 0 x (Λ x) from
    Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection (I := I) (M := M) g s' Λ x]
  rw [slotInsertEndoFib_apply_eval (I := I) (M := M) (s' + 1) 0 x (Λ x)]
  unfold unitModel
  rw [← Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M)
    (T := (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s' + 2) I x from
      U.toSection x) (unitTensor (I := I) (M := M) x))
    (v0 := a)
    (vs := Fin.cons (tangentLinearMapToModel (I := I) (Λ x) b) m)]
  congr 1
  rw [show (Fin.cons b m : Fin (s' + 1) → E) 0 = b from rfl]
  exact Fin.update_cons_zero _ _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem operatorFieldApplication_slotExtend_slotInsert_homTensorRSFieldApply_swap_conj
    (g : SmoothRiemannianMetric I M) (s' : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (F : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 (s' + 2) (s' + 2) I)
    (hF : ∀ (x : M) (T : TensorRSSpace 0 (s' + 2) I x) (D : Tensor0SSpace 0 I x)
      (a b : TangentSpace I x) (m : Fin s' → TangentSpace I x),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s' + 2) I x from
            (show TensorRSSpace 0 (s' + 2) I x →L[ℝ] TensorRSSpace 0 (s' + 2) I x from F x) T) D)
          (Fin.cons a (Fin.cons b m)) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s' + 2) I x from T) D)
          (Fin.cons b (Fin.cons a m)))
    (U : SmoothCcTensor g 0 (s' + 2)) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s' + 2) (s' + 2)
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s' + 1) (s' + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s' Λ))
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (s' + 2) (s' + 2) F U) =
      DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (s' + 2) (s' + 2) F
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s' + 2) (s' + 2)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (s' + 1) Λ) U) := by
  refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g (fun x => ?_)
  refine ContinuousMultilinearMap.ext (fun w => ?_)
  rw [show w = Fin.cons (w 0) (Matrix.vecTail w) from (Fin.cons_self_tail w).symm]
  rw [show (Matrix.vecTail w) = Fin.cons (Matrix.vecTail w 0) (Matrix.vecTail (Matrix.vecTail w))
    from (Fin.cons_self_tail (Matrix.vecTail w)).symm]
  rw [unitModel_operatorFieldApplication_slotExtend_slotInsertEndoCc_cons (I := I) (M := M) g s' Λ
    (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (s' + 2) (s' + 2) F U) x
    (w 0) (Matrix.vecTail w 0) (Matrix.vecTail (Matrix.vecTail w))]
  rw [show unitModel (I := I) (M := M) g (s' + 2)
      (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (s' + 2) (s' + 2) F U) x
      (Fin.cons (w 0)
        (Fin.cons (tangentLinearMapToModel (I := I) (Λ x) (Matrix.vecTail w 0))
          (Matrix.vecTail (Matrix.vecTail w)))) =
      unitModel (I := I) (M := M) g (s' + 2) U x
        (Fin.cons (tangentLinearMapToModel (I := I) (Λ x) (Matrix.vecTail w 0))
          (Fin.cons (w 0) (Matrix.vecTail (Matrix.vecTail w)))) from by
    rw [unitModel_homTensorRSFieldApply_swap_eq_domDomCongr (I := I) (M := M) g s' F hF U x,
      ContinuousMultilinearMap.domDomCongr_apply,
      (show (fun i : Fin (s' + 2) => (Fin.cons (w 0) (Fin.cons (tangentLinearMapToModel (I := I) (Λ x) (Matrix.vecTail w 0)) (Matrix.vecTail (Matrix.vecTail w))) : Fin (s' + 2) → E) ((Equiv.swap (0 : Fin (s' + 2)) (1 : Fin (s' + 2))) i)) =
        Fin.cons (tangentLinearMapToModel (I := I) (Λ x) (Matrix.vecTail w 0)) (Fin.cons (w 0) (Matrix.vecTail (Matrix.vecTail w))) from by
        funext i
        simpa only [Matrix.vecCons, Function.comp_apply] using
          congrFun (Matrix.cons_cons_comp_swap_zero_one (w 0) (tangentLinearMapToModel (I := I) (Λ x) (Matrix.vecTail w 0)) (Matrix.vecTail (Matrix.vecTail w))) i)]]
  rw [unitModel_homTensorRSFieldApply_swap_eq_domDomCongr (I := I) (M := M) g s' F hF
    (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s' + 2) (s' + 2)
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (s' + 1) Λ) U) x,
    ContinuousMultilinearMap.domDomCongr_apply,
    (show (fun i : Fin (s' + 2) => (Fin.cons (w 0) (Fin.cons (Matrix.vecTail w 0) (Matrix.vecTail (Matrix.vecTail w))) : Fin (s' + 2) → E) ((Equiv.swap (0 : Fin (s' + 2)) (1 : Fin (s' + 2))) i)) =
      Fin.cons (Matrix.vecTail w 0) (Fin.cons (w 0) (Matrix.vecTail (Matrix.vecTail w))) from by
      funext i
      simpa only [Matrix.vecCons, Function.comp_apply] using
        congrFun (Matrix.cons_cons_comp_swap_zero_one (w 0) (Matrix.vecTail w 0) (Matrix.vecTail (Matrix.vecTail w))) i)]
  rw [show (Fin.cons (Matrix.vecTail w 0)
      (Fin.cons (w 0) (Matrix.vecTail (Matrix.vecTail w))) : Fin (s' + 2) → E) =
      Fin.cons (Matrix.vecTail w 0)
        (Fin.cons (w 0) (Matrix.vecTail (Matrix.vecTail w))) from by
    congr 1]
  rw [unitModel_operatorFieldApplication_slotInsertEndoCc_cons (I := I) (M := M) g (s' + 1) Λ U x
    (Matrix.vecTail w 0)
    (Fin.cons (w 0) (Matrix.vecTail (Matrix.vecTail w)))]

end Sobolev
end Analysis
end DifferentialGeometry

end
