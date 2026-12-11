module

public import DifferentialGeometry.Geometry.Operator.Tensor.CometricRaise
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Abs
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma norm_iteratedCovGrad_domDomCongrSection_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : Equiv.Perm (Fin s))
    (S : SmoothCcTensor g 0 s) (n : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 0 s n (domDomCongrSection (I := I) g σ S)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 s n S‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Analysis.Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq,
    Analysis.Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq]
  have hpt : (fun x => riemannianFiberNormSq (I := I) (M := M) g 0 (s + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 0 s n
          (domDomCongrSection (I := I) g σ S)).toSection x)) =
      (fun x => riemannianFiberNormSq (I := I) (M := M) g 0 (s + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 0 s n S).toSection x)) :=
    funext fun x =>
      riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) g σ S n x
  rw [hpt]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma norm_iteratedCovGrad_ccTensor02Symm_le
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) (m : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 m (SectionDifference.ccTensor02Symm (I := I) g P)‖ ≤
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 m P‖ := by
  rw [SectionDifference.iteratedCovGrad_ccTensor02Symm_eq (I := I) g P m]
  refine le_trans (norm_add_le _ _) ?_
  simp only [norm_smul, Real.norm_eq_abs]
  rw [norm_iteratedCovGrad_domDomCongrSection_eq (I := I) g 2 (Equiv.swap 0 1) P m,
    show |(1 / 2 : ℝ)| = 1 / 2 from by norm_num]
  linarith

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem norm_iteratedCovGrad_koszulCovec_le
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) (n : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n (Operator.Tensor.koszulCovecCc (I := I) g P)‖ ≤
      (3 / 2) * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (n + 1) P‖ := by
  set W : SmoothCcTensor g 0 3 := Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) g P with hW
  set DA : SmoothCcTensor g 0 3 :=
    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 3) 2) W with hDA
  set DB : SmoothCcTensor g 0 3 := domDomCongrSection (I := I) g (finRotate 3) W with hDB
  set DC : SmoothCcTensor g 0 3 :=
    domDomCongrSection (I := I) g (Equiv.swap (1 : Fin 3) 2) W with hDC
  have hkos : Operator.Tensor.koszulCovecCc (I := I) g P = (1 / 2 : ℝ) • (DA + DB - DC) := by
    rw [Operator.Tensor.koszulCovecCc, hDA, hDB, hDC, hW]
  have hWeq : ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n W‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (n + 1) (SectionDifference.ccTensor02Symm (I := I) g P)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
      Analysis.Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq,
      Analysis.Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq, hW, Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3_def]
    have hpt : (fun x => riemannianFiberNormSq (I := I) (M := M) g 0 (3 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 3 n
            (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (SectionDifference.ccTensor02Symm (I := I) g P))).toSection x)) =
        (fun x => riemannianFiberNormSq (I := I) (M := M) g 0 (2 + (n + 1)) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 (n + 1) (SectionDifference.ccTensor02Symm (I := I) g P)).toSection x)) :=
      funext fun x =>
        Analysis.Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) g 0 2 n
          (SectionDifference.ccTensor02Symm (I := I) g P) x
    rw [hpt]
  have hDAeq : ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n DA‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n W‖ := by
    rw [hDA]; exact norm_iteratedCovGrad_domDomCongrSection_eq (I := I) g 3 _ W n
  have hDBeq : ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n DB‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n W‖ := by
    rw [hDB]; exact norm_iteratedCovGrad_domDomCongrSection_eq (I := I) g 3 _ W n
  have hDCeq : ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n DC‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n W‖ := by
    rw [hDC]; exact norm_iteratedCovGrad_domDomCongrSection_eq (I := I) g 3 _ W n
  have hsymm_le := norm_iteratedCovGrad_ccTensor02Symm_le (I := I) g P (n + 1)
  have hWbound : ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n W‖ ≤
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (n + 1) P‖ := le_trans (le_of_eq hWeq) hsymm_le
  have htri : ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n (DA + DB - DC)‖ ≤
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n DA‖ + ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n DB‖ +
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 n DC‖ := by
    rw [show DA + DB - DC = DA + DB + (-DC) from by abel, iteratedCovGrad_add,
      iteratedCovGrad_add, iteratedCovGrad_neg]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_neg]
    exact add_le_add (norm_add_le _ _) le_rfl
  rw [hDAeq, hDBeq, hDCeq] at htri
  rw [hkos, iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs,
    show |(1 / 2 : ℝ)| = 1 / 2 from by norm_num]
  linarith [htri, hWbound]

end DifferentialGeometry.Geometry.Connection

end
