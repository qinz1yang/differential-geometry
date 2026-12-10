module

public import DifferentialGeometry.Geometry.TensorField.Mixed.Field

public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Nabla0SFunAgreement
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantSumCross
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Recast
public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Iterated
public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.GradientField
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.IntervalCases
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (covariantTensorInnerPointwise lowerAllUpperIndices lowerAllUpperIndices_apply tensorInnerPointwise)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg tensorInnerPointwise_0s_eq_diag_sum_orthoFrame)

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative


open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def ccUnitField (g : SmoothRiemannianMetric I M) (s : ℕ) (W : SmoothCcTensor g 0 s) :
    TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ s :=
  MixedSection.toMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
    (E := (TangentSpace I : M → Type _)) ∞ W.toSection

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma ccUnitField_apply (g : SmoothRiemannianMetric I M) (s : ℕ)
    (W : SmoothCcTensor g 0 s) (x : M) :
    ccUnitField (I := I) g s W x =
      (show TensorField.Tensor0SSpace 0 I x →L[ℝ] TensorField.Tensor0SSpace s I x from W.toSection x)
        (TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma ccUnitField_recast (g g' : SmoothRiemannianMetric I M) (s : ℕ)
    (W : SmoothCcTensor g 0 s) :
    ccUnitField (I := I) g' s (W.recast (g' := g')) = ccUnitField (I := I) g s W := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem iterCovGrad_unit_eq (g : SmoothRiemannianMetric I M) (s : ℕ)
    (W : SmoothCcTensor g 0 s) (j : ℕ) :
    (fun x : M => (show TensorField.Tensor0SSpace 0 I x →L[ℝ] TensorField.Tensor0SSpace (s + j) I x from
        (iteratedCovGrad (I := I) g 0 s j W).toSection x)
        (TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) =
      (fun x : M => iterCov (I := I) g s (ccUnitField (I := I) g s W) j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    set Tj : SmoothCcTensor g 0 (s + j) := iteratedCovGrad (I := I) g 0 s j W with hTj
    change (show TensorField.Tensor0SSpace 0 I x →L[ℝ] TensorField.Tensor0SSpace ((s + j) + 1) I x from
        (covGrad (I := I) (M := M) g 0 (s + j) Tj).toSection x)
        (TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      iterCov (I := I) g s (ccUnitField (I := I) g s W) (j + 1) x
    apply TensorField.tensor0SSpace_ext (I := I) (s + j + 1) x
    intro v
    change TensorField.Tensor0SSpace.eval
        ((show TensorField.Tensor0SSpace 0 I x →L[ℝ] TensorField.Tensor0SSpace ((s + j) + 1) I x from
          (covGrad (I := I) (M := M) g 0 (s + j) Tj).toSection x)
          (TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) v =
      TensorField.Tensor0SSpace.eval
        (iterCov (I := I) g s (ccUnitField (I := I) g s W) (j + 1) x) v
    obtain ⟨X, hXx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x (v 0)
    have hcons : v = Fin.cons (v 0) (Matrix.vecTail v) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro k; simp [Matrix.vecTail]
    rw [covGrad_apply_unit_eval (I := I) (M := M) g (s + j) Tj x v]
    rw [tensorCovDerivAt_def (I := I) (M := M) g 0 (s + j) Tj x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0)),
      ContinuousLinearEquiv.symm_apply_apply]
    rw [covDeriv_unit_eval_eq (I := I) (M := M) g (s + j) (Tj.toSection) x (v 0)]
    rw [ih]
    rw [← hXx]
    rw [← nabla0SFun_eq_tensor0SCovariantDerivative (I := I) g (s + j) X
      (iterCov (I := I) g s (ccUnitField (I := I) g s W) j) x]
    rw [iterCov_succ, covStep_apply]
    have hcons2 : v = Fin.cons (X x) (Matrix.vecTail v) := by rw [hXx]; exact hcons
    conv_rhs => rw [hcons2]
    rw [TensorNabla.Iterated.totalNabla0SFun_eval_section (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + j) (leviCivitaConnection (I := I) g) X
      (iterCov (I := I) g s (ccUnitField (I := I) g s W) j) x (Matrix.vecTail v)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma lowerAllUpper0_unit (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (W : SmoothCcTensor g 0 s) (w : Fin (0 + s) → TangentSpace I x) :
    lowerAllUpperIndices (I := I) (M := M) g 0 s x
        (TensorField.TensorRSSpace.toModel
          (show TensorField.Tensor0SSpace 0 I x →L[ℝ] TensorField.Tensor0SSpace s I x from W.toSection x))
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (w i)) =
      (show TensorField.Tensor0SSpace 0 I x →L[ℝ] TensorField.Tensor0SSpace s I x from W.toSection x)
        (TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) (fun j : Fin s => w (Fin.natAdd 0 j)) := by
  rw [lowerAllUpperIndices_apply, separableFormAt_zero]
  rw [show (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) =
      TensorField.Tensor0SSpace.toModel (TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) from rfl]
  rw [← toModel_tensorRS_apply (I := I) (M := M) 0 s x (W.toSection x)
    (TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq0_unit_eq (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (W : SmoothCcTensor g 0 s) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x (W.toSection x) =
      normSq0S (I := I) g x s (ccUnitField (I := I) g s W x) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g 0 s x
    (W.toSection x)]
  rw [show tensorInnerPointwise (I := I) (M := M) g 0 s x
        (TensorField.TensorRSSpace.toModel (W.toSection x)) (TensorField.TensorRSSpace.toModel (W.toSection x)) =
      covariantTensorInnerPointwise (I := I) (M := M) (0 + s) g x
        (lowerAllUpperIndices (I := I) (M := M) g 0 s x
          (TensorField.TensorRSSpace.toModel (W.toSection x)))
        (lowerAllUpperIndices (I := I) (M := M) g 0 s x
          (TensorField.TensorRSSpace.toModel (W.toSection x))) from rfl]
  rw [tensorInnerPointwise_0s_eq_diag_sum_orthoFrame (I := I) (M := M) g x (0 + s)
    basis hON _ _]
  rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON) _]
  symm
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (finCongr (Nat.zero_add s).symm)
      (finCongr (show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl)))
      _ _ ?_
  intro slots
  rw [TensorField.Coordinates.component0S_apply]
  rw [show ccUnitField (I := I) g s W x =
      (show TensorField.Tensor0SSpace 0 I x →L[ℝ] TensorField.Tensor0SSpace s I x from W.toSection x)
        (TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) from rfl]
  rw [lowerAllUpper0_unit (I := I) g s x W]
  rw [sq]
  congr 1 <;>
    (congr 1; funext a;
     simp only [Equiv.arrowCongr_apply, Function.comp_apply];
     congr 1;
     apply Fin.ext;
     simp)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem riemannianFiberNormSq_iterCovGrad_eq (g : SmoothRiemannianMetric I M) (s j : ℕ)
    (W : SmoothCcTensor g 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + j) x
        ((iteratedCovGrad (I := I) g 0 s j W).toSection x) =
      normSq0S (I := I) g x (s + j)
        (iterCov (I := I) g s (ccUnitField (I := I) g s W) j x) := by
  have h : ccUnitField (I := I) g (s + j) (iteratedCovGrad (I := I) g 0 s j W) x =
      iterCov (I := I) g s (ccUnitField (I := I) g s W) j x :=
    congrFun (iterCovGrad_unit_eq (I := I) g s W j) x
  rw [riemannianFiberNormSq0_unit_eq (I := I) g (s + j) x (iteratedCovGrad (I := I) g 0 s j W)]
  exact congrArg (normSq0S (I := I) g x (s + j)) h

def jetOnePt (n : ℕ) (Λ Λ' : ℝ) (r : ℕ) : ℝ :=
  Real.sqrt (Λ ^ (r + 1)) *
    (1 + Dtower n ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) r (fun _ => 0) 1)

lemma jetOnePt_nonneg {Λ Λ' : ℝ} (hΛ' : 0 ≤ Λ') (n r : ℕ) :
    0 ≤ jetOnePt n Λ Λ' r := by
  have hq : (0 : ℝ) ≤ (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ') :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hΛ')
  have hD : (0 : ℝ) ≤
      Dtower n ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) r (fun _ => 0) 1 :=
    Dtower_nonneg n hq r (fun _ => le_refl 0) 1
  exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one hD)

private lemma raccTwoNonneg {Λ Λ' Λ'' : ℝ} (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ') (hΛ'' : 0 ≤ Λ'')
    (n r : ℕ) (m : ℕ) :
    0 ≤ (if m = 1 then
      (r : ℝ) * Real.sqrt ((n : ℝ) ^ (r + 2)) *
        (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) + (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
      else 0) := by
  split
  · have h1 : (0 : ℝ) ≤ Λ'' + Λ * Λ' ^ 2 := add_nonneg hΛ'' (mul_nonneg hΛ (sq_nonneg Λ'))
    have h2 : (0 : ℝ) ≤ 3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) := mul_nonneg (by positivity) h1
    have h3 : (0 : ℝ) ≤ (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ') :=
      mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hΛ')
    have h4 : (0 : ℝ) ≤ (r : ℝ) * Real.sqrt ((n : ℝ) ^ (r + 2)) := by positivity
    exact mul_nonneg h4 (add_nonneg h2 h3)
  · exact le_refl 0

def jetTowerPt (n : ℕ) (Λ Λ' Λ'' : ℝ) (r : ℕ) : ℝ :=
  Real.sqrt (Λ ^ (r + 2)) *
    (1
      + Dtower n ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) r (fun _ => 0) 1
      + Dtower n ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) r
          (fun m => if m = 1 then
            (r : ℝ) * Real.sqrt ((n : ℝ) ^ (r + 2)) *
              (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) + (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
            else 0) 2)

lemma jetTowerPt_nonneg {Λ Λ' Λ'' : ℝ} (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ') (hΛ'' : 0 ≤ Λ'')
    (n r : ℕ) : 0 ≤ jetTowerPt n Λ Λ' Λ'' r := by
  have hq : (0 : ℝ) ≤ (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ') :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hΛ')
  have hD1 : (0 : ℝ) ≤ Dtower n ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) r (fun _ => 0) 1 :=
    Dtower_nonneg n hq r (fun _ => le_refl 0) 1
  have hD2 : (0 : ℝ) ≤ Dtower n ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) r
      (fun m => if m = 1 then
        (r : ℝ) * Real.sqrt ((n : ℝ) ^ (r + 2)) *
          (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) + (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
        else 0) 2 :=
    Dtower_nonneg n hq r (raccTwoNonneg hΛ hΛ' hΛ'' n r) 2
  unfold jetTowerPt
  have := Real.sqrt_nonneg (Λ ^ (r + 2))
  nlinarith

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem covStepZero (gRef : SmoothRiemannianMetric I M) (s : ℕ) :
    covStep (I := I) gRef s 0 = 0 := by
  have h := covStep_add (I := I) gRef s 0 0
  rw [add_zero] at h
  have hc : covStep (I := I) gRef s 0 + covStep (I := I) gRef s 0 =
      covStep (I := I) gRef s 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel hc

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem sqrt_normSq0S_zero (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) :
    Real.sqrt (normSq0S (I := I) g x s (0 : TensorField.Tensor0SSpace s I x)) = 0 := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON)]
  rw [show (∑ slots : Fin s → Fin (Module.finrank Real (TangentSpace I x)),
      (TensorField.Coordinates.component0S (I := I) basis (0 : TensorField.Tensor0SSpace s I x) slots) ^ 2) = 0 from ?_]
  · exact Real.sqrt_zero
  · refine Finset.sum_eq_zero (fun slots _ => ?_)
    rw [TensorField.Coordinates.component0S_apply]; simp

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [CompactSpace M] [I.Boundaryless] in
private theorem towerCrossOne_le
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Λ' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ')
    (s : ℕ)
    (U : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    {j : ℕ} (hj : j ≤ 1) (x : M) :
    Real.sqrt (normSq0S (I := I) g₀ x (s + j) (iterCov (I := I) gBase s U j x)) ≤
      (1 + Dtower (Module.finrank ℝ E)
        ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) s (fun _ => 0) 1) *
        ∑ k ∈ Finset.range 2,
          Real.sqrt (normSq0S (I := I) g₀ x (s + k)
            (iterCov (I := I) g₀ s U k x)) := by
  classical
  have hΛ'nn : (0 : ℝ) ≤ Λ' :=
    le_trans (Real.sqrt_nonneg _) (hjet x (Set.mem_univ x))
  have hq : (0 : ℝ) ≤ (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ') :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hΛ'nn)
  have hD : (0 : ℝ) ≤ Dtower (Module.finrank ℝ E)
      ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) s (fun _ => 0) 1 :=
    Dtower_nonneg _ hq s (fun _ => le_refl 0) 1
  have hS2 : (0 : ℝ) ≤ ∑ k ∈ Finset.range 2,
      Real.sqrt (normSq0S (I := I) g₀ x (s + k)
        (iterCov (I := I) g₀ s U k x)) :=
    Finset.sum_nonneg (fun k _ => Real.sqrt_nonneg _)
  interval_cases j
  · have hterm : Real.sqrt (normSq0S (I := I) g₀ x (s + 0)
        (iterCov (I := I) gBase s U 0 x)) ≤
        ∑ k ∈ Finset.range 2,
          Real.sqrt (normSq0S (I := I) g₀ x (s + k)
            (iterCov (I := I) g₀ s U k x)) :=
      Finset.single_le_sum
        (f := fun k => Real.sqrt (normSq0S (I := I) g₀ x (s + k)
          (iterCov (I := I) g₀ s U k x)))
        (fun k _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr (by norm_num))
    nlinarith
  · have hacc : ∀ m, m < 1 →
        Real.sqrt (normSq0S (I := I) g₀ x (s + m + 1)
            (covStep (I := I) g₀ (s + m)
              (telescAccum (I := I) gBase g₀ s U m) x)) ≤
          (fun _ : ℕ => (0 : ℝ)) m * ∑ k ∈ Finset.range (m + 2),
            Real.sqrt (normSq0S (I := I) g₀ x (s + k)
              (iterCov (I := I) g₀ s U k x)) := by
      intro m hm
      have hm0 : m = 0 := Nat.lt_one_iff.mp hm
      subst hm0
      rw [show telescAccum (I := I) gBase g₀ s U 0 = 0 from rfl,
        covStepZero (I := I) g₀ (s + 0)]
      simp only [ContMDiffSection.coe_zero, Pi.zero_apply, sqrt_normSq0S_zero,
        zero_mul, le_refl]
    have h1 := sqrt_normSq_iterCov_le_of_metricUniformEquivalent (I := I) gBase g₀ s U x (fun _ => (0 : ℝ))
      (fun _ => le_refl 0) hEq hjet (Set.mem_univ x) 1 hacc
    nlinarith

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem sqrtRiemannianFiberNormSq_one_le
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Λ' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ')
    (s : ℕ) (T : SmoothCcTensor g₀ 0 s) {j : ℕ} (hj : j ≤ 1) (x : M) :
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M) gBase 0 (s + j) x
        ((iteratedCovGrad (I := I) gBase 0 s j (T.recast (g' := gBase))).toSection x)) ≤
      jetOnePt (Module.finrank ℝ E) Λ Λ' s *
        ∑ k ∈ Finset.range 2,
          Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + k) x
            ((iteratedCovGrad (I := I) g₀ 0 s k T).toSection x)) := by
  classical
  have hL : riemannianFiberNormSq (I := I) (M := M) gBase 0 (s + j) x
        ((iteratedCovGrad (I := I) gBase 0 s j (T.recast (g' := gBase))).toSection x) =
      normSq0S (I := I) gBase x (s + j)
        (iterCov (I := I) gBase s (ccUnitField (I := I) g₀ s T) j x) := by
    rw [riemannianFiberNormSq_iterCovGrad_eq (I := I) gBase s j (T.recast (g' := gBase)) x,
      ccUnitField_recast (I := I) g₀ gBase s T]
  have hR : ∀ k : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + k) x
        ((iteratedCovGrad (I := I) g₀ 0 s k T).toSection x) =
      normSq0S (I := I) g₀ x (s + k)
        (iterCov (I := I) g₀ s (ccUnitField (I := I) g₀ s T) k x) :=
    fun k => riemannianFiberNormSq_iterCovGrad_eq (I := I) g₀ s k T x
  rw [hL]
  rw [show (∑ k ∈ Finset.range 2,
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + k) x
        ((iteratedCovGrad (I := I) g₀ 0 s k T).toSection x))) =
      ∑ k ∈ Finset.range 2,
        Real.sqrt (normSq0S (I := I) g₀ x (s + k)
          (iterCov (I := I) g₀ s (ccUnitField (I := I) g₀ s T) k x)) from
    Finset.sum_congr rfl (fun k _ => by rw [hR k])]
  have hfib := covsumCross_fibNorm (I := I) g₀ gBase
    (metricUniformEquivalentOn_symm (I := I) hEq) x (s + j)
    (iterCov (I := I) gBase s (ccUnitField (I := I) g₀ s T) j x)
  have htow := towerCrossOne_le (I := I) gBase g₀ hEq hjet s
    (ccUnitField (I := I) g₀ s T) hj x
  have hle : Λ ^ (s + j) ≤ Λ ^ (s + 1) := by
    refine pow_le_pow_right₀ hEq.1 ?_
    omega
  have hpow : Real.sqrt (Λ ^ (s + j)) ≤ Real.sqrt (Λ ^ (s + 1)) :=
    Real.sqrt_le_sqrt hle
  have hnn : (0 : ℝ) ≤ Real.sqrt (normSq0S (I := I) g₀ x (s + j)
      (iterCov (I := I) gBase s (ccUnitField (I := I) g₀ s T) j x)) :=
    Real.sqrt_nonneg _
  unfold jetOnePt
  calc
    Real.sqrt (normSq0S (I := I) gBase x (s + j)
        (iterCov (I := I) gBase s (ccUnitField (I := I) g₀ s T) j x))
        ≤ Real.sqrt (Λ ^ (s + j)) *
          Real.sqrt (normSq0S (I := I) g₀ x (s + j)
            (iterCov (I := I) gBase s (ccUnitField (I := I) g₀ s T) j x)) := hfib
    _ ≤ Real.sqrt (Λ ^ (s + 1)) *
          ((1 + Dtower (Module.finrank ℝ E)
              ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) s (fun _ => 0) 1) *
            ∑ k ∈ Finset.range 2,
              Real.sqrt (normSq0S (I := I) g₀ x (s + k)
                (iterCov (I := I) g₀ s (ccUnitField (I := I) g₀ s T) k x))) :=
      mul_le_mul hpow htow hnn (Real.sqrt_nonneg _)
    _ = Real.sqrt (Λ ^ (s + 1)) *
          (1 + Dtower (Module.finrank ℝ E)
              ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) s (fun _ => 0) 1) *
            ∑ k ∈ Finset.range 2,
              Real.sqrt (normSq0S (I := I) g₀ x (s + k)
                (iterCov (I := I) g₀ s (ccUnitField (I := I) g₀ s T) k x)) := by ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem towerCross_le
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Λ' Λ'' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ')
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 gBase g₀ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 gBase g₀ Λ'')
    (s : ℕ)
    (U : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    {j : ℕ} (hj : j ≤ 2) (x : M) :
    Real.sqrt (normSq0S (I := I) g₀ x (s + j) (iterCov (I := I) gBase s U j x)) ≤
      (1
        + Dtower (Module.finrank ℝ E) ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) s
            (fun _ => 0) 1
        + Dtower (Module.finrank ℝ E) ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) s
            (fun m => if m = 1 then
              (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) *
                (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) +
                  (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
              else 0) 2) *
        ∑ k ∈ Finset.range 3,
          Real.sqrt (normSq0S (I := I) g₀ x (s + k) (iterCov (I := I) g₀ s U k x)) := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hEq.1
  have hΛ'nn : (0 : ℝ) ≤ Λ' := le_trans (Real.sqrt_nonneg _) (hjet x (Set.mem_univ x))
  have hΛ''nn : (0 : ℝ) ≤ Λ'' := le_trans (Real.sqrt_nonneg _) (hJet2 x (Set.mem_univ x))
  have hq : (0 : ℝ) ≤ (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ') :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hΛ'nn)
  have hD1 : (0 : ℝ) ≤ Dtower (Module.finrank ℝ E)
      ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) s (fun _ => 0) 1 :=
    Dtower_nonneg _ hq s (fun _ => le_refl 0) 1
  have hD2 : (0 : ℝ) ≤ Dtower (Module.finrank ℝ E)
      ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) s
      (fun m => if m = 1 then
        (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) *
          (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) + (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
        else 0) 2 :=
    Dtower_nonneg _ hq s (raccTwoNonneg hΛ0 hΛ'nn hΛ''nn _ s) 2
  have hS3 : (0 : ℝ) ≤ ∑ k ∈ Finset.range 3,
      Real.sqrt (normSq0S (I := I) g₀ x (s + k) (iterCov (I := I) g₀ s U k x)) :=
    Finset.sum_nonneg (fun k _ => Real.sqrt_nonneg _)
  interval_cases j
  · have hterm : Real.sqrt (normSq0S (I := I) g₀ x (s + 0) (iterCov (I := I) gBase s U 0 x)) ≤
        ∑ k ∈ Finset.range 3,
          Real.sqrt (normSq0S (I := I) g₀ x (s + k) (iterCov (I := I) g₀ s U k x)) :=
      Finset.single_le_sum
        (f := fun k => Real.sqrt (normSq0S (I := I) g₀ x (s + k)
          (iterCov (I := I) g₀ s U k x)))
        (fun k _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr (by norm_num))
    nlinarith
  · have hacc : ∀ m, m < 1 →
        Real.sqrt (normSq0S (I := I) g₀ x (s + m + 1)
            (covStep (I := I) g₀ (s + m) (telescAccum (I := I) gBase g₀ s U m) x)) ≤
          (fun _ : ℕ => (0 : ℝ)) m * ∑ k ∈ Finset.range (m + 2),
            Real.sqrt (normSq0S (I := I) g₀ x (s + k) (iterCov (I := I) g₀ s U k x)) := by
      intro m hm
      have hm0 : m = 0 := Nat.lt_one_iff.mp hm
      subst hm0
      rw [show telescAccum (I := I) gBase g₀ s U 0 = 0 from rfl,
        covStepZero (I := I) g₀ (s + 0)]
      simp only [ContMDiffSection.coe_zero, Pi.zero_apply, sqrt_normSq0S_zero, zero_mul, le_refl]
    have h1 := sqrt_normSq_iterCov_le_of_metricUniformEquivalent (I := I) gBase g₀ s U x (fun _ => (0 : ℝ))
      (fun _ => le_refl 0) hEq hjet (Set.mem_univ x) 1 hacc
    have hsubset : Finset.range 2 ⊆ Finset.range 3 := by
      intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    have hsub : ∑ k ∈ Finset.range 2,
        Real.sqrt (normSq0S (I := I) g₀ x (s + k) (iterCov (I := I) g₀ s U k x)) ≤
        ∑ k ∈ Finset.range 3,
          Real.sqrt (normSq0S (I := I) g₀ x (s + k) (iterCov (I := I) g₀ s U k x)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => Real.sqrt_nonneg _)
    nlinarith
  · have h2 := sqrt_normSq_iterCov_two_le_of_metricUniformEquivalent (I := I) gBase g₀ s U x hEq hjet hJet1 hJet2 (Set.mem_univ x)
    nlinarith

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem sqrtRiemannianFiberNormSq_cross_le
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Λ' Λ'' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ')
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 gBase g₀ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 gBase g₀ Λ'')
    (s : ℕ) (T : SmoothCcTensor g₀ 0 s) {j : ℕ} (hj : j ≤ 2) (x : M) :
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M) gBase 0 (s + j) x
        ((iteratedCovGrad (I := I) gBase 0 s j (T.recast (g' := gBase))).toSection x)) ≤
      jetTowerPt (Module.finrank ℝ E) Λ Λ' Λ'' s *
        ∑ k ∈ Finset.range 3,
          Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + k) x
            ((iteratedCovGrad (I := I) g₀ 0 s k T).toSection x)) := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hEq.1
  have hL : riemannianFiberNormSq (I := I) (M := M) gBase 0 (s + j) x
        ((iteratedCovGrad (I := I) gBase 0 s j (T.recast (g' := gBase))).toSection x) =
      normSq0S (I := I) gBase x (s + j)
        (iterCov (I := I) gBase s (ccUnitField (I := I) g₀ s T) j x) := by
    rw [riemannianFiberNormSq_iterCovGrad_eq (I := I) gBase s j (T.recast (g' := gBase)) x,
      ccUnitField_recast (I := I) g₀ gBase s T]
  have hR : ∀ k : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + k) x
        ((iteratedCovGrad (I := I) g₀ 0 s k T).toSection x) =
      normSq0S (I := I) g₀ x (s + k)
        (iterCov (I := I) g₀ s (ccUnitField (I := I) g₀ s T) k x) :=
    fun k => riemannianFiberNormSq_iterCovGrad_eq (I := I) g₀ s k T x
  rw [hL]
  rw [show (∑ k ∈ Finset.range 3,
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + k) x
        ((iteratedCovGrad (I := I) g₀ 0 s k T).toSection x))) =
      ∑ k ∈ Finset.range 3,
        Real.sqrt (normSq0S (I := I) g₀ x (s + k)
          (iterCov (I := I) g₀ s (ccUnitField (I := I) g₀ s T) k x)) from
    Finset.sum_congr rfl (fun k _ => by rw [hR k])]
  have hfib := covsumCross_fibNorm (I := I) g₀ gBase
    (metricUniformEquivalentOn_symm (I := I) hEq) x (s + j)
    (iterCov (I := I) gBase s (ccUnitField (I := I) g₀ s T) j x)
  have htow := towerCross_le (I := I) gBase g₀ hEq hjet hJet1 hJet2 s
    (ccUnitField (I := I) g₀ s T) hj x
  have hle : Λ ^ (s + j) ≤ Λ ^ (s + 2) := by
    refine pow_le_pow_right₀ hEq.1 ?_
    omega
  have hpow : Real.sqrt (Λ ^ (s + j)) ≤ Real.sqrt (Λ ^ (s + 2)) := Real.sqrt_le_sqrt hle
  have hnn : (0 : ℝ) ≤ Real.sqrt (normSq0S (I := I) g₀ x (s + j)
      (iterCov (I := I) gBase s (ccUnitField (I := I) g₀ s T) j x)) := Real.sqrt_nonneg _
  unfold jetTowerPt
  calc Real.sqrt (normSq0S (I := I) gBase x (s + j)
        (iterCov (I := I) gBase s (ccUnitField (I := I) g₀ s T) j x))
      ≤ Real.sqrt (Λ ^ (s + j)) * Real.sqrt (normSq0S (I := I) g₀ x (s + j)
          (iterCov (I := I) gBase s (ccUnitField (I := I) g₀ s T) j x)) := hfib
    _ ≤ Real.sqrt (Λ ^ (s + 2)) *
          ((1
            + Dtower (Module.finrank ℝ E) ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) s
                (fun _ => 0) 1
            + Dtower (Module.finrank ℝ E) ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) s
                (fun m => if m = 1 then
                  (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) *
                    (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) +
                      (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
                  else 0) 2) *
            ∑ k ∈ Finset.range 3,
              Real.sqrt (normSq0S (I := I) g₀ x (s + k)
                (iterCov (I := I) g₀ s (ccUnitField (I := I) g₀ s T) k x))) :=
        mul_le_mul hpow htow hnn (Real.sqrt_nonneg _)
    _ = Real.sqrt (Λ ^ (s + 2)) *
          (1
            + Dtower (Module.finrank ℝ E) ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) s
                (fun _ => 0) 1
            + Dtower (Module.finrank ℝ E) ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) s
                (fun m => if m = 1 then
                  (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) *
                    (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) +
                      (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
                  else 0) 2) *
            ∑ k ∈ Finset.range 3,
              Real.sqrt (normSq0S (I := I) g₀ x (s + k)
                (iterCov (I := I) g₀ s (ccUnitField (I := I) g₀ s T) k x)) := by ring


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

end
