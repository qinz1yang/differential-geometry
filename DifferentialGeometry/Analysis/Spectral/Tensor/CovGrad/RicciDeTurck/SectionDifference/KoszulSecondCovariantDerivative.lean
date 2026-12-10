module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.KoszulCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.KoszulCovGradCovec
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.InverseMetric
public import DifferentialGeometry.Geometry.Connection.HomTensor.Defs
public import DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.Covariant
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ConnectionDifference.RicciPalatini
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def covGradEval (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  Tensor0SSpace.eval
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S).toSection x)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
    (Fin.cons (X x) (Fin.cons (Y x) ![Z x]))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem connectionDifference_inner_eq_half_covGradKoszul
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w =
        g₁.inner b u w - g₀.inner b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    2 * g₁.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (X x)) (Z x) =
      covGradEval (I := I) (M := M) g₀ S X Y Z x
        + covGradEval (I := I) (M := M) g₀ S Y X Z x
        - covGradEval (I := I) (M := M) g₀ S Z X Y x := by
  have hzero : ∀ (P Q R : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      metricDiffCovDeriv (I := I) g₀ g₀ (fun b => P b) (fun b => Q b) (fun b => R b) x = 0 := by
    intro P Q R
    unfold metricDiffCovDeriv
    rw [sub_self]
  have hXYZ : covGradEval (I := I) (M := M) g₀ S X Y Z x =
      metricDiffCovDeriv (I := I) g₁ g₀ (fun b => X b) (fun b => Y b) (fun b => Z b) x := by
    rw [covGradEval, ConnectionDifference.covGrad_unitModel_eval_eq_metricDifferenceCovariantDerivative_sub
      (I := I) (M := M) g₀ g₁ g₀ S hbil X Y Z x, hzero X Y Z, sub_zero]
  have hYXZ : covGradEval (I := I) (M := M) g₀ S Y X Z x =
      metricDiffCovDeriv (I := I) g₁ g₀ (fun b => Y b) (fun b => X b) (fun b => Z b) x := by
    rw [covGradEval, ConnectionDifference.covGrad_unitModel_eval_eq_metricDifferenceCovariantDerivative_sub
      (I := I) (M := M) g₀ g₁ g₀ S hbil Y X Z x, hzero Y X Z, sub_zero]
  have hZXY : covGradEval (I := I) (M := M) g₀ S Z X Y x =
      metricDiffCovDeriv (I := I) g₁ g₀ (fun b => Z b) (fun b => X b) (fun b => Y b) x := by
    rw [covGradEval, ConnectionDifference.covGrad_unitModel_eval_eq_metricDifferenceCovariantDerivative_sub
      (I := I) (M := M) g₀ g₁ g₀ S hbil Z X Y x, hzero Z X Y, sub_zero]
  rw [hXYZ, hYXZ, hZXY]
  exact connectionDifference_koszul_metricDiff (I := I) g₁ g₀
    X.mdifferentiableAt Y.mdifferentiableAt Z.mdifferentiableAt

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem koszulCovGradCovec_dual_apply_covGrad
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w =
        g₁.inner b u w - g₀.inner b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x) (Z x) =
      (1 / 2 : ℝ) *
        (covGradEval (I := I) (M := M) g₀ S X Y Z x
          + covGradEval (I := I) (M := M) g₀ S Y X Z x
          - covGradEval (I := I) (M := M) g₀ S Z X Y x) := by
  rw [koszulCovGradCovec_dual_apply (I := I) (M := M) g₀ g₁ X Y x (Z x)]
  have h := connectionDifference_inner_eq_half_covGradKoszul (I := I) (M := M) g₀ g₁ S hbil X Y Z x
  linarith [h]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem cotangentCov_leviCivita_diff
    (g₀ g₁ : SmoothRiemannianMetric I M)
    {θ : Π b : M, TangentSpace I b →L[ℝ] ℝ} {x : M}
    (hθ : MDiffAtCotangent (I := I) θ x)
    (v w : TangentSpace I x) :
    ((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun θ x v) w -
        ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun θ x v) w =
      -θ x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w v) := by
  have _ : T2Space M := inferInstance
  exact cotangentCov_leviCivita_connectionDifference (I := I) (M := M) g₀ g₁ hθ v w

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem cotangentToCLM_koszulCovGradCovec
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b) =
      g₁.inner b (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)) := by
  rw [koszulCovGradCovec]
  apply ContinuousLinearMap.ext
  intro w
  exact DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_dualToCotangent (I := I)
    ((g₁.inner b (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b))).toLinearMap) ▸
      (rfl : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
        ((g₁.inner b (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b))).toLinearMap)) w =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b) w)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem koszulCovGradCovecCLM_mdiffAtCotangent
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    MDiffAtCotangent (I := I)
      (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x := by
  have hflat : (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) =
      metricFlat (I := I) g₁
        (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)) := by
    funext b
    rw [cotangentToCLM_koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b]
    rfl
  rw [hflat]
  have hconn_sm := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I) g₁ g₀ Y.contMDiff Z.contMDiff
  have hconn_at := (hconn_sm x).mdifferentiableAt (by simp)
  exact metricFlat_mdiff (I := I) g₁ hconn_at

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem covDerivConnectionDifference_principal_align
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (w : TangentSpace I x) :
    ((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
        (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)) w =
      ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
          (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)) w
        - DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w (X x)) := by
  have hθ := koszulCovGradCovecCLM_mdiffAtCotangent (I := I) (M := M) g₀ g₁ Z Y x
  have hbridge := cotangentCov_leviCivita_diff (I := I) (M := M) g₀ g₁ hθ (X x) w
  linarith [hbridge]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem covDerivConnectionDifference_eq_invGramSharp_graded
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x =
      inverseMetricSharpFib (I := I) g₁ x
          (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
            ((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
              (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
                (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)))
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            (inverseMetricSharpFib (I := I) g₁ x
              (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)) (X x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x)
            ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x))
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x) := by
  classical
  set K : Π b : M, Tensor0SSpace 1 I b :=
    fun b => koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b with hKdef
  have hWeq : (fun b : M => inverseMetricSharpFib (I := I) g₁ b (K b)) =
      (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)) := by
    funext b
    exact (connectionDifference_eq_operatorFieldApplication_invGram_covGrad (I := I) (M := M) g₀ g₁ Z Y b).symm
  set W : Π b : M, TangentSpace I b :=
    fun b => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b) with hWdef
  have hW_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b (W b)) x :=
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I) g₁ g₀ Y.contMDiff Z.contMDiff x).mdifferentiableAt
      (by simp)
  have hWsharp_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (inverseMetricSharpFib (I := I) g₁ b (K b))) x := by
    have hfun : (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
          (inverseMetricSharpFib (I := I) g₁ b (K b))) =
        (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b (W b)) := by
      funext b; rw [congrFun hWeq b]
    rw [hfun]; exact hW_at
  have hswap : (leviCivitaConnection (I := I) g₀).toFun (fun b => W b) x (X x) =
      (leviCivitaConnection (I := I) g₁).toFun (fun b => W b) x (X x) -
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (W x) (X x) := by
    have h := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) g₁ g₀ (σ := fun b => W b) (x := x) hW_at (X x)
    rw [h]; abel
  have hpar := inverseMetricSharpField_covGrad_eq_zero (I := I) g₁ K hWsharp_at (X x)
  have hW1 : (leviCivitaConnection (I := I) g₁).toFun (fun b => W b) x (X x) =
      inverseMetricSharpFib (I := I) g₁ x
        (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
          ((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
            (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (K b)) x (X x))) := by
    rw [show (fun b => W b) =
        (fun b : M => inverseMetricSharpFib (I := I) g₁ b (K b)) from hWeq.symm]
    exact hpar
  have hWx : W x = inverseMetricSharpFib (I := I) g₁ x (K x) := by
    have := congrFun hWeq x
    rw [hWdef]; exact this.symm
  have hexpand : covDerivConnectionDifference (I := I) g₀ g₁
        (fun b => X b) (fun b => Z b) (fun b => Y b) x =
      (leviCivitaConnection (I := I) g₀).toFun (fun b => W b) x (X x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x)
            ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x))
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x) := rfl
  rw [hexpand, hswap, hW1, hWx]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem covDerivConnectionDifference_diff_eq_graded
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x
        - covDerivConnectionDifference (I := I) g₀ g₁' (fun b => X b) (fun b => Z b) (fun b => Y b) x =
      (inverseMetricSharpFib (I := I) g₁ x
            (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
              ((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)))
          - inverseMetricSharpFib (I := I) g₁ x
              (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
                ((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                  (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x (X x))))
        + (inverseMetricSharpFib (I := I) g₁ x
              (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
                ((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                  (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x (X x)))
            - inverseMetricSharpFib (I := I) g₁' x
                (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
                  ((cotangentCov (leviCivitaConnection (I := I) g₁')).toFun
                    (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
                      (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x (X x))))
        - (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
              (inverseMetricSharpFib (I := I) g₁ x
                (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)) (X x)
            - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁' g₀ x
                (inverseMetricSharpFib (I := I) g₁' x
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y x)) (X x))
        - (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x)
              ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x))
            - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁' g₀ x (Y x)
                ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x)))
        - (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
              ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x)
            - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁' g₀ x
                ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x)) := by
  rw [covDerivConnectionDifference_eq_invGramSharp_graded (I := I) (M := M) g₀ g₁ X Y Z x,
      covDerivConnectionDifference_eq_invGramSharp_graded (I := I) (M := M) g₀ g₁' X Y Z x]
  abel

def koszulDoubleTraceSlotPerm : Equiv.Perm (Fin 4) :=
  Equiv.Perm.decomposeFin.symm (0, finRotate 3)

abbrev koszulSlotPerm := koszulDoubleTraceSlotPerm

private theorem koszulSlotPerm_apply :
    koszulDoubleTraceSlotPerm 0 = 0 ∧ koszulDoubleTraceSlotPerm 1 = 2 ∧ koszulDoubleTraceSlotPerm 2
      = 3 ∧ koszulDoubleTraceSlotPerm 3 = 1 := by
  unfold koszulDoubleTraceSlotPerm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

noncomputable def ricciPrincipalCoefficientDoubleTraceModel
    (L : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E →L[ℝ] E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E :=
  (1 / 2 : ℝ) •
    ((modelDoubleTrace (E := E) 2 L).comp
          ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
            koszulDoubleTraceSlotPerm).toContinuousLinearEquiv.toContinuousLinearMap)
      + (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
            (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((modelDoubleTrace (E := E) 2 L).comp
            ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
              koszulDoubleTraceSlotPerm).toContinuousLinearEquiv.toContinuousLinearMap))
      - modelDoubleTrace (E := E) 2 L)

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciPrincipalCoefficientDoubleTraceModel_apply
    (L : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E →L[ℝ] E)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E) (m : Fin 2 → E) :
    ricciPrincipalCoefficientDoubleTraceModel (E := E) L D m =
      (1 / 2 : ℝ) *
        ∑ k : Fin (Module.finrank ℝ E),
          (D (Fin.cons (L (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))
              ![m 0, m 1, (Module.finBasis ℝ E) k])
            + D (Fin.cons (L (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                ![m 1, m 0, (Module.finBasis ℝ E) k])
            - D (Fin.cons (L (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                (Fin.cons ((Module.finBasis ℝ E) k) m))) := by
  classical
  obtain ⟨hp0, hp1, hp2, hp3⟩ := koszulSlotPerm_apply
  have hcongr_eq : ∀ (D' : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E),
      (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
          koszulDoubleTraceSlotPerm).toContinuousLinearEquiv.toContinuousLinearMap D' =
        ContinuousMultilinearMap.domDomCongr koszulDoubleTraceSlotPerm D' := by
    intro D'
    rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rfl
  have hswap_eq : ∀ (T : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E),
      (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
          (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv.toContinuousLinearMap T =
        ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1) T := by
    intro T
    rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rfl
  have hT03 : ∀ (mm : Fin 2 → E),
      modelDoubleTrace (E := E) 2 L
          (ContinuousMultilinearMap.domDomCongr koszulDoubleTraceSlotPerm D) mm =
        ∑ k : Fin (Module.finrank ℝ E),
          D (Fin.cons (L (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
              ![mm 0, mm 1, (Module.finBasis ℝ E) k]) := by
    intro mm
    rw [DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply (E := E) 2 L _ mm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    congr 1
    funext j
    have hperm : koszulDoubleTraceSlotPerm j = ![(0 : Fin 4), 2, 3, 1] j := by
      fin_cases j
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
    rw [hperm]
    fin_cases j <;> rfl
  rw [ricciPrincipalCoefficientDoubleTraceModel]
  rw [smul_apply, smul_apply, smul_eq_mul]
  congr 1
  rw [sub_apply, sub_apply, add_apply, add_apply]
  rw [DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply (E := E) 2 L D m]
  simp only [ContinuousLinearMap.comp_apply, hcongr_eq, hT03, hswap_eq,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htuple : (![m (Equiv.swap (0 : Fin 2) 1 0), m (Equiv.swap (0 : Fin 2) 1 1),
        (Module.finBasis ℝ E) k] : Fin 3 → E) = ![m 1, m 0, (Module.finBasis ℝ E) k] := by
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [htuple]

noncomputable def ricciDeTurckPrincipalCoefficientAtPoint (g₁ : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) 2 x).symm.toContinuousLinearMap.comp
    ((ricciPrincipalCoefficientDoubleTraceModel (E := E) (cometricLmodel (I := I) g₁ x)).comp
      (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) 4 x).toContinuousLinearMap)

abbrev ricciDeTurckPrincipalCoefficientFiber (g₁ : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  ricciDeTurckPrincipalCoefficientAtPoint g₁ x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem ricciDeTurckPrincipalCoefficientFiber_toModel (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (ricciDeTurckPrincipalCoefficientAtPoint (I := I) g₁ x D) =
      ricciPrincipalCoefficientDoubleTraceModel (E := E) (cometricLmodel (I := I) g₁ x)
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ricciDeTurckPrincipalCoefficientFiber_contMDiff (g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I z) x
        (ricciDeTurckPrincipalCoefficientAtPoint (I := I) g₁ x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
      (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (φ := fun x => ricciDeTurckPrincipalCoefficientAtPoint (I := I) g₁ x)
  intro Y
  let κ : Equiv.Perm (Fin 4) := koszulDoubleTraceSlotPerm
  have hreindex : ∀ {d : ℕ} (ρ : Equiv.Perm (Fin d))
      (Z : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x)
      (_hZ : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x (Z x))),
      ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
            (ContinuousMultilinearMap.domDomCongr ρ
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Z x))))) := by
    intro d ρ Z hZ
    refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x => (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
          (ContinuousMultilinearMap.domDomCongr ρ
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Z x))) :
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x))).mpr ?_
    have hZcoord := (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x => Z x)).mp hZ
    intro τ x₀
    refine (hZcoord (τ ∘ ρ) x₀).congr_of_eventuallyEq ?_
    filter_upwards [Filter.univ_mem] with x _
    rw [continuousMultilinearMap_basis_repr, continuousMultilinearMap_basis_repr]
    change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
        (ContinuousMultilinearMap.domDomCongr ρ
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Z x))))
      (fun j => (Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x)
        ((Module.finBasis ℝ E) (τ j))) = _
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_ofModel,
      ContinuousMultilinearMap.domDomCongr_apply]
    rfl
  have hYκ := hreindex κ (fun x => Y x) Y.contMDiff
  have hT03field := ContMDiff.clm_bundle_apply (b := id)
    (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_contMDiff (I := I) g₁ 2) hYκ
  have hCDTfield := ContMDiff.clm_bundle_apply (b := id)
    (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_contMDiff (I := I) g₁ 2) Y.contMDiff
  have hswapfield := hreindex (Equiv.swap (0 : Fin 2) 1)
    (fun x => (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        cometricDoubleTraceFib (I := I) g₁ 2 x)
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr κ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y x)))))
    hT03field
  have hcomb := ((hT03field.add_section hswapfield).sub_section hCDTfield).const_smul_section
    (a := (1 / 2 : ℝ))
  refine hcomb.congr (fun x => ?_)
  have hfib : ricciDeTurckPrincipalCoefficientAtPoint (I := I) g₁ x (Y x) =
      (1 / 2 : ℝ) •
        ((((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
                cometricDoubleTraceFib (I := I) g₁ 2 x)
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
                (ContinuousMultilinearMap.domDomCongr κ
                  (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y x)))))
            + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
                (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
                  (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                    ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ]
                          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
                        cometricDoubleTraceFib (I := I) g₁ 2 x)
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
                        (ContinuousMultilinearMap.domDomCongr κ
                          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y x))))))))
          - (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
              cometricDoubleTraceFib (I := I) g₁ 2 x) (Y x)) := by
    apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
    beta_reduce
    rw [ricciDeTurckPrincipalCoefficientFiber_toModel]
    simp only [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_smul, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add, DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel, ricciPrincipalCoefficientDoubleTraceModel,
      smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x t) hfib.symm

noncomputable def ricciDeTurckPrincipalCoefficient (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 4 2 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x from ricciDeTurckPrincipalCoefficientAtPoint (I := I)
          g₁ x)
      contMDiff_toFun := ricciDeTurckPrincipalCoefficientFiber_contMDiff (I := I) g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] theorem ricciDeTurckPrincipalCoefficient_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x from ricciDeTurckPrincipalCoefficientAtPoint (I := I) g₁
        x) := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ricciDeTurckPrincipalCoefficient_operatorFieldApplication_eq_combinedTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 4)
    (x : M) (v : Fin 2 → E) :
    UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁) W) x v =
      (1 / 2 : ℝ) *
        ∑ k : Fin (Module.finrank ℝ E),
          (UnitModel.unitModel (I := I) (M := M) g₀ 4 W x
              (Fin.cons (cometricLmodel (I := I) g₁ x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                ![v 0, v 1, (Module.finBasis ℝ E) k])
            + UnitModel.unitModel (I := I) (M := M) g₀ 4 W x
                (Fin.cons (cometricLmodel (I := I) g₁ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  ![v 1, v 0, (Module.finBasis ℝ E) k])
            - UnitModel.unitModel (I := I) (M := M) g₀ 4 W x
                (Fin.cons (cometricLmodel (I := I) g₁ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  (Fin.cons ((Module.finBasis ℝ E) k) v))) := by
  rw [UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  rw [show ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁).toSection x).comp
        (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
          W.toSection x)) (UnitModel.unitTensor (I := I) (M := M) x) =
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁).toSection x)
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
          W.toSection x) (UnitModel.unitTensor (I := I) (M := M) x)) from rfl]
  rw [ricciDeTurckPrincipalCoefficient_toSection, ricciDeTurckPrincipalCoefficientFiber_toModel,
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciPrincipalCoefficientDoubleTraceModel_apply (E := E) (cometricLmodel (I := I) g₁ x)]
  rfl

noncomputable def cometricDoubleTraceCoefficient (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 4 2 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x from cometricDoubleTraceFib (I := I) g₁ 2 x)
      contMDiff_toFun := DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_contMDiff (I := I) g₁ 2 }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] theorem cometricDoubleTraceCoefficient_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x from cometricDoubleTraceFib (I := I) g₁ 2 x) := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem cometricDoubleTraceCoefficient_operatorFieldApplication_eq_roughLaplacian
    (g₀ g₁ : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 4)
    (x : M) (v : Fin 2 → E) :
    UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁) W) x v =
      ∑ k : Fin (Module.finrank ℝ E),
        UnitModel.unitModel (I := I) (M := M) g₀ 4 W x
          (Fin.cons (cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
  rw [UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  rw [show ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁).toSection x).comp
        (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
          W.toSection x)) (UnitModel.unitTensor (I := I) (M := M) x) =
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁).toSection x)
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
          W.toSection x) (UnitModel.unitTensor (I := I) (M := M) x)) from rfl]
  rw [cometricDoubleTraceCoefficient_toSection, DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel,
    DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply (E := E) 2 (cometricLmodel (I := I) g₁ x)]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem covDerivConnectionDifference_tracedPrincipal_eq_operatorFieldApply
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (v : Fin 2 → E) :
    UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S)) x v =
      (1 / 2 : ℝ) *
        ∑ k : Fin (Module.finrank ℝ E),
          (UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x
              (Fin.cons (cometricLmodel (I := I) g₁ x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                ![v 0, v 1, (Module.finBasis ℝ E) k])
            + UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x
                (Fin.cons (cometricLmodel (I := I) g₁ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  ![v 1, v 0, (Module.finBasis ℝ E) k])
            - UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x
                (Fin.cons (cometricLmodel (I := I) g₁ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  (Fin.cons ((Module.finBasis ℝ E) k) v))) :=
  ricciDeTurckPrincipalCoefficient_operatorFieldApplication_eq_combinedTrace (I := I) (M := M) g₀ g₁
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x v

private def trilinearSectionEvalFn (V : Π b : M, Tensor0SSpace 3 I b)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : M → ℝ :=
  fun b => Tensor0SSpace.eval (V b) (Fin.cons (A b) (Fin.cons (B b) ![C b]))

omit [CompactSpace M] [I.Boundaryless] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma curriedSectionEval_eq_consEval
    (s : ℕ) (W : Π b : M, Tensor0SSpace (s + 1) I b)
    (x : M) (v : TangentSpace I x) (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval (Tensor0SBridge.curriedSection I M W x v) m =
      Tensor0SSpace.eval (W x) (Fin.cons v m) := by
  rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := s) (T := W)]
  exact Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
    (T := W x) (v0 := v) (vs := m)

omit [CompactSpace M] [I.Boundaryless] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma trilinearScalarFn_eq_evalFn
    (V : Π b : M, Tensor0SSpace 3 I b)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Tensor0SBridge.scalarFn I M
      (fun b : M => Tensor0SBridge.curriedSection I M
        (fun y : M => Tensor0SBridge.curriedSection I M
          (fun z : M => Tensor0SBridge.curriedSection I M V z (A z)) y (B y)) b (C b)) =
      trilinearSectionEvalFn (I := I) (M := M) V A B C := by
  funext b
  rw [scalarFn_eq_eval_elim0 (I := I) (M := M),
      curriedSectionEval_eq_consEval, curriedSectionEval_eq_consEval,
      curriedSectionEval_eq_consEval, trilinearSectionEvalFn]
  apply congrArg
  funext k
  fin_cases k <;> rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private theorem tensor0SCovariantDerivative03_consEval_leibnizDefect
    (g₀ : SmoothRiemannianMetric I M) (V : Π b : M, Tensor0SSpace 3 I b) {x : M}
    (hV : TensorSectionMDiffAt (I := I) 3 V x)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    Tensor0SSpace.eval
        ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)).toFun V x v)
        (Fin.cons (A x) (Fin.cons (B x) ![C x])) =
      NormedSpace.fromTangentSpace (trilinearSectionEvalFn (I := I) (M := M) V A B C x)
        (mfderiv I 𝓘(ℝ) (trilinearSectionEvalFn (I := I) (M := M) V A B C) x v)
        - Tensor0SSpace.eval (V x)
            (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => A b) x v) (Fin.cons (B x) ![C x]))
        - Tensor0SSpace.eval (V x)
            (Fin.cons (A x) (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => B b) x v) ![C x]))
        - Tensor0SSpace.eval (V x)
            (Fin.cons (A x) (Fin.cons (B x)
              ![(leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v])) := by
  classical
  set W₂ : Π b : M, Tensor0SSpace 2 I b :=
    fun b => Tensor0SBridge.curriedSection I M V b (A b) with hW₂
  have hW₂_mdiff : TensorSectionMDiffAt (I := I) 2 W₂ x :=
    tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 2 V hV A
  set W₁ : Π b : M, Tensor0SSpace 1 I b :=
    fun b => Tensor0SBridge.curriedSection I M W₂ b (B b) with hW₁
  have hW₁_mdiff : TensorSectionMDiffAt (I := I) 1 W₁ x :=
    tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 1 W₂ hW₂_mdiff B
  have hpeel1 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 2 V hV A v (Fin.cons (B x) ![C x])
  have hpeel2 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 1 W₂ hW₂_mdiff B v ![C x]
  have hpeel3 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 0 W₁ hW₁_mdiff C v (fun i => Fin.elim0 i)
  have hbase : Tensor0SSpace.eval
      ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g₀)).toFun
        (fun b : M => Tensor0SBridge.curriedSection I M W₁ b (C b)) x v)
      (fun i => Fin.elim0 i) =
      NormedSpace.fromTangentSpace (trilinearSectionEvalFn (I := I) (M := M) V A B C x)
        (mfderiv I 𝓘(ℝ) (trilinearSectionEvalFn (I := I) (M := M) V A B C) x v) := by
    rw [tensor0SCovariantDerivative_zero_eval_apply (I := I) (M := M) g₀
      (fun b : M => Tensor0SBridge.curriedSection I M W₁ b (C b)) x v]
    have hscalar : Tensor0SBridge.scalarFn I M
        (fun b : M => Tensor0SBridge.curriedSection I M W₁ b (C b)) =
        trilinearSectionEvalFn (I := I) (M := M) V A B C := by
      exact trilinearScalarFn_eq_evalFn (I := I) (M := M) V A B C
    rw [hscalar]
    rfl
  have hcorrC : Tensor0SSpace.eval (W₁ x)
        (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v) (fun i => Fin.elim0 i)) =
      Tensor0SSpace.eval (V x)
        (Fin.cons (A x) (Fin.cons (B x) ![(leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v])) := by
    rw [hW₁, curriedSectionEval_eq_consEval, hW₂, curriedSectionEval_eq_consEval]
    apply congrArg
    funext k
    fin_cases k <;> rfl
  have hcorrB : Tensor0SSpace.eval (W₂ x)
        (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => B b) x v)
          (Fin.cons (C x) (fun i => Fin.elim0 i))) =
      Tensor0SSpace.eval (V x)
        (Fin.cons (A x) (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => B b) x v) ![C x])) := by
    rw [hW₂, curriedSectionEval_eq_consEval]
    apply congrArg
    funext k
    fin_cases k <;> rfl
  rw [hpeel1]
  rw [show (fun y : M => Tensor0SBridge.curriedSection I M V y (A y)) = W₂ from rfl]
  rw [hpeel2]
  rw [show (fun y : M => Tensor0SBridge.curriedSection I M W₂ y (B y)) = W₁ from rfl]
  rw [show (![C x] : Fin 1 → TangentSpace I x) = Fin.cons (C x) (fun i => Fin.elim0 i) from by
    funext k; refine Fin.cases rfl (fun j => j.elim0) k]
  rw [hpeel3, hbase, hcorrC, hcorrB]
  have hfin1 : ∀ (u : TangentSpace I x), (![u] : Fin 1 → TangentSpace I x) =
      Fin.cons u (fun i => Fin.elim0 i) := by
    intro u; funext k; refine Fin.cases rfl (fun j => j.elim0) k
  rw [hfin1 ((leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v),
      hfin1 (C x)]
  ring

private def covGradUnitEvalSection (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) :
    Π b : M, Tensor0SSpace 3 I b :=
  unitEvalSection (I := I) (M := M) g₀ 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma covGradEval_eq_triEvalFn (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (fun b : M => covGradEval (I := I) (M := M) g₀ S A B C b) =
      trilinearSectionEvalFn (I := I) (M := M) (covGradUnitEvalSection (I := I) (M := M) g₀ S) A B C
        := rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma covGrad2UnitV_mdiff (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) :
    TensorSectionMDiffAt (I := I) 3 (covGradUnitEvalSection (I := I) (M := M) g₀ S) x := by
  have h := contMDiff_unitEvalSection (M := M) g₀ 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S)
  exact (h x).mdifferentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma covGrad2UnitV_nabla3_eq_iteratedCovGrad
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (v : TangentSpace I x) (m : Fin 3 → TangentSpace I x) :
    Tensor0SSpace.eval
        ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)).toFun
          (covGradUnitEvalSection (I := I) (M := M) g₀ S) x v) m =
      Tensor0SSpace.eval
        (unitEvalSection (I := I) (M := M) g₀ 4
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x) (Fin.cons v m) := by
  classical
  have hiter : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S =
      CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) := by
    rw [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_zero]
  rw [hiter, unitEvalSection_apply,
    covGrad_apply_unit_eval (I := I) (M := M) g₀ 3
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x (Fin.cons v m)]
  have hvt : Matrix.vecTail (Fin.cons v m) = m := by
    funext k; simp only [Matrix.vecTail, Function.comp]; rw [Fin.cons_succ]
  have h0 : (Fin.cons v m : Fin 4 → TangentSpace I x) 0 = v := rfl
  rw [h0, hvt, CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) g₀ 0 3
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v),
    ContinuousLinearEquiv.symm_apply_apply,
    covDeriv_unit_eval_eq (I := I) (M := M) g₀ 3
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S).toSection x v]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma covGradEval_directionalDeriv
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ) (fun b : M => covGradEval (I := I) (M := M) g₀ S A B C b) x v =
      Tensor0SSpace.eval
          (unitEvalSection (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x)
          (Fin.cons v (Fin.cons (A x) (Fin.cons (B x) ![C x])))
        + Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
            ![(leviCivitaConnection (I := I) g₀).toFun (fun b => A b) x v, B x, C x]
        + Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
            ![A x, (leviCivitaConnection (I := I) g₀).toFun (fun b => B b) x v, C x]
        + Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
            ![A x, B x, (leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v] := by
  classical
  have hpeel := tensor0SCovariantDerivative03_consEval_leibnizDefect (I := I) (M := M) g₀
    (covGradUnitEvalSection (I := I) (M := M) g₀ S) (covGrad2UnitV_mdiff (I := I) (M := M) g₀ S x) A
      B C v
  have hprin := covGrad2UnitV_nabla3_eq_iteratedCovGrad (I := I) (M := M) g₀ S x v
    (Fin.cons (A x) (Fin.cons (B x) ![C x]))
  rw [covGradEval_eq_triEvalFn (I := I) (M := M) g₀ S A B C]
  change (mfderiv I 𝓘(ℝ) (trilinearSectionEvalFn (I := I) (M := M)
      (covGradUnitEvalSection (I := I) (M := M) g₀ S) A B C) x v : ℝ) = _
  rw [show mfderiv I 𝓘(ℝ) (trilinearSectionEvalFn (I := I) (M := M)
        (covGradUnitEvalSection (I := I) (M := M) g₀ S) A B C) x v =
      Tensor0SSpace.eval
        ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)).toFun
          (covGradUnitEvalSection (I := I) (M := M) g₀ S) x v)
        (Fin.cons (A x) (Fin.cons (B x) ![C x]))
        + Tensor0SSpace.eval (covGradUnitEvalSection (I := I) (M := M) g₀ S x)
            (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => A b) x v) (Fin.cons (B x) ![C x]))
        + Tensor0SSpace.eval (covGradUnitEvalSection (I := I) (M := M) g₀ S x)
            (Fin.cons (A x) (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => B b) x v) ![C x]))
        + Tensor0SSpace.eval (covGradUnitEvalSection (I := I) (M := M) g₀ S x)
            (Fin.cons (A x) (Fin.cons (B x) ![(leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v]))
      from by rw [hpeel]; ring_nf; rfl]
  rw [hprin]
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma covGradEval_mdifferentiableAt
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun b : M => covGradEval (I := I) (M := M) g₀ S A B C b) x := by
  classical
  have h3 := covGrad2UnitV_mdiff (I := I) (M := M) g₀ S x
  have h2 := tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 2 (covGradUnitEvalSection (I := I) (M := M) g₀ S)
    h3 A
  have h1 := tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 1
    (fun y : M => Tensor0SBridge.curriedSection I M (covGradUnitEvalSection (I := I) (M := M) g₀ S) y
      (A y))
    h2 B
  have h0 := tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 0
    (fun y : M => Tensor0SBridge.curriedSection I M
      (fun z : M => Tensor0SBridge.curriedSection I M (covGradUnitEvalSection (I := I) (M := M) g₀ S)
        z (A z))
      y (B y)) h1 C
  have hscalar := (DifferentialGeometry.Geometry.Connection.Realization.mdifferentiableAt_scalarFn_iff_section (I := I) (M := M)
    (fun y : M => Tensor0SBridge.curriedSection I M
      (fun z : M => Tensor0SBridge.curriedSection I M
        (fun w : M => Tensor0SBridge.curriedSection I M
          (covGradUnitEvalSection (I := I) (M := M) g₀ S) w (A w)) z (B z)) y (C y)) (x := x)).mpr
            h0
  have hfun : Tensor0SBridge.scalarFn I M
      (fun y : M => Tensor0SBridge.curriedSection I M
        (fun z : M => Tensor0SBridge.curriedSection I M
          (fun w : M => Tensor0SBridge.curriedSection I M
            (covGradUnitEvalSection (I := I) (M := M) g₀ S) w (A w)) z (B z)) y (C y)) =
      (fun b : M => covGradEval (I := I) (M := M) g₀ S A B C b) := by
    exact (trilinearScalarFn_eq_evalFn (I := I) (M := M)
      (covGradUnitEvalSection (I := I) (M := M) g₀ S) A B C).trans
      (covGradEval_eq_triEvalFn (I := I) (M := M) g₀ S A B C).symm
  rw [hfun] at hscalar
  exact hscalar

private lemma koszulSecondCovGrad_algebra
    (p q r a b c d e f g h i : ℝ) :
    (1 / 2 : ℝ) * ((p + a + b + c) + (q + d + e + f) - (r + g + h + i))
        - (1 / 2 : ℝ) * (c + f - g) =
      (1 / 2 : ℝ) * (p + q - r) + (1 / 2 : ℝ) * (a + b + d + e - h - i) := by
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem koszulCovGradCovec_covDeriv_eq_secondCovGrad
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w = g₁.inner b u w - g₀.inner b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (ζ : TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
          ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
            (fun b => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
              (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x))) ζ =
      (1 / 2 : ℝ) *
          (Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x)
              ![X x, Z x, Y x, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x)
                ![X x, Y x, Z x, ζ]
            - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x)
                ![X x, ζ, Z x, Y x])
        + (1 / 2 : ℝ) *
          (Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x), Y x, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
                ![Z x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x), ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
                ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x), Z x, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
                ![Y x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x), ζ]
            - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
                ![ζ, (leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x), Y x]
            - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
                ![ζ, Z x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)]) := by
  classical
  let θ : Π b : M, TangentSpace I b →L[ℝ] ℝ := fun b =>
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)
  let T₃ : Tensor0SSpace 3 I x :=
    unitEvalSection (I := I) (M := M) g₀ 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
  let T₄ : Tensor0SSpace 4 I x :=
    unitEvalSection (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x
  let DX := fun A : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ =>
    (leviCivitaConnection (I := I) g₀).toFun (fun b => A b) x (X x)
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent_apply, ContinuousLinearMap.coe_coe]
  have hθ := koszulCovGradCovecCLM_mdiffAtCotangent (I := I) (M := M) g₀ g₁ Z Y x
  let ζf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x ζ, smoothExtensionTangent_contMDiff (I := I) x ζ⟩
  have hζfx : ζf x = ζ := smoothExtensionTangent_eq (I := I) x ζ
  have hcov : ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun θ x (X x)) ζ =
      cotangentScalar ((leviCivitaConnection (I := I) g₀).toFun) θ x (fun b => X b)
        (fun b => ζf b) := by
    rw [cotangentCov_toFun, cotangentCovFun_apply, ← hζfx]
    exact cotangentCovAt_apply_of_diff (leviCivitaConnection (I := I) g₀) hθ
      X.mdifferentiableAt ζf.mdifferentiableAt
  have hpairfun : (fun b : M => θ b (ζf b)) =
      (fun b : M => (1 / 2 : ℝ) *
        (covGradEval (I := I) (M := M) g₀ S Z Y ζf b
          + covGradEval (I := I) (M := M) g₀ S Y Z ζf b
          - covGradEval (I := I) (M := M) g₀ S ζf Z Y b)) := by
    funext b
    exact koszulCovGradCovec_dual_apply_covGrad (I := I) (M := M) g₀ g₁ S hbil Z Y ζf b
  have hext : mvfderiv (I := I) (fun b : M => θ b (ζf b)) x (X x) =
      (1 / 2 : ℝ) *
        (NormedSpace.fromTangentSpace (covGradEval (I := I) (M := M) g₀ S Z Y ζf x)
            (mfderiv I 𝓘(ℝ) (fun b : M => covGradEval (I := I) (M := M) g₀ S Z Y ζf b)
              x (X x))
          + NormedSpace.fromTangentSpace (covGradEval (I := I) (M := M) g₀ S Y Z ζf x)
            (mfderiv I 𝓘(ℝ) (fun b : M => covGradEval (I := I) (M := M) g₀ S Y Z ζf b)
              x (X x))
          - NormedSpace.fromTangentSpace (covGradEval (I := I) (M := M) g₀ S ζf Z Y x)
            (mfderiv I 𝓘(ℝ) (fun b : M => covGradEval (I := I) (M := M) g₀ S ζf Z Y b)
              x (X x))) := by
    have hf := covGradEval_mdifferentiableAt (I := I) (M := M) g₀ S Z Y ζf x
    have hg := covGradEval_mdifferentiableAt (I := I) (M := M) g₀ S Y Z ζf x
    have hh := covGradEval_mdifferentiableAt (I := I) (M := M) g₀ S ζf Z Y x
    have hmf := (((hf.hasMFDerivAt.add hg.hasMFDerivAt).sub hh.hasMFDerivAt).const_smul
      (1 / 2 : ℝ))
    have heq : (fun b : M => θ b (ζf b)) =ᶠ[nhds x]
        ((1 / 2 : ℝ) • (fun b : M =>
          covGradEval (I := I) (M := M) g₀ S Z Y ζf b
            + covGradEval (I := I) (M := M) g₀ S Y Z ζf b
            - covGradEval (I := I) (M := M) g₀ S ζf Z Y b)) := by
      apply Filter.Eventually.of_forall
      intro b
      rw [Pi.smul_apply, smul_eq_mul]
      exact congrFun hpairfun b
    have hmfθ := hmf.congr_of_eventuallyEq heq
    change mfderiv I 𝓘(ℝ, ℝ) (fun b : M => θ b (ζf b)) x (X x) = _
    rw [hmfθ.mfderiv]
    rfl
  have hθext : θ x (DX ζf) = (1 / 2 : ℝ) *
      (Tensor0SSpace.eval T₃ ![Z x, Y x, DX ζf]
        + Tensor0SSpace.eval T₃ ![Y x, Z x, DX ζf]
        - Tensor0SSpace.eval T₃ ![DX ζf, Z x, Y x]) := by
    let wf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (DX ζf),
        smoothExtensionTangent_contMDiff (I := I) x (DX ζf)⟩
    have hwfx : wf x = DX ζf := smoothExtensionTangent_eq (I := I) x (DX ζf)
    have h := koszulCovGradCovec_dual_apply_covGrad (I := I) (M := M) g₀ g₁ S hbil Z Y wf x
    have hθeq : θ x (DX ζf) =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x) (wf x) := by
      rw [hwfx]; rfl
    rw [hθeq, h]
    have hcg : ∀ (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
        covGradEval (I := I) (M := M) g₀ S A B C x =
          Tensor0SSpace.eval T₃ ![A x, B x, C x] := by
      intro A B C
      dsimp only [T₃]
      rw [covGradEval, unitEvalSection_apply]
      congr 1
    rw [hcg Z Y wf, hcg Y Z wf, hcg wf Z Y, hwfx]
  rw [hcov, cotangentScalar_def, hext, hθext,
      covGradEval_directionalDeriv (I := I) (M := M) g₀ S Z Y ζf x (X x),
      covGradEval_directionalDeriv (I := I) (M := M) g₀ S Y Z ζf x (X x),
      covGradEval_directionalDeriv (I := I) (M := M) g₀ S ζf Z Y x (X x), hζfx]
  exact koszulSecondCovGrad_algebra _ _ _ _ _ _ _ _ _ _ _ _




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference

end
