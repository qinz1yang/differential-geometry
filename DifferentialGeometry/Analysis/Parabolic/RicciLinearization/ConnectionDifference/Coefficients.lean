module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.CoefficientFields
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.LichnerowiczVelocity
public import DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.Identities
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.GramDifference
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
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
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.LocalRing.Basic
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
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

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel_empty_eq_iso {y : M} (T : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y)
    (m : Fin 0 → E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T m = DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M y T := by
  have h0 : DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M y T =
      (continuousMultilinearCurryFin0 ℝ E ℝ)
        ((DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) 0 y) T) := rfl
  rw [h0, continuousMultilinearCurryFin0_apply]
  exact congrArg _ (funext fun i => i.elim0)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
lemma deriv0_eq_extDeriv (g : SmoothRiemannianMetric I M)
    (sc : Π y : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y) (x : M) (v : TangentSpace I x) :
    DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g) sc x v) =
      mvfderiv (I := I) (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M sc) x v := by
  rw [TensorNabla.Tensor0S.tensor0SCovariantDerivative_apply_zero]
  exact (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).apply_symm_apply _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma curried2_toModel_eval
    (W : Π y : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I y)
    (Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
        (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun w : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W w (Yf w)) z (Zf z)) y =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W y) ![Yf y, Zf y] := by
  rw [show DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
      (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
        (fun w : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W w (Yf w)) z (Zf z)) y =
      DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M y
        (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun w : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W w (Yf w)) y (Zf y)) from rfl]
  rw [← toModel_empty_eq_iso (I := I) (M := M) _ (fun i : Fin 0 => i.elim0)]
  rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W y (Yf y)) (v0 := Zf y)
      (vs := (fun i : Fin 0 => i.elim0))]
  rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
    (T := W y) (v0 := Yf y)
    (vs := Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) y (Zf y))
      (fun i : Fin 0 => i.elim0))]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma curried3_toModel_eval
    (W : Π y : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y)
    (Bf Cf Df : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
        (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun w : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W u (Bf u)) w (Cf w)) z (Df z)) y =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W y) ![Bf y, Cf y, Df y] := by
  rw [show DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
      (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
        (fun w : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W u (Bf u)) w (Cf w)) z (Df z)) y =
      DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M y
        (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun w : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W u (Bf u)) w (Cf w)) y (Df y)) from rfl]
  rw [← toModel_empty_eq_iso (I := I) (M := M) _ (fun i : Fin 0 => i.elim0)]
  rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
        (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W u (Bf u)) y (Cf y)) (v0 := Df y)
      (vs := (fun i : Fin 0 => i.elim0))]
  rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
    (T := DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W y (Bf y)) (v0 := Cf y)
    (vs := Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) y (Df y))
      (fun i : Fin 0 => i.elim0))]
  rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
    (T := W y) (v0 := Bf y)]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
lemma tensor0SCovariantDerivative_two_toModel (g : SmoothRiemannianMetric I M)
    (W : Π y : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I y) {x : M}
    (hW : TensorSectionMDiffAt (I := I) 2 W x)
    (Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g) W x v)
        ![Yf x, Zf x] =
      mvfderiv (I := I) (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
          (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W z (Yf z)) y (Zf y))) x v
        - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
            ![(leviCivitaConnection (I := I) g).toFun (fun y => Yf y) x v, Zf x]
        - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
            ![Yf x, (leviCivitaConnection (I := I) g).toFun (fun y => Zf y) x v] := by
  classical
  have hpeel1 := tensor0SCovariantDerivative_succ_consEval_peel (I := I) (M := M) g 1 W hW
    Yf v ![Zf x]
  have hWY : TensorSectionMDiffAt (I := I) 1
      (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W y (Yf y)) x :=
    tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 1 W hW Yf
  have hpeel2 := tensor0SCovariantDerivative_succ_consEval_peel (I := I) (M := M) g 0
    (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W y (Yf y)) hWY
    Zf v (fun i : Fin 0 => i.elim0)
  have hcons1 : (Fin.cons (Yf x : E) ![(Zf x : E)] : Fin 2 → E) =
      ![(Yf x : E), (Zf x : E)] := by
    funext i; fin_cases i <;> rfl
  have hcons2 : (Fin.cons
      (((leviCivitaConnection (I := I) g).toFun (fun y => Yf y) x v : TangentSpace I x) : E)
      ![(Zf x : E)] : Fin 2 → E) =
      ![(((leviCivitaConnection (I := I) g).toFun (fun y => Yf y) x v : TangentSpace I x) : E),
        (Zf x : E)] := by
    funext i; fin_cases i <;> rfl
  simp only [tangentSpaceModelContinuousLinearEquiv_apply] at hpeel1
  with_unfolding_all
    rw [hcons1, hcons2] at hpeel1
  have hcons3 : (Fin.cons (Zf x : E) (fun i : Fin 0 => i.elim0) : Fin 1 → E) =
      ![(Zf x : E)] := by
    funext i
    fin_cases i
    rfl
  simp only [tangentSpaceModelContinuousLinearEquiv_apply] at hpeel2
  rw [hcons3] at hpeel2
  have hcorr2 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W x (Yf x))
      (Fin.cons ((leviCivitaConnection (I := I) g).toFun (fun y => Zf y) x v) (fun i : Fin 0 => i.elim0)) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
        ![Yf x, (leviCivitaConnection (I := I) g).toFun (fun y => Zf y) x v] := by
    rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply]
    let z := (((leviCivitaConnection (I := I) g).toFun (fun y => Zf y) x v :
      TangentSpace I x) : E)
    have h := DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := W x) (v0 := Yf x) (vs := Fin.cons z (fun i : Fin 0 => i.elim0))
    simp only [tangentSpaceModelContinuousLinearEquiv_apply] at h
    have htuple : (Fin.cons (Yf x : E) (Fin.cons z (fun i : Fin 0 => i.elim0)) :
        Fin 2 → E) = ![(Yf x : E), z] := by
      funext i
      fin_cases i <;> rfl
    rw [htuple] at h
    exact h
  have hd0 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g)
        (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W z (Yf z)) y (Zf y)) x v)
      (fun i : Fin 0 => i.elim0) =
      mvfderiv (I := I) (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
        (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W z (Yf z)) y (Zf y))) x v := by
    rw [toModel_empty_eq_iso (I := I) (M := M)]
    exact deriv0_eq_extDeriv (I := I) (M := M) g _ x v
  refine hpeel1.trans ?_
  have hs := congrArg (fun z : ℝ => z - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
    ![(leviCivitaConnection (I := I) g).toFun (fun y => Yf y) x v, Zf x]) hpeel2
  have hdegree : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (0 + 1) (leviCivitaConnection (I := I) g)
        (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W y (Yf y)) x v) ![Zf x] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)
          (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W y (Yf y)) x v) ![Zf x] := by
    rfl
  have hs' := (congrArg (fun z : ℝ => z - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
    ![(leviCivitaConnection (I := I) g).toFun (fun y => Yf y) x v, Zf x]) hdegree.symm).trans hs
  rw [hcorr2, hd0] at hs'
  let A : ℝ := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
    (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)
      (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W y (Yf y)) x v) ![Zf x]
  let B : ℝ := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
    ![(leviCivitaConnection (I := I) g).toFun (fun y => Yf y) x v, Zf x]
  let C : ℝ := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
    ![Yf x, (leviCivitaConnection (I := I) g).toFun (fun y => Zf y) x v]
  let D : ℝ := mvfderiv (I := I) (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
    (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
      (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W z (Yf z)) y (Zf y))) x v
  change A - B = D - B - C
  have hsNamed : A - B = (D - C) - B := by
    dsimp only [A, B, C, D]
    exact hs'
  linarith

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] in
lemma tensor0SCovariantDerivative_three_toModel (g : SmoothRiemannianMetric I M)
    (W : Π y : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y) {x : M}
    (hW : TensorSectionMDiffAt (I := I) 3 W x)
    (Bf Cf Df : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g) W x v)
        ![Bf x, Cf x, Df x] =
      mvfderiv (I := I) (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
          (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W u (Bf u)) z (Cf z)) y (Df y))) x v
        - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
            ![(leviCivitaConnection (I := I) g).toFun (fun y => Bf y) x v, Cf x, Df x]
        - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
            ![Bf x, (leviCivitaConnection (I := I) g).toFun (fun y => Cf y) x v, Df x]
        - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
            ![Bf x, Cf x, (leviCivitaConnection (I := I) g).toFun (fun y => Df y) x v] := by
  classical
  have hpeel1 := tensor0SCovariantDerivative_succ_consEval_peel (I := I) (M := M) g 2 W hW
    Bf v ![Cf x, Df x]
  have hWB : TensorSectionMDiffAt (I := I) 2
      (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W y (Bf y)) x :=
    tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 2 W hW Bf
  have hcons1 : (Fin.cons (Bf x : E) ![(Cf x : E), (Df x : E)] : Fin 3 → E) =
      ![(Bf x : E), (Cf x : E), (Df x : E)] := by
    funext i; fin_cases i <;> rfl
  have hcons2 : (Fin.cons
      (((leviCivitaConnection (I := I) g).toFun (fun y => Bf y) x v : TangentSpace I x) : E)
      ![(Cf x : E), (Df x : E)] : Fin 3 → E) =
      ![(((leviCivitaConnection (I := I) g).toFun (fun y => Bf y) x v : TangentSpace I x) : E),
        (Cf x : E), (Df x : E)] := by
    funext i; fin_cases i <;> rfl
  simp only [tangentSpaceModelContinuousLinearEquiv_apply] at hpeel1
  with_unfolding_all
    rw [hcons1, hcons2] at hpeel1
  have hpeelrest := tensor0SCovariantDerivative_two_toModel (I := I) (M := M) g
    (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W y (Bf y)) hWB Cf Df v
  have hcorrC : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W x (Bf x))
      ![(leviCivitaConnection (I := I) g).toFun (fun y => Cf y) x v, Df x] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
        ![Bf x, (leviCivitaConnection (I := I) g).toFun (fun y => Cf y) x v, Df x] := by
    rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply]
    let c := (((leviCivitaConnection (I := I) g).toFun (fun y => Cf y) x v :
      TangentSpace I x) : E)
    have h := DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := W x) (v0 := Bf x) (vs := ![c, (Df x : E)])
    simp only [tangentSpaceModelContinuousLinearEquiv_apply] at h
    have htuple : (Fin.cons (Bf x : E) ![c, (Df x : E)] : Fin 3 → E) =
        ![(Bf x : E), c, (Df x : E)] := by
      funext i
      fin_cases i <;> rfl
    rw [htuple] at h
    exact h
  have hcorrD : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W x (Bf x))
      ![Cf x, (leviCivitaConnection (I := I) g).toFun (fun y => Df y) x v] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
        ![Bf x, Cf x, (leviCivitaConnection (I := I) g).toFun (fun y => Df y) x v] := by
    rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply]
    let d := (((leviCivitaConnection (I := I) g).toFun (fun y => Df y) x v :
      TangentSpace I x) : E)
    have h := DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := W x) (v0 := Bf x) (vs := ![(Cf x : E), d])
    simp only [tangentSpaceModelContinuousLinearEquiv_apply] at h
    have htuple : (Fin.cons (Bf x : E) ![(Cf x : E), d] : Fin 3 → E) =
        ![(Bf x : E), (Cf x : E), d] := by
      funext i
      fin_cases i <;> rfl
    rw [htuple] at h
    exact h
  refine hpeel1.trans ?_
  rw [hpeelrest, hcorrC, hcorrD]
  with_unfolding_all
    abel

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] in
lemma bridge02_eval (gA gB : SmoothRiemannianMetric I M)
    (W : Π y : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I y) {x : M}
    (hW : TensorSectionMDiffAt (I := I) 2 W x)
    (v p q : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) gA) W x v)
        ![p, q] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) gB) W x v)
          ![p, q]
        - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
            ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x p v, q]
        - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
            ![p, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x q v] := by
  classical
  obtain ⟨Yf, hYx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x p
  obtain ⟨Zf, hZx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x q
  have hA := tensor0SCovariantDerivative_two_toModel (I := I) (M := M) gA W hW Yf Zf v
  have hB := tensor0SCovariantDerivative_two_toModel (I := I) (M := M) gB W hW Yf Zf v
  have hcdY := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) gA gB (σ := fun y => Yf y)
    Yf.mdifferentiableAt v
  have hcdZ := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) gA gB (σ := fun y => Zf y)
    Zf.mdifferentiableAt v
  have hsplitY : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
      ![(leviCivitaConnection (I := I) gA).toFun (fun y => Yf y) x v, Zf x] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
        ![(leviCivitaConnection (I := I) gB).toFun (fun y => Yf y) x v, Zf x]
      + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
        ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Yf x) v, Zf x] := by
    with_unfolding_all
      change (W x) ![(leviCivitaConnection (I := I) gA).toFun (fun y => Yf y) x v, Zf x] =
        (W x) ![(leviCivitaConnection (I := I) gB).toFun (fun y => Yf y) x v, Zf x] +
          (W x) ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Yf x) v, Zf x]
    have hAB : (leviCivitaConnection (I := I) gA).toFun (fun y => Yf y) x v =
        (leviCivitaConnection (I := I) gB).toFun (fun y => Yf y) x v
          + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Yf x) v := by
      rw [hcdY]; abel
    rw [hAB]
    have hupd : ∀ z : TangentSpace I x,
        (![z, Zf x] : Fin 2 → TangentSpace I x) = Function.update ![0, Zf x] 0 z := by
      intro z
      funext i
      fin_cases i <;> simp [Function.update]
    with_unfolding_all
      rw [hupd, hupd ((leviCivitaConnection (I := I) gB).toFun (fun y => Yf y) x v),
        hupd (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Yf x) v)]
    exact ContinuousMultilinearMap.map_update_add _ _ 0 _ _
  have hsplitZ : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
      ![Yf x, (leviCivitaConnection (I := I) gA).toFun (fun y => Zf y) x v] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
        ![Yf x, (leviCivitaConnection (I := I) gB).toFun (fun y => Zf y) x v]
      + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (W x)
        ![Yf x, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Zf x) v] := by
    with_unfolding_all
      change (W x) ![Yf x, (leviCivitaConnection (I := I) gA).toFun (fun y => Zf y) x v] =
        (W x) ![Yf x, (leviCivitaConnection (I := I) gB).toFun (fun y => Zf y) x v] +
          (W x) ![Yf x, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Zf x) v]
    have hAB : (leviCivitaConnection (I := I) gA).toFun (fun y => Zf y) x v =
        (leviCivitaConnection (I := I) gB).toFun (fun y => Zf y) x v
          + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Zf x) v := by
      rw [hcdZ]; abel
    rw [hAB]
    have hupd : ∀ z : TangentSpace I x,
        (![Yf x, z] : Fin 2 → TangentSpace I x) = Function.update ![Yf x, 0] 1 z := by
      intro z
      funext i
      fin_cases i <;> simp [Function.update]
    with_unfolding_all
      rw [hupd, hupd ((leviCivitaConnection (I := I) gB).toFun (fun y => Zf y) x v),
        hupd (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Zf x) v)]
    exact ContinuousMultilinearMap.map_update_add _ _ 1 _ _
  rw [← hYx, ← hZx]
  rw [hA, hB, hsplitY, hsplitZ]
  ring

section NormedCovectorExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
lemma exists_covector_section_eq (x : M) (β : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x) :
    ∃ om : Cₛ^(⊤ : ℕ∞)⟮I; DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E,
        (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z)⟯, om x = β := by
  let : TopologicalSpace (TotalSpace (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
      (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I y)) :=
    DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology 1
  let : FiberBundle (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
      (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I y) := DifferentialGeometry.Geometry.TensorField.tensor0SBundleFiber 1
  let : VectorBundle ℝ (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
      (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I y) := DifferentialGeometry.Geometry.TensorField.tensor0SBundle_vector 1
  let : ContMDiffVectorBundle ((⊤ : ℕ∞) : WithTop ℕ∞) (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
      (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I y) I :=
    DifferentialGeometry.Geometry.TensorField.tensor0SBundle_smooth _ 1
  exact ContMDiffSection.exists_eq_at x β

end NormedCovectorExtension

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma covDerivConnectionDifference_expand (g₁ g₀ : SmoothRiemannianMetric I M)
    (Xf Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (leviCivitaConnection (I := I) g₀).toFun
        (fun y : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y (Yf y) (Zf y)) x (Xf x) =
      covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Yf x)
            ((leviCivitaConnection (I := I) g₀).toFun (fun y => Zf y) x (Xf x))
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((leviCivitaConnection (I := I) g₀).toFun (fun y => Yf y) x (Xf x)) (Zf x) := by
  have hexpand : covDerivConnectionDifference (I := I) g₀ g₁
      (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x =
      (leviCivitaConnection (I := I) g₀).toFun
          (fun y : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y (Yf y) (Zf y)) x (Xf x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Yf x)
            ((leviCivitaConnection (I := I) g₀).toFun (fun y => Zf y) x (Xf x))
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((leviCivitaConnection (I := I) g₀).toFun (fun y => Yf y) x (Xf x)) (Zf x) := rfl
  rw [hexpand]
  abel

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma covDerivConnectionDifference_symm_second_third (g₁ g₀ : SmoothRiemannianMetric I M)
    (Xf Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x =
      covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Yf y) (fun y => Zf y) x := by
  have h1 : covDerivConnectionDifference (I := I) g₀ g₁
      (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x =
      (leviCivitaConnection (I := I) g₀).toFun
          (fun y : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y (Yf y) (Zf y)) x (Xf x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Yf x)
            ((leviCivitaConnection (I := I) g₀).toFun (fun y => Zf y) x (Xf x))
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((leviCivitaConnection (I := I) g₀).toFun (fun y => Yf y) x (Xf x)) (Zf x) := rfl
  have h2 : covDerivConnectionDifference (I := I) g₀ g₁
      (fun y => Xf y) (fun y => Yf y) (fun y => Zf y) x =
      (leviCivitaConnection (I := I) g₀).toFun
          (fun y : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y (Zf y) (Yf y)) x (Xf x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Zf x)
            ((leviCivitaConnection (I := I) g₀).toFun (fun y => Yf y) x (Xf x))
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((leviCivitaConnection (I := I) g₀).toFun (fun y => Zf y) x (Xf x)) (Yf x) := rfl
  rw [h1, h2]
  have hsec : (fun y : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y (Zf y) (Yf y)) =
      (fun y : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y (Yf y) (Zf y)) := by
    funext y
    exact DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) g₁ g₀ y (Zf y) (Yf y)
  rw [hsec]
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) g₁ g₀ x (Zf x)
    ((leviCivitaConnection (I := I) g₀).toFun (fun y => Yf y) x (Xf x))]
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) g₁ g₀ x
    ((leviCivitaConnection (I := I) g₀).toFun (fun y => Zf y) x (Xf x)) (Yf x)]
  abel

def connectionDifferenceVecField (g₁ g₀ : SmoothRiemannianMetric I M)
    (Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun y : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y (Yf y) (Zf y),
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I) g₁ g₀ Yf.contMDiff Zf.contMDiff⟩

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma connectionDifferenceVecField_apply (g₁ g₀ : SmoothRiemannianMetric I M)
    (Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    connectionDifferenceVecField (I := I) (M := M) g₁ g₀ Yf Zf y =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y (Yf y) (Zf y) := rfl

section NormedContractionCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] in
lemma modelTensorWithCovectorFirst_zero_unit
    (α : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E) :
    DifferentialGeometry.Geometry.TensorField.Algebra.modelTensorWithCovectorFirst (𝕜 := ℝ) (E := E) 0 α
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) = α := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [DifferentialGeometry.Geometry.TensorField.Algebra.modelTensorWithCovectorFirst]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [Bundle.continuousMultilinearMap.modelProduct_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, mul_one]
  exact congrArg α (funext fun j => rfl)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma connContrCLM_toModel_apply (m k : ℕ) (x : M)
    (B : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (k + 1) I x)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1) I x) (u : Fin (m + 1 + k) → E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (connContrCLM (I := I) m k x B D) u =
      ∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
            (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.castAdd (k + 1)) *
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis i)))
            (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.natAdd (m + 1)) := by
  classical
  have h0 : connContrCLM (I := I) m k x B D =
      contractUnitCLM (I := I) (m + 1 + k) x
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (m + 1 + k + 1) I x from
          (tensorProdWithCLM (I := I) (m + 1) (k + 1) x D).comp
            (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ]
                DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I x from B)) := rfl
  rw [h0]
  set Ψ : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (m + 1 + k + 1) I x :=
    (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (m + 1 + k + 1) I x from
      (tensorProdWithCLM (I := I) (m + 1) (k + 1) x D).comp
        (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I x from B)) with hΨ
  have hA : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (contractUnitCLM (I := I) (m + 1 + k) x Ψ) =
      (DifferentialGeometry.Geometry.TensorField.Algebra.modelContractTrace (𝕜 := ℝ) (E := E) 0 (m + 1 + k)
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel Ψ))
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) := rfl
  have hTB : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel Ψ
        (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis i)) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (m + 1) (k + 1)
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D)
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis i))) := by
    intro i
    set β := DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis i) with hβ
    rw [show β = DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β) from
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel (I := I) (x := x) β).symm]
    rw [← toModel_tensorRS_apply (I := I) 1 (m + 1 + k + 1) x Ψ
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β)]
    rw [← toModel_tensorRS_apply (I := I) 1 (k + 1) x B
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β)]
    rw [show (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1 + k + 1) I x from Ψ)
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β) =
        (tensorProdWithCLM (I := I) (m + 1) (k + 1) x D)
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I x from B)
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β)) from rfl]
    rw [tensorProdWithCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]
  rw [hA, DifferentialGeometry.Geometry.TensorField.Algebra.model_contract_trace_apply, sum_apply,
    sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [DifferentialGeometry.Geometry.TensorField.Algebra.model_contract_covariant_bilinear_apply,
    DifferentialGeometry.Geometry.TensorField.Algebra.model_contract_contravariant_first_bilinear_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    modelTensorWithCovectorFirst_zero_unit, hTB i]
  exact Bundle.continuousMultilinearMap.modelProduct_apply (m + 1) (k + 1)
    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D)
    (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
      (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis i)))
    (Fin.cons ((Module.finBasis ℝ E) i) u)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma sum_cons_coeff_collapse {n : ℕ} {x : M}
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (n + 1) I x)
    (w : Fin n → E) (c : Fin (Module.finrank ℝ E) → ℝ) :
    (∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D (Fin.cons ((Module.finBasis ℝ E) i) w) * c i) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        (Fin.cons (∑ i : Fin (Module.finrank ℝ E), c i • (Module.finBasis ℝ E) i) w) := by
  classical
  have hupd : ∀ z : E, (Fin.cons z w : Fin (n + 1) → E) =
      Function.update (Fin.cons (0 : E) w) 0 z := by
    intro z
    rw [Fin.update_cons_zero]
  rw [hupd (∑ i : Fin (Module.finrank ℝ E), c i • (Module.finBasis ℝ E) i)]
  rw [show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
      (Function.update (Fin.cons (0 : E) w) 0
        (∑ i : Fin (Module.finrank ℝ E), c i • (Module.finBasis ℝ E) i)) =
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D).toMultilinearMap
        (Function.update (Fin.cons (0 : E) w) 0
          (∑ i : Fin (Module.finrank ℝ E), c i • (Module.finBasis ℝ E) i)) from rfl]
  rw [MultilinearMap.map_update_sum]
  refine (Finset.sum_congr rfl (fun i _ => ?_)).symm
  rw [MultilinearMap.map_update_smul]
  rw [show (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D).toMultilinearMap
      (Function.update (Fin.cons (0 : E) w) 0 ((Module.finBasis ℝ E) i)) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        (Function.update (Fin.cons (0 : E) w) 0 ((Module.finBasis ℝ E) i)) from rfl]
  rw [← hupd ((Module.finBasis ℝ E) i)]
  rw [smul_eq_mul, mul_comm, RingHom.id_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma sum_cons_cDual_collapse {n : ℕ} {x : M}
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (n + 1) I x) (w : Fin n → E) (V : E) :
    (∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D (Fin.cons ((Module.finBasis ℝ E) i) w) *
          ((Module.finBasis ℝ E).cDualBasis i) V) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D (Fin.cons V w) := by
  classical
  have hV : (∑ i : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).cDualBasis i) V • (Module.finBasis ℝ E) i) = V := by
    have hci : ∀ i : Fin (Module.finrank ℝ E),
        ((Module.finBasis ℝ E).cDualBasis i) V = (Module.finBasis ℝ E).repr V i := by
      intro i
      rw [cDualBasis_eq_coord (E := E)]
      rfl
    rw [show (∑ i : Fin (Module.finrank ℝ E),
        ((Module.finBasis ℝ E).cDualBasis i) V • (Module.finBasis ℝ E) i) =
        ∑ i : Fin (Module.finrank ℝ E),
          ((Module.finBasis ℝ E).repr V i) • (Module.finBasis ℝ E) i from
      Finset.sum_congr rfl (fun i _ => by rw [hci i])]
    exact (Module.finBasis ℝ E).sum_repr V
  rw [sum_cons_coeff_collapse (I := I) (M := M) D w
    (fun i => ((Module.finBasis ℝ E).cDualBasis i) V), hV]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connectionDifference_model_coeff (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) (w : Fin 2 → E) :
    (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I x from
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
        (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis i))) w =
      ((Module.finBasis ℝ E).cDualBasis i)
        ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ((w 0 : E)) ((w 1 : E)) : TangentSpace I x) :
          E) := by
  classical
  set β := DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
    ((Module.finBasis ℝ E).cDualBasis i) with hβdef
  have h1 : DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I x from
        (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) β =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β)) := by
    rw [toModel_tensorRS_apply (I := I) 1 2 x _
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]
  rw [h1]
  rw [show (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β) =
      ConnectionDifference.connectionDifferencePairing (I := I) g₁ g₀ x
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β) from rfl]
  rw [toModel_apply_tangent (I := I) (M := M) x _ (fun j => ((w j : E) : TangentSpace I x))]
  rw [show (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ from
      ConnectionDifference.connectionDifferencePairing (I := I) g₁ g₀ x
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β))
      (fun j => ((w j : E) : TangentSpace I x)) =
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β)
        (fun _ : Fin 1 => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((w 0 : E)) ((w 1 : E))) from rfl]
  rw [show (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β)
      (fun _ : Fin 1 => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ((w 0 : E)) ((w 1 : E))) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β)
        (fun _ : Fin 1 => ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((w 0 : E)) ((w 1 : E)) : TangentSpace I x) : E)) from rfl]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]
  let z : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 1))
  let zE : E := tangentSpaceModelContinuousLinearEquiv (I := I) x z
  change (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis i))
      (fun _ : Fin 1 => zE) = ((Module.finBasis ℝ E).cDualBasis i) zE
  rw [DifferentialGeometry.Geometry.TensorField.Algebra.model_covectorOfCLM_apply]

end NormedContractionCoordinates

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] in
private lemma consCast21 (z : E) (u : Fin 4 → E) :
    (Fin.cons z u ∘ Fin.castAdd 2 : Fin 3 → E) = ![z, u 0, u 1] := by
  funext j
  fin_cases j <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] in
private lemma consNat21 (z : E) (u : Fin 4 → E) :
    (Fin.cons z u ∘ Fin.natAdd 3 : Fin 2 → E) = ![u 2, u 3] := by
  funext j
  fin_cases j <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] in
private lemma consCast11 (z : E) (u : Fin 3 → E) :
    (Fin.cons z u ∘ Fin.castAdd 2 : Fin 2 → E) = ![z, u 0] := by
  funext j
  fin_cases j <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] in
private lemma consNat11 (z : E) (u : Fin 3 → E) :
    (Fin.cons z u ∘ Fin.natAdd 2 : Fin 2 → E) = ![u 1, u 2] := by
  funext j
  fin_cases j <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] in
private lemma consCast12 (z : E) (u : Fin 4 → E) :
    (Fin.cons z u ∘ Fin.castAdd 3 : Fin 2 → E) = ![z, u 0] := by
  funext j
  fin_cases j <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] in
private lemma consNat12 (z : E) (u : Fin 4 → E) :
    (Fin.cons z u ∘ Fin.natAdd 2 : Fin 3 → E) = ![u 1, u 2, u 3] := by
  funext j
  fin_cases j <;> rfl

section NormedConnContr21

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connectionContraction_two_one_insert (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x) (u : Fin 4 → E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (connContrCLM (I := I) 2 1 x
          ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) D) u =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ((u 2 : E)) ((u 3 : E)) :
            TangentSpace I x) : E), u 0, u 1] := by
  classical
  rw [connContrCLM_toModel_apply (I := I) (M := M) 2 1 x _ D u]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.castAdd 2) *
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
            (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I x from
              (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i)))
          (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.natAdd 3) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons ((Module.finBasis ℝ E) i) ![u 0, u 1]) *
        ((Module.finBasis ℝ E).cDualBasis i)
          ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ((u 2 : E)) ((u 3 : E)) :
            TangentSpace I x) : E) := by
    intro i
    rw [consCast21, consNat21, connectionDifference_model_coeff (I := I) (M := M) g₁ g₀ x i (![u 2, u 3])]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [sum_cons_cDual_collapse (I := I) (M := M) D ![u 0, u 1]
    ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ((u 2 : E)) ((u 3 : E)) : TangentSpace I x) : E)]
  rfl

end NormedConnContr21

section NormedConnContr11And12

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connectionContraction_one_one_insert (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x) (u : Fin 3 → E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (connContrCLM (I := I) 1 1 x
          ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) D) u =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ((u 1 : E)) ((u 2 : E)) :
            TangentSpace I x) : E), u 0] := by
  classical
  rw [connContrCLM_toModel_apply (I := I) (M := M) 1 1 x _ D u]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.castAdd 2) *
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
            (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I x from
              (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i)))
          (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.natAdd 2) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons ((Module.finBasis ℝ E) i) ![u 0]) *
        ((Module.finBasis ℝ E).cDualBasis i)
          ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ((u 1 : E)) ((u 2 : E)) :
            TangentSpace I x) : E) := by
    intro i
    rw [consCast11, consNat11, connectionDifference_model_coeff (I := I) (M := M) g₁ g₀ x i (![u 1, u 2])]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [sum_cons_cDual_collapse (I := I) (M := M) D ![u 0]
    ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ((u 1 : E)) ((u 2 : E)) : TangentSpace I x) : E)]
  rfl

def tensorRSContractFirstSlot (x : M) (B : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x)
    (q : Fin 3 → E) : E :=
  ∑ i : Fin (Module.finrank ℝ E),
    ((DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
        (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis i))) q) • (Module.finBasis ℝ E) i

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma connectionContraction_one_two_insert (x : M) (B : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x) (u : Fin 4 → E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (connContrCLM (I := I) 1 2 x B D) u =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![tensorRSContractFirstSlot (I := I) (M := M) x B ![u 1, u 2, u 3], u 0] := by
  classical
  rw [connContrCLM_toModel_apply (I := I) (M := M) 1 2 x B D u]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.castAdd 3) *
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i)))
          (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.natAdd 2) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons ((Module.finBasis ℝ E) i) ![u 0]) *
        ((DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i))) ![u 1, u 2, u 3]) := by
    intro i
    rw [consCast12, consNat12]
    rw [show (![((Module.finBasis ℝ E) i : E), u 0] : Fin 2 → E) =
        Fin.cons ((Module.finBasis ℝ E) i) ![u 0] from
      funext fun j => by fin_cases j <;> rfl]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [sum_cons_coeff_collapse (I := I) (M := M) D ![u 0]
    (fun i => (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
      (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis i))) ![u 1, u 2, u 3])]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [I.Boundaryless] in
lemma tensorRSContractFirstSlot_covGrad_eq (g₁ g₀ : SmoothRiemannianMetric I M)
    (Xf Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    tensorRSContractFirstSlot (I := I) (M := M) x
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
        ![((Xf x : TangentSpace I x) : E), ((Yf x : TangentSpace I x) : E),
          ((Zf x : TangentSpace I x) : E)] =
      ((covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x :
        TangentSpace I x) : E) := by
  classical
  have hcoeff : ∀ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
          (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x from
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis i)))
        ![((Xf x : TangentSpace I x) : E), ((Yf x : TangentSpace I x) : E),
          ((Zf x : TangentSpace I x) : E)] =
      ((Module.finBasis ℝ E).cDualBasis i)
        ((covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x :
          TangentSpace I x) : E) := by
    intro i
    set β := DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis i) with hβdef
    obtain ⟨om, homx⟩ := exists_covector_section_eq (I := I) (M := M) x
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β)
    have h1 : DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) β =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x from
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
            (om x)) := by
      rw [homx]
      rw [toModel_tensorRS_apply (I := I) 1 3 x _
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]
    rw [h1]
    have h2 := ConnectionDifference.connectionDifferenceSection_covGrad_eq_covDerivConnectionDifference (I := I) (M := M) g₁ g₀ om Xf Yf Zf x
    simp only [tangentSpaceModelContinuousLinearEquiv_apply] at h2
    with_unfolding_all
      rw [show (Fin.cons (Xf x : E) (Fin.cons (Yf x : E) ![(Zf x : E)]) : Fin 3 → E) =
          ![(Xf x : E), (Yf x : E), (Zf x : E)] from by
        funext j
        fin_cases j <;> rfl] at h2
    rw [show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
          (om x))
        ![((Xf x : TangentSpace I x) : E), ((Yf x : TangentSpace I x) : E),
          ((Zf x : TangentSpace I x) : E)] =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x from
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
            (om x))
          (fun j => (![((Xf x : TangentSpace I x) : E), ((Yf x : TangentSpace I x) : E),
            ((Zf x : TangentSpace I x) : E)] j : TangentSpace I x)) from rfl]
    rw [h2, homx]
    rw [show (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β)
        (fun _ : Fin 1 => covDerivConnectionDifference (I := I) g₀ g₁
          (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x) =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x) β)
          (fun _ : Fin 1 => ((covDerivConnectionDifference (I := I) g₀ g₁
            (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x : TangentSpace I x) : E)) from rfl]
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]
    let z : TangentSpace I x := covDerivConnectionDifference (I := I) g₀ g₁
      (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x
    let zE : E := tangentSpaceModelContinuousLinearEquiv (I := I) x z
    change (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis i))
        (fun _ : Fin 1 => zE) = ((Module.finBasis ℝ E).cDualBasis i) zE
    rw [DifferentialGeometry.Geometry.TensorField.Algebra.model_covectorOfCLM_apply]
  rw [tensorRSContractFirstSlot]
  rw [Finset.sum_congr rfl (fun i _ => by rw [hcoeff i])]
  have hci : ∀ i : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).cDualBasis i)
        ((covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x :
          TangentSpace I x) : E) =
      (Module.finBasis ℝ E).repr
        ((covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x :
          TangentSpace I x) : E) i := by
    intro i
    rw [cDualBasis_eq_coord (E := E)]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => by rw [hci i])]
  exact (Module.finBasis ℝ E).sum_repr _

end NormedConnContr11And12

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_0312_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinFourCycleOneThreeTwo x D) ![a, b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![a, d, b, c] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_0213_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinFourSwapOneTwo x D) ![a, b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![a, c, b, d] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_2301_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinFourSwapBlocks x D) ![a, b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![c, d, a, b] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_1302_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinFourCycleZeroOneThreeTwo x D) ![a, b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![b, d, a, c] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_1203_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinFourCycleZeroOneTwo x D) ![a, b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![b, c, a, d] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_3201_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinFourCycleZeroThreeOneTwo x D) ![a, b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![d, c, a, b] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_3102_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinFourCycleZeroThreeTwo x D) ![a, b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![d, b, a, c] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_2103_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinFourSwapZeroTwo x D) ![a, b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![c, b, a, d] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_3012_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinFourCycleZeroThreeTwoOne x D) ![a, b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![d, a, b, c] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_2013_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinFourCycleZeroTwoOne x D) ![a, b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![c, a, b, d] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_0231_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinFourCycleOneTwoThree x D) ![a, b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![a, c, d, b] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_0321_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinFourSwapOneThree x D) ![a, b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![a, d, c, b] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm3_102_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (a b c : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinThreeSwapZeroOne x D) ![a, b, c] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![b, a, c] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm3_120_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (a b c : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinThreeCycleZeroOneTwo x D) ![a, b, c] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![b, c, a] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm2_10_toModel (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (a b : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) permutationFinTwoSwapZeroOne x D) ![a, b] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![b, a] := by
  rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connectionContraction_two_one_insert_apply (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x) (p q r s : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (connContrCLM (I := I) 2 1 x
          ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) D) ![p, q, r, s] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x r s, p, q] :=
  connectionContraction_two_one_insert (I := I) (M := M) g₁ g₀ x D ![p, q, r, s]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connectionContraction_one_one_insert_apply (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x) (p q r : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (connContrCLM (I := I) 1 1 x
          ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) D) ![p, q, r] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q r, p] :=
  connectionContraction_one_one_insert (I := I) (M := M) g₁ g₀ x D ![p, q, r]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma connectionContraction_one_two_insert_apply (x : M) (B : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x) (p q r s : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (connContrCLM (I := I) 1 2 x B D) ![p, q, r, s] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![tensorRSContractFirstSlot (I := I) (M := M) x B ![q, r, s], p] :=
  connectionContraction_one_two_insert (I := I) (M := M) x B D ![p, q, r, s]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma order1CLM_toModel_eval (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (Z : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x) (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
          ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) Z) ![a, b, c, d] =
      -(DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z
          ![a, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x b c, d]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z
            ![a, c, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x b d]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z
            ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x a b, c, d]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z
            ![b, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x a c, d]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z
            ![b, c, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x a d]) := by
  rw [linearizedRicciConnectionDifferenceOrder1CLM]
  rw [neg_apply, add_apply,
    add_apply, add_apply,
    add_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_neg, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add]
  rw [neg_apply, add_apply, add_apply, add_apply, add_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [slotPerm4_0312_toModel, slotPerm4_0213_toModel, slotPerm4_2301_toModel,
    slotPerm4_1302_toModel, slotPerm4_1203_toModel]
  rw [connectionContraction_two_one_insert_apply, connectionContraction_two_one_insert_apply, connectionContraction_two_one_insert_apply,
    connectionContraction_two_one_insert_apply, connectionContraction_two_one_insert_apply]
  rw [slotPerm3_102_toModel, slotPerm3_120_toModel, slotPerm3_102_toModel,
    slotPerm3_120_toModel]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma order0CLM_toModel_eval (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (hT : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x) (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
          ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
          hT) ![a, b, c, d] =
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel hT
          ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x a b) c, d]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel hT
            ![c, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x a b) d]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel hT
            ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x b
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x a c), d]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel hT
            ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x a c,
              DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x b d]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel hT
            ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x b c,
              DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x a d]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel hT
            ![c, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x b
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x a d)])
      - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel hT
          ![tensorRSContractFirstSlot (I := I) (M := M) x
            ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
            ![a, b, c], d]
      - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel hT
          ![c, tensorRSContractFirstSlot (I := I) (M := M) x
            ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
            (![a, b, d])] := by
  rw [linearizedRicciConnectionDifferenceOrder0CLM]
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.comp_apply]
  simp only [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add]
  simp only [sub_apply, add_apply]
  rw [slotPerm4_3201_toModel, slotPerm4_2301_toModel, slotPerm4_3102_toModel,
    slotPerm4_1302_toModel, slotPerm4_1203_toModel, slotPerm4_2103_toModel,
    slotPerm4_3012_toModel, slotPerm4_2013_toModel]
  rw [connectionContraction_two_one_insert_apply, connectionContraction_two_one_insert_apply, connectionContraction_two_one_insert_apply,
    connectionContraction_two_one_insert_apply, connectionContraction_two_one_insert_apply, connectionContraction_two_one_insert_apply]
  rw [connectionContraction_one_two_insert_apply, connectionContraction_one_two_insert_apply]
  rw [slotPerm3_102_toModel, slotPerm3_102_toModel, slotPerm3_120_toModel,
    slotPerm3_120_toModel]
  rw [connectionContraction_one_one_insert_apply, connectionContraction_one_one_insert_apply, connectionContraction_one_one_insert_apply,
    connectionContraction_one_one_insert_apply, connectionContraction_one_one_insert_apply, connectionContraction_one_one_insert_apply]
  rw [slotPerm2_10_toModel, slotPerm2_10_toModel, slotPerm2_10_toModel]
  congr 1
  exact slotPerm2_10_toModel (I := I) (M := M) x hT _ _

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
lemma covGradUnit_toModel_eval (g : SmoothRiemannianMetric I M) (n : ℕ)
    (W : SmoothCcTensor g 0 n) (y : M) (p : TangentSpace I y)
    (w : Fin n → TangentSpace I y) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (n + 1) I y from
          (CovariantGradient.covGrad (I := I) (M := M) g 0 n W).toSection y)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
        (Fin.cons p w) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M n (leviCivitaConnection (I := I) g)
          (fun z : M =>
            (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I z →L[ℝ]
                DifferentialGeometry.Geometry.TensorField.Tensor0SSpace n I z from
              W.toSection z) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) y p) w := by
  change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
      ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (n + 1) I y from
        (CovariantGradient.covGrad (I := I) (M := M) g 0 n W).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) (Fin.cons p w) =
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M n (leviCivitaConnection (I := I) g)
        (fun z : M =>
          (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I z →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace n I z from
            W.toSection z) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) y p) w
  rw [CovariantGradient.covGrad_toSection_apply_natural (I := I) (M := M) g 0 n W y
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) (Fin.cons p w)]
  congr 1
  rw [CovariantGradient.tensorCovDerivAt_def]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [show (Fin.cons p w : Fin (n + 1) → TangentSpace I y) 0 = p from rfl]
  rw [TensorNabla.TensorRS.tensorRSCovariantDerivative_apply (I := I) (M := M) 0 n
    (leviCivitaConnection (I := I) g) W.toSection (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M)) y p]
  rw [show (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g)
      (fun z : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z) y p) = 0 from
    TensorNabla.Tensor0S.tensor0SCovariantDerivative_unitZero_eq_zero (I := I) (M := M)
      (leviCivitaConnection (I := I) g) y p]
  rw [map_zero, sub_zero]

private def symmVelocityDiffSec (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2) :
    Π y : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I y :=
  fun y : M =>
    (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I y from
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')).toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma hUnitSec_tsmdiffAt (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (y : M) :
    TensorSectionMDiffAt (I := I) 2 (symmVelocityDiffSec (I := I) (M := M) g₀ T T') y :=
  unitEval_tensorSectionMDiffAt (I := I) (M := M) g₀ 2
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')) y

private def symmVelocityDiffCovGradBaseSec (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) :
    Π y : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y :=
  fun y : M =>
    (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y from
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T'))).toSection y)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma kZeroSec_tsmdiffAt (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (y : M) :
    TensorSectionMDiffAt (I := I) 3 (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') y :=
  unitEval_tensorSectionMDiffAt (I := I) (M := M) g₀ 3
    (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) y

private def symmVelocityDiffCovGradRealizedSec (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) : Π y : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y :=
  fun y : M =>
    (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y from
      (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
        (PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma kOneSec_tsmdiffAt (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (y : M) :
    TensorSectionMDiffAt (I := I) 3
      (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) y :=
  unitEval_tensorSectionMDiffAt (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
    (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
      (PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) y

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma kZeroSec_eval (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (y : M) (p q r : TangentSpace I y) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' y) ![p, q, r] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀)
          (symmVelocityDiffSec (I := I) (M := M) g₀ T T') y p) ![q, r] := by
  have h := covGradUnit_toModel_eval (I := I) (M := M) g₀ 2
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')) y p ![q, r]
  exact h

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma kOneSec_eval (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (y : M) (p q r : TangentSpace I y) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s y) ![p, q, r] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2
          (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (symmVelocityDiffSec (I := I) (M := M) g₀ T T') y p) ![q, r] := by
  have h := covGradUnit_toModel_eval (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 2
    (PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y p ![q, r]
  rw [show (fun z : M =>
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I z →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z from
        (PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection z)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) =
      symmVelocityDiffSec (I := I) (M := M) g₀ T T' from rfl] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma kSec_bridge (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (y : M) (p q r : TangentSpace I y) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s y) ![p, q, r] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' y) ![p, q, r]
        - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (symmVelocityDiffSec (I := I) (M := M) g₀ T T' y)
            ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ y q p, r]
        - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (symmVelocityDiffSec (I := I) (M := M) g₀ T T' y)
            ![q, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ y r p] := by
  rw [kOneSec_eval (I := I) (M := M) g₀ T T' hδ hδ' s y p q r,
    kZeroSec_eval (I := I) (M := M) g₀ T T' y p q r]
  exact bridge02_eval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
    (symmVelocityDiffSec (I := I) (M := M) g₀ T T')
    (hUnitSec_tsmdiffAt (I := I) (M := M) g₀ T T' y) p q r

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma velocityFibre_toModel_eval (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (x : M) (m : Fin 4 → TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (DifferentialGeometry.Geometry.Operator.secondCovGradVelocity (I := I) g₀ T T' hδ hδ' s) x m =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3
          (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) x (m 0))
            ![m 1, m 2, m 3] := by
  have hm : m = Fin.cons (m 0) ![m 1, m 2, m 3] := by
    funext j
    fin_cases j <;> rfl
  have h := covGradUnit_toModel_eval (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
    (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
      (PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x (m 0) ![m 1, m 2, m 3]
  rw [show (fun z : M =>
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I z →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z from
        (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection z)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) =
      symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s from rfl] at h
  rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (DifferentialGeometry.Geometry.Operator.secondCovGradVelocity (I := I) g₀ T T' hδ hδ' s) x m =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
          (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 3
            (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
              (PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s))).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) m from rfl]
  conv_lhs => rw [hm]
  exact h

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma w2Fibre_toModel_eval (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (x : M) (m : Fin 4 → TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x m =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)
          (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') x (m 0)) ![m 1, m 2, m 3] := by
  have hm : m = Fin.cons (m 0) ![m 1, m 2, m 3] := by
    funext j
    fin_cases j <;> rfl
  have h := covGradUnit_toModel_eval (I := I) (M := M) g₀ 3
    (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')))
    x (m 0) ![m 1, m 2, m 3]
  rw [show (fun z : M =>
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I z →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z from
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T'))).toSection z)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) =
      symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' from rfl] at h
  rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x m =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')))).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) m from rfl]
  conv_lhs => rw [hm]
  exact h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel3_add_slot0 {x : M} (T : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (p p' q r : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p + p', q, r] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p, q, r]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p', q, r] := by
  with_unfolding_all
    change T ![p + p', q, r] = T ![p, q, r] + T ![p', q, r]
  have hupd : ∀ z : TangentSpace I x,
      (![z, q, r] : Fin 3 → TangentSpace I x) = Function.update ![0, q, r] 0 z := by
    intro z
    funext j
    fin_cases j <;> simp [Function.update]
  with_unfolding_all
    rw [hupd (p + p'), hupd p, hupd p']
  exact ContinuousMultilinearMap.map_update_add _ _ 0 _ _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel3_add_slot1 {x : M} (T : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (p q q' r : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p, q + q', r] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p, q, r]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p, q', r] := by
  with_unfolding_all
    change T ![p, q + q', r] = T ![p, q, r] + T ![p, q', r]
  have hupd : ∀ z : TangentSpace I x,
      (![p, z, r] : Fin 3 → TangentSpace I x) = Function.update ![p, 0, r] 1 z := by
    intro z
    funext j
    fin_cases j <;> simp [Function.update]
  with_unfolding_all
    rw [hupd (q + q'), hupd q, hupd q']
  exact ContinuousMultilinearMap.map_update_add _ _ 1 _ _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel3_add_slot2 {x : M} (T : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (p q r r' : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p, q, r + r'] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p, q, r]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p, q, r'] := by
  with_unfolding_all
    change T ![p, q, r + r'] = T ![p, q, r] + T ![p, q, r']
  have hupd : ∀ z : TangentSpace I x,
      (![p, q, z] : Fin 3 → TangentSpace I x) = Function.update ![p, q, 0] 2 z := by
    intro z
    funext j
    fin_cases j <;> simp [Function.update]
  with_unfolding_all
    rw [hupd (r + r'), hupd r, hupd r']
  exact ContinuousMultilinearMap.map_update_add _ _ 2 _ _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel2_add_slot0 {x : M} (T : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (p p' q : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p + p', q] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p, q]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p', q] := by
  with_unfolding_all
    change T ![p + p', q] = T ![p, q] + T ![p', q]
  have hupd : ∀ z : TangentSpace I x,
      (![z, q] : Fin 2 → TangentSpace I x) = Function.update ![0, q] 0 z := by
    intro z
    funext j
    fin_cases j <;> simp [Function.update]
  with_unfolding_all
    rw [hupd (p + p'), hupd p, hupd p']
  exact ContinuousMultilinearMap.map_update_add _ _ 0 _ _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel2_add_slot1 {x : M} (T : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (p q q' : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p, q + q'] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p, q]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel T ![p, q'] := by
  with_unfolding_all
    change T ![p, q + q'] = T ![p, q] + T ![p, q']
  have hupd : ∀ z : TangentSpace I x,
      (![p, z] : Fin 2 → TangentSpace I x) = Function.update ![p, 0] 1 z := by
    intro z
    funext j
    fin_cases j <;> simp [Function.update]
  with_unfolding_all
    rw [hupd (q + q'), hupd q, hupd q']
  exact ContinuousMultilinearMap.map_update_add _ _ 1 _ _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem kOneSec_deriv_eq_covariantJet_kernel (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (x : M) (a b c d : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3
          (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) x a) ![b, c, d] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)
            (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') x a) ![b, c, d]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
              ((ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
              (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x)) ![a, b, c, d]
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
              ((ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
              ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
                (ConnectionDifference.connectionDifferenceSection (I := I)
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)).toSection x)
              (symmVelocityDiffSec (I := I) (M := M) g₀ T T' x)) ![a, b, c, d] := by
  classical
  obtain ⟨Af, hAx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x a
  obtain ⟨Bf, hBx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x b
  obtain ⟨Cf, hCx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x c
  obtain ⟨Df, hDx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x d
  rw [← hAx, ← hBx, ← hCx, ← hDx]
  have hL := tensor0SCovariantDerivative_three_toModel (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s)
    (kOneSec_tsmdiffAt (I := I) (M := M) g₀ T T' hδ hδ' s x) Bf Cf Df (Af x)
  have hR := tensor0SCovariantDerivative_three_toModel (I := I) (M := M) g₀
    (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T')
    (kZeroSec_tsmdiffAt (I := I) (M := M) g₀ T T' x) Bf Cf Df (Af x)
  have hDB : (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
      (fun y => Bf y) x (Af x) =
      (leviCivitaConnection (I := I) g₀).toFun (fun y => Bf y) x (Af x)
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
            (Bf x) (Af x) := by
    rw [DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
      (σ := fun y => Bf y) Bf.mdifferentiableAt (Af x)]
    abel
  have hDC : (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
      (fun y => Cf y) x (Af x) =
      (leviCivitaConnection (I := I) g₀).toFun (fun y => Cf y) x (Af x)
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
            (Cf x) (Af x) := by
    rw [DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
      (σ := fun y => Cf y) Cf.mdifferentiableAt (Af x)]
    abel
  have hDD : (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
      (fun y => Df y) x (Af x) =
      (leviCivitaConnection (I := I) g₀).toFun (fun y => Df y) x (Af x)
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
            (Df x) (Af x) := by
    rw [DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
      (σ := fun y => Df y) Df.mdifferentiableAt (Af x)]
    abel
  rw [hDB, hDC, hDD, toModel3_add_slot0, toModel3_add_slot1, toModel3_add_slot2] at hL
  rw [kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s x
      ((leviCivitaConnection (I := I) g₀).toFun (fun y => Bf y) x (Af x)) (Cf x) (Df x),
    kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s x
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
        (Bf x) (Af x)) (Cf x) (Df x),
    kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s x
      (Bf x) ((leviCivitaConnection (I := I) g₀).toFun (fun y => Cf y) x (Af x)) (Df x),
    kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s x
      (Bf x) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
        (Cf x) (Af x)) (Df x),
    kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s x
      (Bf x) (Cf x) ((leviCivitaConnection (I := I) g₀).toFun (fun y => Df y) x (Af x)),
    kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s x
      (Bf x) (Cf x) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x (Df x) (Af x))] at hL
  have hexpC1 := tensor0SCovariantDerivative_two_toModel (I := I) (M := M) g₀
    (symmVelocityDiffSec (I := I) (M := M) g₀ T T')
    (hUnitSec_tsmdiffAt (I := I) (M := M) g₀ T T' x)
    (connectionDifferenceVecField (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf)
    Df (Af x)
  have hexpC2 := tensor0SCovariantDerivative_two_toModel (I := I) (M := M) g₀
    (symmVelocityDiffSec (I := I) (M := M) g₀ T T')
    (hUnitSec_tsmdiffAt (I := I) (M := M) g₀ T T' x) Cf
    (connectionDifferenceVecField (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf)
    (Af x)
  rw [show (fun y : M =>
      (connectionDifferenceVecField (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) y) =
      (fun y : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ y (Cf y) (Bf y)) from rfl] at hexpC1
  rw [covDerivConnectionDifference_expand (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Af Cf Bf x] at hexpC1
  rw [show ((connectionDifferenceVecField (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) x : TangentSpace I x) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
        (Cf x) (Bf x) from rfl] at hexpC1
  rw [toModel2_add_slot0, toModel2_add_slot0] at hexpC1
  rw [← kZeroSec_eval (I := I) (M := M) g₀ T T' x (Af x)
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
      (Cf x) (Bf x)) (Df x)] at hexpC1
  rw [show (fun y : M =>
      (connectionDifferenceVecField (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y) =
      (fun y : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ y (Df y) (Bf y)) from rfl] at hexpC2
  rw [covDerivConnectionDifference_expand (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Af Df Bf x] at hexpC2
  rw [show ((connectionDifferenceVecField (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) x : TangentSpace I x) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
        (Df x) (Bf x) from rfl] at hexpC2
  rw [toModel2_add_slot1, toModel2_add_slot1] at hexpC2
  rw [← kZeroSec_eval (I := I) (M := M) g₀ T T' x (Af x) (Cf x)
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
      (Df x) (Bf x))] at hexpC2
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x (Bf x) (Af x)]
    at hL
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x (Cf x) (Af x)]
    at hL
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x (Df x) (Af x)]
    at hL
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
    x (Cf x) (Bf x)] at hL
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
    x (Cf x) (Bf x)] at hexpC1
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
    x (Df x) (Bf x)] at hL
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
    x (Df x) (Bf x)] at hexpC2
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x (Cf x)
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
      (Af x) (Bf x))] at hL
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x (Df x)
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
      (Af x) (Bf x))] at hL
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
      (Af x) (Cf x)) (Bf x)] at hL
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
      (Af x) (Df x)) (Bf x)] at hL
  rw [covDerivConnectionDifference_symm_second_third (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Af Cf Bf x] at hexpC1
  rw [covDerivConnectionDifference_symm_second_third (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Af Df Bf x] at hexpC2
  have hscal : ∀ y : M,
      DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
        (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) u (Bf u)) z
                (Cf z)) y' (Df y')) y =
      DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
        (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') u (Bf u)) z (Cf z)) y'
                (Df y')) y
        - DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
            (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
                (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z
                ((connectionDifferenceVecField (I := I) (M := M)
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) z)) y' (Df y')) y
        - DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
            (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
                (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z (Cf z)) y'
              ((connectionDifferenceVecField (I := I) (M := M)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y')) y := by
    intro y
    rw [curried3_toModel_eval (I := I) (M := M)
      (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) Bf Cf Df y]
    rw [curried3_toModel_eval (I := I) (M := M)
      (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') Bf Cf Df y]
    rw [curried2_toModel_eval (I := I) (M := M)
      (symmVelocityDiffSec (I := I) (M := M) g₀ T T')
      (connectionDifferenceVecField (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) Df y]
    rw [curried2_toModel_eval (I := I) (M := M)
      (symmVelocityDiffSec (I := I) (M := M) g₀ T T') Cf
      (connectionDifferenceVecField (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y]
    rw [show ((connectionDifferenceVecField (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) y : TangentSpace I y) =
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ y
          (Cf y) (Bf y) from rfl]
    rw [show ((connectionDifferenceVecField (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y : TangentSpace I y) =
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ y
          (Df y) (Bf y) from rfl]
    rw [kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s y (Bf y) (Cf y) (Df y)]
  have hMD0 : MDifferentiableAt I 𝓘(ℝ)
      (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
        (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') u (Bf u)) z (Cf z)) y'
                (Df y'))) x :=
    (DifferentialGeometry.Geometry.Connection.Realization.mdifferentiableAt_scalarFn_iff_section I M _).mpr
      (tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 0 _
        (tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 1 _
          (tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 2 _
            (kZeroSec_tsmdiffAt (I := I) (M := M) g₀ T T' x) Bf) Cf) Df)
  have hMDC1 : MDifferentiableAt I 𝓘(ℝ)
      (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
        (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z
            ((connectionDifferenceVecField (I := I) (M := M)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) z)) y' (Df y'))) x :=
    (DifferentialGeometry.Geometry.Connection.Realization.mdifferentiableAt_scalarFn_iff_section I M _).mpr
      (tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 0 _
        (tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 1 _
          (hUnitSec_tsmdiffAt (I := I) (M := M) g₀ T T' x)
          (connectionDifferenceVecField (I := I) (M := M)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf)) Df)
  have hMDC2 : MDifferentiableAt I 𝓘(ℝ)
      (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
        (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z (Cf z)) y'
          ((connectionDifferenceVecField (I := I) (M := M)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y'))) x :=
    (DifferentialGeometry.Geometry.Connection.Realization.mdifferentiableAt_scalarFn_iff_section I M _).mpr
      (tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 0 _
        (tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 1 _
          (hUnitSec_tsmdiffAt (I := I) (M := M) g₀ T T' x) Cf)
        (connectionDifferenceVecField (I := I) (M := M)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf))
  have hExt : mvfderiv (I := I)
      (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
        (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) u (Bf u)) z
                (Cf z)) y' (Df y'))) x
        (Af x) =
      mvfderiv (I := I)
        (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
          (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
                (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') u (Bf u)) z (Cf z)) y'
                  (Df y'))) x (Af x)
      - mvfderiv (I := I)
          (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
            (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
                (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z
                ((connectionDifferenceVecField (I := I) (M := M)
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) z)) y' (Df y'))) x (Af x)
      - mvfderiv (I := I)
          (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
            (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
                (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z (Cf z)) y'
              ((connectionDifferenceVecField (I := I) (M := M)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y'))) x (Af x) := by
    have hfx : DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
        (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
          (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) u (Bf u)) z
                (Cf z)) y' (Df y')) =
        (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
          (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
                (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') u (Bf u)) z (Cf z)) y'
                  (Df y'))
          - DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
              (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
                (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
                  (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z
                  ((connectionDifferenceVecField (I := I) (M := M)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) z)) y' (Df y')))
          - DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
              (fun y' : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
                (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
                  (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z (Cf z)) y'
                ((connectionDifferenceVecField (I := I) (M := M)
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y')) := by
      funext y
      have h := hscal y
      rw [h]
      rfl
    rw [hfx]
    rw [_root_.mvfderiv_sub (I := I) (hMD0.sub hMDC1) hMDC2,
      _root_.mvfderiv_sub (I := I) hMD0 hMDC1]
    rw [sub_apply, sub_apply]
  have hE1 := order1CLM_toModel_eval (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
    (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x) (Af x) (Bf x) (Cf x) (Df x)
  have hE0 := order0CLM_toModel_eval (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
    (symmVelocityDiffSec (I := I) (M := M) g₀ T T' x) (Af x) (Bf x) (Cf x) (Df x)
  rw [tensorRSContractFirstSlot_covGrad_eq (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Af Bf Cf x,
    tensorRSContractFirstSlot_covGrad_eq (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Af Bf Df x] at hE0
  linear_combination (norm := abel) hL - hR + hExt + hexpC1 + hexpC2 - hE1 - hE0

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma lichnerowiczFib_toModel_eq_fourTrace (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (x : M) (P : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (v : Fin 2 → E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          (CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s).toSection x) P) v =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (ricciCometricFourTraceCLM (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x P) v := by
  classical
  have hsplit : (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ]
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      (CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s).toSection x) P =
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x) P
      - (1 / 2 : ℝ) •
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          (CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x) P) := by
    rw [show (CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s) =
        Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          - (1 / 2 : ℝ) • CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) from rfl]
    have hts : ((Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        - (1 / 2 : ℝ) • CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x :
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x) =
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x
          - (1 / 2 : ℝ) • (CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x := by
      rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
        SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply]
    rw [hts]
    rfl
  rw [hsplit]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_smul]
  with_unfolding_all
    rw [sub_apply, smul_apply, smul_eq_mul]
  rw [show (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ]
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x) P =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficientAtPoint (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x P from
        rfl]
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficientFiber_toModel,
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciPrincipalCoefficientDoubleTraceModel_apply (E := E)
      (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x)]
  rw [show (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ]
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      (CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x) P =
      CovariantJetDecomposition.traceHessianFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x P from rfl]
  rw [CovariantJetDecomposition.traceHessianFib_toModel,
    DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply (E := E) 2
      (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x)]
  rw [ricciCometricFourTraceCLM]
  rw [smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_smul,
    smul_apply, smul_eq_mul]
  rw [sub_apply, sub_apply,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add]
  rw [sub_apply, sub_apply, add_apply]
  rw [DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel, DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel,
    DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel, DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel]
  rw [slotPermCLM_apply, slotPermCLM_apply, slotPermCLM_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]
  rw [DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply, DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply, DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply,
    DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply]
  have h0231 : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousMultilinearMap.domDomCongr permutationFinFourCycleOneTwoThree
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P)
        (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k) v)) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P
        (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ![v 0, v 1, (Module.finBasis ℝ E) k]) := by
    intro k
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg _ (funext fun j => by fin_cases j <;> rfl)
  have h0321 : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousMultilinearMap.domDomCongr permutationFinFourSwapOneThree
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P)
        (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k) v)) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P
        (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ![v 1, v 0, (Module.finBasis ℝ E) k]) := by
    intro k
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg _ (funext fun j => by fin_cases j <;> rfl)
  have h2301 : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousMultilinearMap.domDomCongr permutationFinFourSwapBlocks
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P)
        (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k) v)) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P
        ![v 0, v 1,
          cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k] := by
    intro k
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg _ (funext fun j => by fin_cases j <;> rfl)
  have hth : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousMultilinearMap.domDomCongr CovariantJetDecomposition.traceHessianSlotPerm
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P)
        (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k) v)) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P
        ![v 0, v 1,
          cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k] := by
    intro k
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg _ (funext fun j => by fin_cases j <;> rfl)
  rw [Finset.sum_congr rfl (fun k _ => h0231 k), Finset.sum_congr rfl (fun k _ => h0321 k),
    Finset.sum_congr rfl (fun k _ => h2301 k), Finset.sum_congr rfl (fun k _ => hth k)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem lichnerowicz_velocitySecondCovGrad_eq_covariantJet_symm
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
          (DifferentialGeometry.Geometry.Operator.secondCovGradVelocity (I := I) g₀ T T' hδ hδ' s)) x v =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
            (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x v
        + Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
              (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
                v
        + Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
              (CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
                v := by
  classical
  have hVelocity : (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
      (DifferentialGeometry.Geometry.Operator.secondCovGradVelocity (I := I) g₀ T T' hδ hδ' s).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T'))).toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)
      + linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
          ((ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
          (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x)
      + linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
          ((ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
            (ConnectionDifference.connectionDifferenceSection (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)).toSection x)
          (symmVelocityDiffSec (I := I) (M := M) g₀ T T' x) := by
    apply DifferentialGeometry.Geometry.TensorField.tensor0SSpace_ext 4 x
    intro m
    have h2 := velocityFibre_toModel_eval (I := I) (M := M) g₀ T T' hδ hδ' s x m
    have h3 := kOneSec_deriv_eq_covariantJet_kernel (I := I) (M := M) g₀ T T' hδ hδ' s x
      (m 0) (m 1) (m 2) (m 3)
    have h4 := w2Fibre_toModel_eval (I := I) (M := M) g₀ T T' x m
    have hm4 : m = ![m 0, m 1, m 2, m 3] := by
      funext j
      fin_cases j <;> rfl
    refine h2.trans (h3.trans ?_)
    rw [← h4, add_apply, add_apply]
    congr 1
    · congr 1
      change (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
          ((ConnectionDifference.connectionDifferenceSection (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
          (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x))
          ![m 0, m 1, m 2, m 3] = _
      exact congrArg _ hm4.symm
    · change (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
          ((ConnectionDifference.connectionDifferenceSection (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
            (ConnectionDifference.connectionDifferenceSection (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)).toSection x)
          (symmVelocityDiffSec (I := I) (M := M) g₀ T T' x))
          ![m 0, m 1, m 2, m 3] = _
      exact congrArg _ hm4.symm
  rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
        (DifferentialGeometry.Geometry.Operator.secondCovGradVelocity (I := I) g₀ T T' hδ hδ' s)) x v =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          (CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s).toSection x)
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
            (DifferentialGeometry.Geometry.Operator.secondCovGradVelocity (I := I) g₀ T T' hδ hδ' s).toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) v from rfl]
  with_unfolding_all
    rw [hVelocity, map_add, map_add, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add, add_apply, add_apply]
  rw [lichnerowiczFib_toModel_eq_fourTrace (I := I) (M := M) g₀ T T' hδ hδ' s x
      (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
        ((ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
        (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x)) v,
    lichnerowiczFib_toModel_eq_fourTrace (I := I) (M := M) g₀ T T' hδ hδ' s x
      (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
        ((ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
        ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
          (ConnectionDifference.connectionDifferenceSection (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)).toSection x)
        (symmVelocityDiffSec (I := I) (M := M) g₀ T T' x)) v]
  rw [show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        (CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s).toSection x)
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T'))).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) v =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x v from rfl]
  have horder1Input :
      ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x from
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T'))).toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
        symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x := rfl
  have horder1 :
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
            (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x v =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          (ricciCometricFourTraceCLM (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
              ((ConnectionDifference.connectionDifferenceSection (I := I)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
              (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x))) v := by
    rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply]
    rw [linearizedRicciConnectionDifferenceOrder1Coeff,
      linearizedRicciConnectionDifferenceOrder1CoeffField_toSection]
    rw [linearizedRicciConnectionDifferenceOrder1CometricTracedCLM,
      ContinuousLinearMap.comp_apply, horder1Input]
  have horder0Input :
      ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T'))).toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
        symmVelocityDiffSec (I := I) (M := M) g₀ T T' x := rfl
  have horder0 :
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
            (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x v =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          (ricciCometricFourTraceCLM (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
              ((ConnectionDifference.connectionDifferenceSection (I := I)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
              ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
                (ConnectionDifference.connectionDifferenceSection (I := I)
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)).toSection x)
              (symmVelocityDiffSec (I := I) (M := M) g₀ T T' x))) v := by
    rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply]
    rw [linearizedRicciConnectionDifferenceOrder0Coeff,
      linearizedRicciConnectionDifferenceOrder0CoeffField_toSection]
    rw [linearizedRicciConnectionDifferenceOrder0CometricTracedCLM,
      ContinuousLinearMap.comp_apply, horder0Input]
  rw [horder1, horder0]
  ring

omit [SigmaCompactSpace M] in
theorem linearizedRicciAt_eq_covariantJet_connectionDifferenceCoeff (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x w v)
    (hT'symm : ∀ (x : M) (v w : TangentSpace I x),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x w v)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ') :
    ∀ (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (x : M) (v : Fin 2 → TangentSpace I x),
        linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (v 0) (v 1) s =
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
                (CovariantJetDecomposition.linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s
                  + (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s
                      - CovariantJetDecomposition.linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s))
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))
              + OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
                (CovariantJetDecomposition.linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s
                  + (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s
                      - CovariantJetDecomposition.linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s))
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))
              + OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
                (CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) := by
  intro s hs x v
  have hsubsymm : ∀ (b : M) (p q : TangentSpace I b),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (T - T') b p q = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀
        (T - T') b q p := by
    intro b p q
    rw [Intrinsic.MetricRealization.Perturbation.ccTensorBilin_sub, Intrinsic.MetricRealization.Perturbation.ccTensorBilin_sub, hTsymm b p q, hT'symm b p q]
  have hcollapse : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T') = T - T' :=
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g₀ (T - T') hsubsymm
  rw [add_sub_cancel, add_sub_cancel]
  let A := OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
    (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))
  let B := OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
    (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))
  let C := OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
    (CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))
  let vE : Fin 2 → E := fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)
  change linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (v 0) (v 1) s =
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (A + B + C) x vE
  have hAB : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (A + B) x vE =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 A x vE +
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 B x vE := by
    simp only [Tensor.CovGrad.UnitModel.unitModel]
    rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
      add_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add, add_apply]
  have hABC : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (A + B + C) x vE =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (A + B) x vE +
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 C x vE := by
    simp only [Tensor.CovGrad.UnitModel.unitModel]
    rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
      add_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add, add_apply]
  rw [hABC, hAB]
  dsimp only [A, B, C]
  rw [← hcollapse]
  have hlin := linearizedRicciAt_eq_lichnerowicz_velocitySecondCovGrad (I := I) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' hs x v
  change linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (v 0) (v 1) s =
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
        (DifferentialGeometry.Geometry.Operator.secondCovGradVelocity (I := I) g₀ T T' hδ hδ' s)) x vE at hlin
  rw [hlin]
  exact lichnerowicz_velocitySecondCovGrad_eq_covariantJet_symm (I := I) (M := M) g₀ T T'
    hδ hδ' x vE




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference
