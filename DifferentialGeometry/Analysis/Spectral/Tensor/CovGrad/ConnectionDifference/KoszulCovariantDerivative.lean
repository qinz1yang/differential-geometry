module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.DifferenceKoszul
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.CcTensorBilinForm
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


def bilinEvalFn (V : Π b : M, Tensor0SSpace 2 I b)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : M → ℝ :=
  fun b => Tensor0SSpace.eval (V b) (Fin.cons (Y b) ![Z b])

private def bilinCurriedSec (V : Π b : M, Tensor0SSpace 2 I b)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Π b : M, Tensor0SSpace 0 I b :=
  fun b => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
    (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M V y (Y y)) b (Z b)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma scalarFn_bilinCurriedSec
    (V : Π b : M, Tensor0SSpace 2 I b)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M (bilinCurriedSec (I := I) (M := M) V Y Z) =
      bilinEvalFn (I := I) (M := M) V Y Z := by
  funext b
  rw [scalarFn_eq_toModel_elim0 (I := I) (M := M), bilinCurriedSec, bilinEvalFn]
  rw [show (fun i : Fin 0 => Fin.elim0 i) =
      (fun i : Fin 0 => tangentSpaceModelContinuousLinearEquiv (I := I) b i.elim0) from
    Subsingleton.elim _ _, Tensor0SSpace.toModel_apply_tangent]
  rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 0)
        (T := fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M V y (Y y))]
  rw [Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
        (T := DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M V b (Y b)) (v0 := Z b)
        (vs := (fun i => Fin.elim0 i))]
  rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 1) (T := V)]
  rw [Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
        (T := V b) (v0 := Y b) (vs := Fin.cons (Z b) (fun i => Fin.elim0 i))]
  congr 1

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private theorem tensor0SCovariantDerivative02_consEval_leibnizDefect
    (g₀ : SmoothRiemannianMetric I M) (V : Π b : M, Tensor0SSpace 2 I b) {x : M}
    (hV : TensorSectionMDiffAt (I := I) 2 V x)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    Tensor0SSpace.eval
        ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀)).toFun V x v)
        (Fin.cons (Y x) ![Z x]) =
      NormedSpace.fromTangentSpace (bilinEvalFn (I := I) (M := M) V Y Z x)
        (mfderiv I 𝓘(ℝ) (bilinEvalFn (I := I) (M := M) V Y Z) x v)
        - Tensor0SSpace.eval (V x)
            (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v) ![Z x])
        - Tensor0SSpace.eval (V x)
            (Fin.cons (Y x) ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v]) := by
  classical
  set W₁ : Π b : M, Tensor0SSpace 1 I b :=
    fun b => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M V b (Y b) with hW₁
  have hW₁_mdiff : TensorSectionMDiffAt (I := I) 1 W₁ x :=
    tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 1 V hV Y
  have hpeel1 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 1 V hV Y v ![Z x]
  have hpeel2 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 0 W₁ hW₁_mdiff Z v (fun i => Fin.elim0 i)
  have hbase : Tensor0SSpace.eval
      ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g₀)).toFun
        (fun b : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W₁ b (Z b)) x v)
      (fun i => Fin.elim0 i) =
      NormedSpace.fromTangentSpace (bilinEvalFn (I := I) (M := M) V Y Z x)
        (mfderiv I 𝓘(ℝ) (bilinEvalFn (I := I) (M := M) V Y Z) x v) := by
    rw [tensor0SCovariantDerivative_zero_eval_apply (I := I) (M := M) g₀
      (fun b : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W₁ b (Z b)) x v]
    rw [show (fun b : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M W₁ b (Z b)) =
        bilinCurriedSec (I := I) (M := M) V Y Z from rfl]
    rw [scalarFn_bilinCurriedSec (I := I) (M := M) V Y Z]
    rfl
  have hcorr2 : Tensor0SSpace.eval (W₁ x)
        (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v) (fun i => Fin.elim0 i)) =
      Tensor0SSpace.eval (V x)
        (Fin.cons (Y x) ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v]) := by
    have hW₁x : W₁ x = DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M V x (Y x) := rfl
    rw [hW₁x, DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply]
    rw [Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := V x) (v0 := Y x)
      (vs := Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v)
        (fun i => Fin.elim0 i))]
    refine congrArg _ ?_
    funext k
    fin_cases k <;> rfl
  rw [hpeel1]
  rw [show (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M V y (Y y)) = W₁ from rfl]
  rw [show (![Z x] : Fin 1 → TangentSpace I x) =
      Fin.cons (Z x) (fun i => Fin.elim0 i) from by
    funext k; refine Fin.cases rfl (fun j => j.elim0) k]
  rw [hpeel2, hbase, hcorr2]
  ring

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covGrad_unitModel_eval_eq_leibnizDefect
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (v : TangentSpace I x)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Fin.cons v (Fin.cons (Y x) ![Z x])) =
      NormedSpace.fromTangentSpace
          (bilinEvalFn (I := I) (M := M)
            (unitEvalSection (I := I) (M := M) g₀ 2 S) Y Z x)
          (mfderiv I 𝓘(ℝ)
            (bilinEvalFn (I := I) (M := M)
              (unitEvalSection (I := I) (M := M) g₀ 2 S) Y Z) x v)
        - Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 2 S x)
            (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v) ![Z x])
        - Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 2 S x)
            (Fin.cons (Y x) ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v]) := by
  classical
  have hV : TensorSectionMDiffAt (I := I) 2 (unitEvalSection (I := I) (M := M) g₀ 2 S) x :=
    ((contMDiff_unitEvalSection (I := I) (M := M) g₀ 2 S) x).mdifferentiableAt (by simp)
  rw [CovariantGradient.covGrad_toSection_apply_natural (I := I) (M := M) g₀ 0 2 S x
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) (Fin.cons v (Fin.cons (Y x) ![Z x]))]
  rw [show (Fin.cons v (Fin.cons (Y x) ![Z x]) : Fin 3 → TangentSpace I x) 0 = v from rfl]
  rw [show Matrix.vecTail (Fin.cons v (Fin.cons (Y x) ![Z x]) : Fin 3 → TangentSpace I x)
        = Fin.cons (Y x) ![Z x] from by
      funext k; simp only [Matrix.vecTail, Function.comp]
      refine Fin.cases rfl (fun j => ?_) k
      refine Fin.cases rfl (fun j' => ?_) j
      exact j'.elim0]
  rw [CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) g₀ 0 2 S x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x v)]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [covDeriv_unit_eval_eq (I := I) (M := M) g₀ 2 S.toSection x v]
  exact tensor0SCovariantDerivative02_consEval_leibnizDefect (I := I) (M := M) g₀
    (unitEvalSection (I := I) (M := M) g₀ 2 S) hV Y Z v

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitEvalSection_eval_eq_ccTensorBilin
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) (b : M)
    (Y Z : TangentSpace I b) :
    Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S b) (Fin.cons Y ![Z]) =
      smoothCcTensorBilinForm (I := I) g₀ S b Y Z := by
  rw [ccTensorBilin_apply (I := I) g₀ S b Y Z]
  rw [ccTensorModel]
  rw [show Mixed.ccTensorMultilinear (I := I) g₀ S b =
      (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from S.toSection b)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) b) from rfl]
  rw [unitEvalSection]
  refine congrArg _ ?_
  funext k
  fin_cases k <;> rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covGrad_unitModel_eval_eq_metricCovariantDerivative_sub
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w =
        g₁.inner b u w - g₁'.inner b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Fin.cons (X x) (Fin.cons (Y x) ![Z x])) =
      metricCovDeriv (I := I) g₁ (leviCivitaConnection (I := I) g₀)
          (fun b => X b) (fun b => Y b) (fun b => Z b) x
        - metricCovDeriv (I := I) g₁' (leviCivitaConnection (I := I) g₀)
          (fun b => X b) (fun b => Y b) (fun b => Z b) x := by
  classical
  rw [covGrad_unitModel_eval_eq_leibnizDefect (I := I) (M := M) g₀ S x (X x) Y Z]
  have hfun : bilinEvalFn (I := I) (M := M) (unitEvalSection (I := I) (M := M) g₀ 2 S) Y Z =
      fun b : M => g₁.inner b (Y b) (Z b) - g₁'.inner b (Y b) (Z b) := by
    funext b
    rw [bilinEvalFn, unitEvalSection_eval_eq_ccTensorBilin (I := I) (M := M) g₀ S b (Y b) (Z b),
      hbil b (Y b) (Z b)]
  rw [hfun]
  have hcorrY : Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S x)
        (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) ![Z x]) =
      g₁.inner x ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x)
        - g₁'.inner x ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x) := by
    rw [unitEvalSection_eval_eq_ccTensorBilin (I := I) (M := M) g₀ S x
      ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x), hbil]
  have hcorrZ : Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S x)
        (Fin.cons (Y x) ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x)]) =
      g₁.inner x (Y x) ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x))
        - g₁'.inner x (Y x) ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x)) := by
    rw [unitEvalSection_eval_eq_ccTensorBilin (I := I) (M := M) g₀ S x (Y x)
      ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x)), hbil]
  rw [hcorrY, hcorrZ]
  have hg₁ : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => g₁.inner b (Y b) (Z b)) x :=
    (DifferentialGeometry.Geometry.Operator.contMDiff_g_inner_of_smooth_sections
      (I := I) (M := M) g₁ Y Z x).mdifferentiableAt (by simp)
  have hg₁' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => g₁'.inner b (Y b) (Z b)) x :=
    (DifferentialGeometry.Geometry.Operator.contMDiff_g_inner_of_smooth_sections
      (I := I) (M := M) g₁' Y Z x).mdifferentiableAt (by simp)
  have hsplit : NormedSpace.fromTangentSpace
        (g₁.inner x (Y x) (Z x) - g₁'.inner x (Y x) (Z x))
        (mfderiv I 𝓘(ℝ)
          (fun b : M => g₁.inner b (Y b) (Z b) - g₁'.inner b (Y b) (Z b)) x (X x)) =
      NormedSpace.fromTangentSpace (g₁.inner x (Y x) (Z x))
          (mfderiv I 𝓘(ℝ) (fun b : M => g₁.inner b (Y b) (Z b)) x (X x))
        - NormedSpace.fromTangentSpace (g₁'.inner x (Y x) (Z x))
            (mfderiv I 𝓘(ℝ) (fun b : M => g₁'.inner b (Y b) (Z b)) x (X x)) := by
    rw [show (fun b : M => g₁.inner b (Y b) (Z b) - g₁'.inner b (Y b) (Z b)) =
        (fun b : M => g₁.inner b (Y b) (Z b)) - (fun b : M => g₁'.inner b (Y b) (Z b)) from rfl]
    rw [mfderiv_sub hg₁ hg₁']
    rfl
  rw [hsplit]
  rw [metricCovDeriv, metricCovDeriv]
  ring

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covGrad_unitModel_eval_eq_metricDifferenceCovariantDerivative_sub
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w =
        g₁.inner b u w - g₁'.inner b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Fin.cons (X x) (Fin.cons (Y x) ![Z x])) =
      metricDiffCovDeriv (I := I) g₁ g₀
          (fun b => X b) (fun b => Y b) (fun b => Z b) x
        - metricDiffCovDeriv (I := I) g₁' g₀
          (fun b => X b) (fun b => Y b) (fun b => Z b) x := by
  rw [covGrad_unitModel_eval_eq_metricCovariantDerivative_sub (I := I) (M := M) g₀ g₁ g₁' S hbil X Y Z x]
  rw [metricDiffCovDeriv_eq_metricCovDeriv (I := I) g₁ g₀
        (Y := fun b => Y b) (Z := fun b => Z b) Y.mdifferentiableAt Z.mdifferentiableAt,
      metricDiffCovDeriv_eq_metricCovDeriv (I := I) g₁' g₀
        (Y := fun b => Y b) (Z := fun b => Z b) Y.mdifferentiableAt Z.mdifferentiableAt]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma bilinEvalFn_unitEvalSection_eq_eval
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) (b : M)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    bilinEvalFn (I := I) (M := M) (unitEvalSection (I := I) (M := M) g₀ 2 S) Y Z b =
      Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S b)
        (Fin.cons (Y b) ![Z b]) := rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covGrad_domDomCongrSection_swap_eval
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (v : TangentSpace I x)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2
            (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Fin.cons v (Fin.cons (Y x) ![Z x])) =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Fin.cons v (Fin.cons (Z x) ![Y x])) := by
  classical
  have hswap : ∀ b : M, ∀ (P Q : TangentSpace I b),
      Tensor0SSpace.eval
          (unitEvalSection (I := I) (M := M) g₀ 2
            (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S) b) (Fin.cons P ![Q]) =
        Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S b)
          (Fin.cons Q ![P]) := by
    intro b P Q
    rw [← Tensor0SSpace.toModel_apply_tangent, ← Tensor0SSpace.toModel_apply_tangent]
    change UnitModel.unitModel (I := I) (M := M) g₀ 2
        (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S) b
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) b
            (((Fin.cons P ![Q]) : Fin 2 → TangentSpace I b) i)) =
      UnitModel.unitModel (I := I) (M := M) g₀ 2 S b
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) b
          (((Fin.cons Q ![P]) : Fin 2 → TangentSpace I b) i))
    rw [RicciDeTurck.domDomCongrSection_unitModel (I := I) g₀ (Equiv.swap 0 1) S b]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    congr 1
    funext k
    fin_cases k <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [covGrad_unitModel_eval_eq_leibnizDefect (I := I) (M := M) g₀
        (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S) x v Y Z,
      covGrad_unitModel_eval_eq_leibnizDefect (I := I) (M := M) g₀ S x v Z Y]
  have hbil : bilinEvalFn (I := I) (M := M)
        (unitEvalSection (I := I) (M := M) g₀ 2
          (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S)) Y Z =
      bilinEvalFn (I := I) (M := M) (unitEvalSection (I := I) (M := M) g₀ 2 S) Z Y := by
    funext b
    rw [bilinEvalFn_unitEvalSection_eq_eval, bilinEvalFn_unitEvalSection_eq_eval]
    exact hswap b (Y b) (Z b)
  rw [hbil]
  have hcorr1 : Tensor0SSpace.eval
        (unitEvalSection (I := I) (M := M) g₀ 2
          (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S) x)
        (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v) ![Z x]) =
      Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S x)
        (Fin.cons (Z x) ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v]) :=
    hswap x ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v) (Z x)
  have hcorr2 : Tensor0SSpace.eval
        (unitEvalSection (I := I) (M := M) g₀ 2
          (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S) x)
        (Fin.cons (Y x) ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v]) =
      Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S x)
        (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v) ![Y x]) :=
    hswap x (Y x) ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v)
  rw [hcorr1, hcorr2]
  ring




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference

end
