module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.PrincipalEndomorphismTrace
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.SymmetrizedCovariantTwoTensor
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import all DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.PrincipalEndomorphismTrace
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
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
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Module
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
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace

section InnerProductSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def alignedPrincipalEndoCrossMetric (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : E →ₗ[ℝ] E where
  toFun := fun v => tangentSpaceModelContinuousLinearEquiv (I := I) x
    (inverseMetricSharpFib (I := I) gop x
      (dualToCotangent (I := I)
        (((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
          (fun b => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) :
          TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))
  map_add' := fun v v' => by
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    let A := (cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
      (fun b => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
    change e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          ((A (e.symm (v + v')) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x)))) =
      e (inverseMetricSharpFib (I := I) gop x
          (dualToCotangent (I := I)
            ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x)))) +
        e (inverseMetricSharpFib (I := I) gop x
          (dualToCotangent (I := I)
            ((A (e.symm v') : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x))))
    rw [map_add, map_add]
    change e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          (((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x)) +
            ((A (e.symm v') : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x))))) = _
    rw [dualToCotangent_add, map_add, map_add]
  map_smul' := fun c v => by
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    let A := (cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
      (fun b => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
    change e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          ((A (e.symm (c • v)) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x)))) =
      c • e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x))))
    rw [map_smul, map_smul]
    change e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          (c • ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x))))) = _
    rw [dualToCotangent_smulC, map_smul, map_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] private lemma alignedPrincipalEndoCcross_apply (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (inverseMetricSharpFib (I := I) gop x
          (dualToCotangent (I := I)
            (((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
              (fun b => cotangentToCLM (I := I)
                (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v :
              TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) := by
  simp [alignedPrincipalEndoCrossMetric]

private def g1PrincipalVecCcross (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    TangentSpace I x :=
  inverseMetricSharpFib (I := I) gop x
    (dualToCotangent (I := I)
      (((cotangentCov (leviCivitaConnection (I := I) gop)).toFun
        (fun b => cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v :
        TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))

def alignCorrectionVecCrossMetric (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    TangentSpace I x :=
  inverseMetricSharpFib (I := I) gop x
    (dualToCotangent (I := I)
      (-(LinearMap.toContinuousLinearMap
        { toFun := fun w => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y x)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x w v)
          map_add' := by
            intro w w'
            rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x (w + w') v =
              DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x w v +
                DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x w' v from by rw [map_add]; rfl]
            rw [map_add]
          map_smul' := by
            intro c w
            rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x (c • w) v =
              c • DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x w v from by rw [map_smul]; rfl]
            rw [map_smul]; rfl } : TangentSpace I x →L[ℝ] ℝ)))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma g1Principal_splitCcross
    (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    g1PrincipalVecCcross (I := I) (M := M) g₀ gop gcov Z Y x v =
      inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          (((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
            (fun b => cotangentToCLM (I := I)
              (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))
        + alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x v := by
  classical
  rw [g1PrincipalVecCcross, alignCorrectionVecCrossMetric]
  rw [← map_add]
  congr 1
  rw [← dualToCotangent_add]
  congr 1
  ext w
  rw [LinearMap.add_apply]
  have hθ := koszulCovGradCovecCLM_mdiffAtCotangent (I := I) (M := M) g₀ gcov Z Y x
  have halign := cotangentCov_leviCivita_diff (I := I) (M := M) g₀ gop hθ v w
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  rw [show ((cotangentCov (leviCivitaConnection (I := I) gop)).toFun
        (fun b => cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v) w =
      ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
          (fun b => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v) w
        - cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y x)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x w v) from by linarith [halign]]
  rw [show ((-(LinearMap.toContinuousLinearMap
        { toFun := fun w => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y x)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x w v)
          map_add' := by
            intro w w'
            rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x (w + w') v =
              DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x w v +
                DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x w' v from by rw [map_add]; rfl]
            rw [map_add]
          map_smul' := by
            intro c w
            rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x (c • w) v =
              c • DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x w v from by rw [map_smul]; rfl]
            rw [map_smul]; rfl } : TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) w)
              =
      -(cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y x)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gop g₀ x w v)) from rfl]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma alignedPrincipalEndoCcross_inner_secondKoszul
    (g₀ gop gcov : SmoothRiemannianMetric I M) (S' : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S' b u w = gcov.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v ζ : TangentSpace I x) :
    gop.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x v))) ζ =
      (1 / 2 : ℝ) *
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S') x)
              ![v, Z x, Y x, ζ]
            + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S') x)
                ![v, Y x, Z x, ζ]
            - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S') x)
                ![v, ζ, Z x, Y x])
        + (1 / 2 : ℝ) *
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S') x)
              ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v, Y x, ζ]
            + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![Z x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v, ζ]
            + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v, Z x, ζ]
            + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![Y x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v, ζ]
            - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![ζ, (leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v, Y x]
            - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![ζ, Z x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v]) := by
  classical
  let Xf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x v, smoothExtensionTangent_contMDiff (I := I) x v⟩
  have hXfx : Xf x = v := smoothExtensionTangent_eq (I := I) x v
  rw [alignedPrincipalEndoCcross_apply]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [inverseMetricSharpFib_inner (I := I) gop x _ ζ, cotangentToDualLinear_apply]
  rw [← hXfx]
  have hbridge := koszulCovGradCovec_covDeriv_eq_secondCovGrad (I := I) (M := M) g₀ gcov S' hbil Xf
    Y Z x ζ
  rw [hXfx]
  rw [hXfx] at hbridge
  exact hbridge

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma alignedPrincipalEndoCcross_trace_eq
    (g₀ gop gcov : SmoothRiemannianMetric I M) (S' : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S' b u w = gcov.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    LinearMap.trace ℝ E (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x) =
      UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ gop)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S')) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + secondKoszulFrameRemainder (I := I) (M := M) g₀ gop S' Z Y x := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  rw [← trace_eq_cometricLmodel_pairing_sum (I := I) (M := M) gop x
    (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x)]
  have hcoord : (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i)) =
      ![e (Z x), e (Y x)] := by
    funext i
    fin_cases i <;> rfl
  rw [hcoord]
  rw [covDerivConnectionDifference_tracedPrincipal_eq_operatorFieldApply (I := I) (M := M)
    g₀ gop S' x ![e (Z x), e (Y x)]]
  rw [secondKoszulFrameRemainder]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  let d := cometricLmodel (I := I) gop x
    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis k))
  let b := (Module.finBasis ℝ E) k
  have h := alignedPrincipalEndoCcross_inner_secondKoszul (I := I) (M := M)
    g₀ gop gcov S' hbil Z Y x (e.symm d) (e.symm b)
  convert h using 1
  all_goals with_unfolding_all rfl

def alignmentTraceRemainderCross (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)))) i

def palatiniTracedPrincipalRemainderCrossMetric (g₀ gop gcov : SmoothRiemannianMetric I M)
    (S' : SmoothCcTensor g₀ 0 2) (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  secondKoszulFrameRemainder (I := I) (M := M) g₀ gop S' Z Y x
    + alignmentTraceRemainderCross (I := I) (M := M) g₀ gop gcov Z Y x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem palatini_tracedPrincipal_cross_eq_combinedTrace
    (g₀ gop gcov : SmoothRiemannianMetric I M) (S' : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S' b u w = gcov.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) gop x
            (dualToCotangent (I := I)
              (((cotangentCov (leviCivitaConnection (I := I) gop)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ gop)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S')) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + palatiniTracedPrincipalRemainderCrossMetric (I := I) (M := M)
            g₀ gop gcov S' Z Y x := by
  classical
  have hsumeq : (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) gop x
            (dualToCotangent (I := I)
              (((cotangentCov (leviCivitaConnection (I := I) gop)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      ∑ i : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) i
          + (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)))) i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    have hsplit := g1Principal_splitCcross (I := I) (M := M) g₀ gop gcov Z Y x
      (e.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
    unfold g1PrincipalVecCcross at hsplit
    have hsplitE := congrArg e hsplit
    rw [hsplitE]
    rw [map_add, map_add, Finsupp.add_apply]
    rw [← alignedPrincipalEndoCcross_apply]
    simp only [e, ContinuousLinearEquiv.apply_symm_apply]
  rw [hsumeq, Finset.sum_add_distrib]
  rw [trace_eq_basis_repr_sum
    (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x)]
  rw [alignedPrincipalEndoCcross_trace_eq (I := I) (M := M) g₀ gop gcov S' hbil Z Y x]
  rw [palatiniTracedPrincipalRemainderCrossMetric, alignmentTraceRemainderCross]
  ring

def palatiniTracedPrincipalDiffRemainder (g₀ g₁ g₁' : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  palatiniTracedPrincipalRemainder (I := I) (M := M) g₀ g₁ S Z Y x
    - palatiniTracedPrincipalRemainderCrossMetric (I := I) (M := M) g₀ g₁ g₁' S' Z Y x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem palatini_tracedPrincipalDiff_covector_eq_combinedTrace
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T b u w)
    (hg₁' : ∀ (b : M) (u w : TangentSpace I b),
      g₁'.inner b u w = g₀.inner b u w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T' b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i)
      - (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + palatiniTracedPrincipalDiffRemainder (I := I) (M := M) g₀ g₁ g₁'
            (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T') Z Y
              x := by
  classical
  let S : SmoothCcTensor (I := I) (M := M) g₀ 0 2 := ccTensor02Symm (I := I) (M := M) g₀ T
  let S' : SmoothCcTensor (I := I) (M := M) g₀ 0 2 := ccTensor02Symm (I := I) (M := M) g₀ T'
  let Φ : SmoothCcTensor (I := I) (M := M) g₀ 4 2 := ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
  let v : Fin 2 → E := fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i)
  let P : SmoothCcTensor (I := I) (M := M) g₀ 0 2 → ℝ := fun U =>
    UnitModel.unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 U)) x v
  have hsub (a b : SmoothCcTensor (I := I) (M := M) g₀ 0 2) :
      UnitModel.unitModel (I := I) (M := M) g₀ 2 (a - b) x v =
        UnitModel.unitModel (I := I) (M := M) g₀ 2 a x v -
          UnitModel.unitModel (I := I) (M := M) g₀ 2 b x v := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b,
      DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add
        (I := I) (M := M) g₀ 2 a ((-1 : ℝ) • b) x,
      DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_smul
        (I := I) (M := M) g₀ 2 (-1 : ℝ) b x,
      add_apply, smul_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg]
  have hprincipal : P (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) =
      P S - P S' := by
    dsimp only [P]
    rw [ccTensor02Symm_sub (I := I) (M := M) g₀ T T',
      iteratedCovGrad_sub (I := I) (M := M) g₀ 0 2 2 S S',
      OperatorField.Basic.Spectral.operatorFieldApplication_sub_right (I := I) (M := M) g₀ 4 2 Φ
        (CovariantGradient.iteratedCovGrad (I := I) (M := M) g₀ 0 2 2 S)
        (CovariantGradient.iteratedCovGrad (I := I) (M := M) g₀ 0 2 2 S'), hsub]
  have hbil := smoothCcTensorBilinForm_ccTensor02Symm_eq_metric_sub
    (I := I) (M := M) g₀ g₁ T hg₁
  have hbil' := smoothCcTensorBilinForm_ccTensor02Symm_eq_metric_sub
    (I := I) (M := M) g₀ g₁' T' hg₁'
  have htrace := palatini_tracedPrincipal_eq_combinedTrace
    (I := I) (M := M) g₀ g₁ S hbil Z Y x
  have htrace' := palatini_tracedPrincipal_cross_eq_combinedTrace
    (I := I) (M := M) g₀ g₁ g₁' S' hbil' Z Y x
  refine (congrArg₂ (fun a b : ℝ => a - b) htrace htrace').trans ?_
  change (P S + palatiniTracedPrincipalRemainder (I := I) (M := M) g₀ g₁ S Z Y x) -
      (P S' + palatiniTracedPrincipalRemainderCrossMetric (I := I) (M := M)
        g₀ g₁ g₁' S' Z Y x) =
    P (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) +
      (palatiniTracedPrincipalRemainder (I := I) (M := M) g₀ g₁ S Z Y x -
        palatiniTracedPrincipalRemainderCrossMetric (I := I) (M := M) g₀ g₁ g₁' S' Z Y x)
  exact (add_sub_add_comm _ _ _ _).trans
    (congrArg (fun a : ℝ => a +
      (palatiniTracedPrincipalRemainder (I := I) (M := M) g₀ g₁ S Z Y x -
        palatiniTracedPrincipalRemainderCrossMetric (I := I) (M := M) g₀ g₁ g₁' S' Z Y x))
      hprincipal.symm)

def palatiniTracedPrincipalZRemainderCross (g₀ gop gcov : SmoothRiemannianMetric I M)
    (S' : SmoothCcTensor g₀ 0 2) (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  (∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
      (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov
          (⟨smoothExtensionTangent (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
            smoothExtensionTangent_contMDiff (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩)
          W x (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))
        - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) i)
  + (∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov
          (⟨smoothExtensionTangent (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
            smoothExtensionTangent_contMDiff (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩)
          W x (V x))) i)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem palatini_tracedPrincipal_Zslot_cross_eq_combinedTrace
    (g₀ gop gcov : SmoothRiemannianMetric I M) (S' : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) gop x
            (dualToCotangent (I := I)
              (((cotangentCov (leviCivitaConnection (I := I) gop)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ gcov
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ gop)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S')) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i))
        + palatiniTracedPrincipalZRemainderCross (I := I) (M := M) g₀ gop gcov S' V W x := by
  classical
  rw [← alignedPrincipalEndo_metricPerturbation_trace_eq (I := I) (M := M) g₀ gop S' V W x]
  rw [← trace_eq_basis_repr_sum (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x)]
  rw [palatiniTracedPrincipalZRemainderCross]
  have hsumeq : ∀ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) gop x
            (dualToCotangent (I := I)
              (((cotangentCov (leviCivitaConnection (I := I) gop)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ gcov
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) i
          + ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov
                  (⟨smoothExtensionTangent (I := I) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
                    smoothExtensionTangent_contMDiff (I := I) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩) W x
                    (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))
                - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) i
            + (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
                (tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩) W x (V x))) i) := by
    intro i
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    set ei : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (e.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
        smoothExtensionTangent_contMDiff (I := I) x (e.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩ with hei
    have hsplit := g1Principal_splitCcross (I := I) (M := M) g₀ gop gcov ei W x (V x)
    unfold g1PrincipalVecCcross at hsplit
    have hsplitE := congrArg e hsplit
    rw [hsplitE]
    rw [map_add, map_add, Finsupp.add_apply, ← alignedPrincipalEndoCcross_apply]
    rw [show (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov ei W x (e (V x))) i =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) i
          + (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov ei W x (e (V x))
                - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) i from by
      rw [map_sub, Finsupp.sub_apply]
      ring]
    rw [add_assoc]
  rw [Finset.sum_congr rfl fun i _ => hsumeq i]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

def palatiniTracedPrincipalZDiffRemainder (g₀ g₁ g₁' : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  palatiniTracedPrincipalZRemainder (I := I) (M := M) g₀ g₁ S V W x
    - palatiniTracedPrincipalZRemainderCross (I := I) (M := M) g₀ g₁ g₁' S' V W x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem palatini_tracedPrincipalDiff_Zslot_eq_combinedTrace
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                      (⟨smoothExtensionTangent (I := I) x
                          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
                        smoothExtensionTangent_contMDiff (I := I) x
                          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i)
      - (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                      (⟨smoothExtensionTangent (I := I) x
                          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
                        smoothExtensionTangent_contMDiff (I := I) x
                          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
              (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i))
        + palatiniTracedPrincipalZDiffRemainder (I := I) (M := M) g₀ g₁ g₁'
            (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T')
              V W x := by
  classical
  rw [palatini_tracedPrincipal_Zslot_eq_combinedTrace (I := I) (M := M) g₀ g₁
        (ccTensor02Symm (I := I) (M := M) g₀ T) V W x]
  rw [palatini_tracedPrincipal_Zslot_cross_eq_combinedTrace (I := I) (M := M) g₀ g₁ g₁'
        (ccTensor02Symm (I := I) (M := M) g₀ T') V W x]
  rw [palatiniTracedPrincipalZDiffRemainder]
  rw [ccTensor02Symm_sub (I := I) (M := M) g₀ T T']
  rw [iteratedCovGrad_sub (I := I) g₀ 0 2 2
        (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T')]
  have hoperatorFieldApplication_sub : OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
    (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T)
          - CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T))
        - OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')) := by
    rw [show (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T)
          - CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')) =
        CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T)
          + (-1 : ℝ) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')
            from by
      rw [neg_one_smul]; abel]
    rw [OperatorField.Basic.Spectral.operatorFieldApplication_add_right, OperatorField.Basic.Spectral.operatorFieldApplication_smul_right, neg_one_smul]
    abel
  rw [hoperatorFieldApplication_sub]
  have hsub : ∀ (a b : SmoothCcTensor g₀ 0 2),
      UnitModel.unitModel (I := I) (M := M) g₀ 2 (a - b) x
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i)) =
        UnitModel.unitModel (I := I) (M := M) g₀ 2 a x
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i))
          - UnitModel.unitModel (I := I) (M := M) g₀ 2 b x
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i)) := by
    intro a b
    rw [show a - b = a + (-1 : ℝ) • b from by rw [neg_one_smul]; abel,
        DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_smul]
    rw [add_apply, smul_apply]
    simp only [smul_eq_mul]
    ring
  rw [hsub]
  ring

end InnerProductSpaceModel




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference

end
