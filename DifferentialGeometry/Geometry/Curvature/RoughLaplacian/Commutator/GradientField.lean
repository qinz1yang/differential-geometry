module

public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Defs
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section


open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

open Bundle Manifold
open scoped ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
lemma covGrad_contMDiff_totalSpaceMk
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 3 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorRSModel 0 3 ℝ E)
        (E := fun z : M => TensorRSSpace 0 3 I z) b
        ((covGrad (I := I) (M := M) g 0 2 T₀).toSection b)) :=
  (covGrad (I := I) (M := M) g 0 2 T₀).toSection.contMDiff

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
lemma rawTensorConnLap_covGrad_eq_frame_trace
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M) :
    rawTensorConnLap (I := I) g 0 3
        (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x =
      ∑ i : Fin (Module.finrank ℝ E),
        tensorSecondCovDeriv (I := I) g 0 3
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
          (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x :=
  rawTensorConnLap_eq_frame_trace_secondCovDeriv (I := I) g 0 3
    (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma covGrad_apply_unit_eval_two
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2) (x : M)
    (v : Fin 3 → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g 0 2 S).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) v =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          tensorCovDerivAt (I := I) (M := M) g 0 2 S x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Matrix.vecTail v) := by
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        (covGrad (I := I) (M := M) g 0 2 S).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorCovDerivAt (I := I) (M := M) g 0 2 S x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0)))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (Matrix.vecTail v i))
  exact covGrad_toSection_apply_eval (I := I) (M := M) g 0 2 S x
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i))

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma covGrad_apply_unit_eval
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    (v : Fin (s + 1) → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g 0 s S).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) v =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g 0 s S x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Matrix.vecTail v) := by
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (covGrad (I := I) (M := M) g 0 s S).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        tensorCovDerivAt (I := I) (M := M) g 0 s S x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0)))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (Matrix.vecTail v i))
  exact covGrad_toSection_apply_eval (I := I) (M := M) g 0 s S x
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i))

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma curry_covGrad_unit_eval
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    (w : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g 0 s S).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        tensorCovDerivAt (I := I) (M := M) g 0 s S x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x w))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  classical
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) s x).injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  change Tensor0SSpace.eval
      (tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g 0 s S).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w) m =
    Tensor0SSpace.eval
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        tensorCovDerivAt (I := I) (M := M) g 0 s S x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x w))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) m
  rw [Multilinear.Bundle.tensor0S_curry_apply_eval]
  rw [covGrad_apply_unit_eval (I := I) (M := M) g s S x (Fin.cons w m)]
  simp only [Fin.cons_zero, Matrix.vecTail]
  rw [show (Fin.cons w m ∘ Fin.succ) = m from funext (fun j => by simp [Fin.cons_succ])]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
lemma covDeriv_unit_eval_eq_three
    (g : SmoothRiemannianMetric I M)
    (σ : Cₛ^∞⟮I; TensorRSModel 0 3 ℝ E, (fun y : M => TensorRSSpace 0 3 I y)⟯)
    (x : M) (v : TangentSpace I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        tensorRSCovariantDerivative I M 0 3 (leviCivitaConnection (I := I) g)
          (fun y : M => σ y) x v)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)
        (fun y : M =>
          (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from σ y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
        x v := by
  classical
  rw [tensorRSCovariantDerivative_apply (I := I) (M := M) 0 3
    (leviCivitaConnection (I := I) g) σ (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M)) x v]
  rw [show (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g)
        (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) x v) = 0 from
    tensor0SCovariantDerivative_unitZero_eq_zero (I := I) (M := M)
      (leviCivitaConnection (I := I) g) x v]
  rw [map_zero, sub_zero]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
lemma covDeriv_unit_eval_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (σ : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, (fun y : M => TensorRSSpace 0 s I y)⟯)
    (x : M) (v : TangentSpace I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        tensorRSCovariantDerivative I M 0 s (leviCivitaConnection (I := I) g)
          (fun y : M => σ y) x v)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)
        (fun y : M =>
          (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from σ y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
        x v := by
  classical
  rw [tensorRSCovariantDerivative_apply (I := I) (M := M) 0 s
    (leviCivitaConnection (I := I) g) σ (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M)) x v]
  rw [show (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g)
        (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) x v) = 0 from
    tensor0SCovariantDerivative_unitZero_eq_zero (I := I) (M := M)
      (leviCivitaConnection (I := I) g) x v]
  rw [map_zero, sub_zero]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
lemma covApply_unit_eval_eq_three
    (g : SmoothRiemannianMetric I M)
    (σ : Cₛ^∞⟮I; TensorRSModel 0 3 ℝ E, (fun y : M => TensorRSSpace 0 3 I y)⟯)
    (X : Π b : M, TangentSpace I b) :
    (fun y : M =>
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
        covApply (tensorCov (I := I) g 0 3) X (fun z : M => σ z) y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) =
      covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) X
        (fun y : M =>
          (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from σ y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) := by
  funext y
  rw [covApply_apply, covApply_apply]
  exact covDeriv_unit_eval_eq_three (I := I) (M := M) g σ y (X y)

noncomputable def covApplyCovGradSection
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X)) :
    Cₛ^∞⟮I; TensorRSModel 0 3 ℝ E, (fun y : M => TensorRSSpace 0 3 I y)⟯ :=
  ContMDiffSection.mk
    (fun y : M =>
      covApply (tensorCov (I := I) g 0 3) X
        (fun z : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection z) y)
    (covApplyRS_contMDiff (I := I) g 0 3
      (covGrad_contMDiff_totalSpaceMk (I := I) (M := M) g T₀) hX)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
@[simp] lemma covApplyCovGradSection_apply
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X)) (y : M) :
    covApplyCovGradSection (I := I) (M := M) g T₀ hX y =
      covApply (tensorCov (I := I) g 0 3) X
        (fun z : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection z) y := rfl

noncomputable def unitGradField
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) :
    Π y : M, Tensor0SSpace 3 I y :=
  fun y : M =>
    (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
      (covGrad (I := I) (M := M) g 0 2 T₀).toSection y)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
@[simp] lemma unitGradField_apply
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (y : M) :
    unitGradField (I := I) (M := M) g T₀ y =
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
        (covGrad (I := I) (M := M) g 0 2 T₀).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
lemma tensorSecondCovDeriv_covGrad_unit_eval_two
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {B : Π b : M, TangentSpace I b}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B)) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        tensorSecondCovDeriv (I := I) g 0 3 B B
          (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
          (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) B
            (unitGradField (I := I) (M := M) g T₀)) x (B x) -
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
          (unitGradField (I := I) (M := M) g T₀) x
          ((leviCivitaConnection (I := I) g).toFun B x (B x)) := by
  classical
  rw [tensorSecondCovDeriv_def]
  rw [sub_apply]
  congr 1
  · have hσ : (fun y : M => covApplyCovGradSection (I := I) (M := M) g T₀ hB y) =
        (fun y : M => covApply (tensorCov (I := I) g 0 3) B
          (fun z : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection z) y) := by
      funext y; exact covApplyCovGradSection_apply (I := I) (M := M) g T₀ hB y
    have h1 := covDeriv_unit_eval_eq_three (I := I) (M := M) g
      (covApplyCovGradSection (I := I) (M := M) g T₀ hB) x (B x)
    calc
      _ = (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3
          (leviCivitaConnection (I := I) g)).toFun
          (fun y : M =>
            (covApply (tensorCov (I := I) g 0 3) B
              (fun z : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection z) y)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x (B x) := by
        simpa only [covApplyCovGradSection_apply, tensorCov] using h1
      _ = _ := by
        rw [covApply_unit_eval_eq_three (I := I) (M := M) g
          (covGrad (I := I) (M := M) g 0 2 T₀).toSection B]
        rfl
  · exact covDeriv_unit_eval_eq_three (I := I) (M := M) g
      (covGrad (I := I) (M := M) g 0 2 T₀).toSection x ((leviCivitaConnection (I := I) g).toFun B x (B x))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
theorem curry_covDeriv_succ_eq_covDeriv_curriedSection_sub_connCorrection
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (W : Π y : M, Tensor0SSpace (s + 1) I y)
    {Vfield Y : Π b : M, TangentSpace I b} {x : M}
    (hC : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E))
      (fun y => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun z : M => (TangentSpace I z →L[ℝ] Tensor0SSpace s I z)) y
        (Connection.Realization.Tensor0SBridge.curriedSection I M W y)) x)
    (hVfield : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Vfield y)) x)
    (hYfield : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) x) :
    (tensor0SCurry (I := I) (M := M) s x
        ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g)).toFun
          W x (Vfield x))) (Y x) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
          (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M W y (Y y)) x (Vfield x) -
        Connection.Realization.Tensor0SBridge.curriedSection I M W x
          ((leviCivitaConnection (I := I) g).toFun Y x (Vfield x)) := by
  classical
  have hHom := HomBundle.Basic.homBundleCovariantDerivativeFun_apply_eq
    (I := I) (M := M) (E_U := E) (U := TangentSpace I) (F := Tensor0SModel s ℝ E)
    (V := fun z : M => Tensor0SSpace s I z)
    (cov_U := leviCivitaConnection (I := I) g)
    (cov_V := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g))
    (τ := Connection.Realization.Tensor0SBridge.curriedSection I M W) (x := x) hC
    (V_field := fun y => Vfield y) (Y := fun y => Y y) hVfield hYfield
  have hsucc : tensor0SCurry (I := I) (M := M) s x
      ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g)).toFun
        W x (Vfield x)) =
      HomBundle.Basic.homBundleCovariantDerivativeFun (I := I) (M := M) (E_U := E) (U := TangentSpace I)
        (F := Tensor0SModel s ℝ E)
        (V := fun z : M => Tensor0SSpace s I z)
        (cov_U := leviCivitaConnection (I := I) g)
        (cov_V := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g))
        (τ := Connection.Realization.Tensor0SBridge.curriedSection I M W) x (Vfield x) := by
    rw [show
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g)).toFun
          W x (Vfield x) =
        (TensorNabla.Tensor0S.tensor0SCovariantDerivativeSucc I M (leviCivitaConnection (I := I) g)
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g))).toFun
          W x (Vfield x) from by
      rw [TensorNabla.Tensor0S.tensor0SCovariantDerivative_succ_eq]]
    rw [TensorNabla.Tensor0S.tensor0SCovariantDerivative_succ_apply]
    exact (tensor0SCurry (I := I) (M := M) s x).apply_symm_apply _
  rw [hsucc]
  exact hHom

noncomputable def unitGradFieldCovariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    Π y : M, Tensor0SSpace (s + 1) I y :=
  fun y : M =>
    (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
      (covGrad (I := I) (M := M) g 0 s S).toSection y)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
@[simp] lemma unitGradFieldCovariantTensor_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (y : M) :
    unitGradFieldCovariantTensor (I := I) (M := M) g s S y =
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
        (covGrad (I := I) (M := M) g 0 s S).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) := rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
lemma contMDiff_unitGradFieldCovariantTensor (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g 0 s) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) y
        (unitGradFieldCovariantTensor (I := I) (M := M) g s S y)) := by
  classical
  have hϕ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel (s + 1) ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => (Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace (s + 1) I z)) y
        ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
          (covGrad (I := I) (M := M) g 0 s S).toSection y))) :=
    (covGrad (I := I) (M := M) g 0 s S).toSection.contMDiff
  have hv : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun z : M => Tensor0SSpace 0 I z) y
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) :=
    contMDiff_unitZeroSection (I := I) (M := M)
  exact ContMDiff.clm_bundle_apply (b := fun y : M => y)
    (E₁ := fun z : M => Tensor0SSpace 0 I z) (E₂ := fun z : M => Tensor0SSpace (s + 1) I z)
    (F₁ := Tensor0SModel 0 ℝ E) (F₂ := Tensor0SModel (s + 1) ℝ E) hϕ hv

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
lemma contMDiff_curried_unitGradFieldCovariantTensor (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g 0 s) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun z : M => (TangentSpace I z →L[ℝ] Tensor0SSpace s I z)) y
        (Connection.Realization.Tensor0SBridge.curriedSection I M (unitGradFieldCovariantTensor (I := I) (M := M) g s S) y)) :=
  (Connection.Realization.contMDiff_curriedSection_iff_section (I := I) (M := M)
    (unitGradFieldCovariantTensor (I := I) (M := M) g s S)).mp
    (contMDiff_unitGradFieldCovariantTensor (I := I) (M := M) g s S)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma curry_unitGradFieldCovariantTensor_eq (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g 0 s) (y : M) (w : TangentSpace I y) :
    Connection.Realization.Tensor0SBridge.curriedSection I M (unitGradFieldCovariantTensor (I := I) (M := M) g s S) y w =
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from
        tensorCovDerivAt (I := I) (M := M) g 0 s S y
          (tangentSpaceModelContinuousLinearEquiv (I := I) y w))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) := by
  rw [Connection.Realization.curriedSection_apply, unitGradFieldCovariantTensor_apply]
  exact curry_covGrad_unit_eval (I := I) (M := M) g s S y w

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
lemma covGrad_contMDiff_totalSpaceMk_covariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 (s + 1) ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorRSModel 0 (s + 1) ℝ E)
        (E := fun z : M => TensorRSSpace 0 (s + 1) I z) b
        ((covGrad (I := I) (M := M) g 0 s S).toSection b)) :=
  (covGrad (I := I) (M := M) g 0 s S).toSection.contMDiff

noncomputable def covApplyCovGradSectionCovariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X)) :
    @ContMDiffSection ℝ _ E _ _ H _ I M _ _ (TensorRSModel 0 (s + 1) ℝ E) _ _ ∞
      (fun y : M => TensorRSSpace 0 (s + 1) I y)
      (TensorField.tensorRSBundleTopology 0 (s + 1)) (fun _ => inferInstance)
      (TensorField.tensorRSBundleFiber 0 (s + 1)) :=
  @ContMDiffSection.mk ℝ _ E _ _ H _ I M _ _ (TensorRSModel 0 (s + 1) ℝ E) _ _ ∞
    (fun y : M => TensorRSSpace 0 (s + 1) I y)
    (TensorField.tensorRSBundleTopology 0 (s + 1)) (fun _ => inferInstance)
    (TensorField.tensorRSBundleFiber 0 (s + 1))
    (fun y : M =>
      covApply (tensorCov (I := I) g 0 (s + 1)) X
        (fun z : M => (covGrad (I := I) (M := M) g 0 s S).toSection z) y)
    (covApplyRS_contMDiff (I := I) g 0 (s + 1)
      (covGrad_contMDiff_totalSpaceMk_covariantTensor (I := I) (M := M) g s S) hX)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
@[simp] lemma covApplyCovGradSectionCovariantTensor_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X)) (y : M) :
    covApplyCovGradSectionCovariantTensor (I := I) (M := M) g s S hX y =
      covApply (tensorCov (I := I) g 0 (s + 1)) X
        (fun z : M => (covGrad (I := I) (M := M) g 0 s S).toSection z) y := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
lemma covApply_unit_eval_eq
    (g : SmoothRiemannianMetric I M) (t : ℕ)
    (σ : Cₛ^∞⟮I; TensorRSModel 0 t ℝ E, (fun y : M => TensorRSSpace 0 t I y)⟯)
    (X : Π b : M, TangentSpace I b) :
    (fun y : M =>
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace t I y from
        covApply (tensorCov (I := I) g 0 t) X (fun z : M => σ z) y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) =
      covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M t (leviCivitaConnection (I := I) g)) X
        (fun y : M =>
          (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace t I y from σ y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) := by
  funext y
  rw [covApply_apply, covApply_apply]
  exact covDeriv_unit_eval_eq (I := I) (M := M) g t σ y (X y)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
lemma tensorSecondCovDeriv_covGrad_unit_eval
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {B : Π b : M, TangentSpace I b}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B)) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        tensorSecondCovDeriv (I := I) g 0 (s + 1) B B
          (fun y : M => (covGrad (I := I) (M := M) g 0 s S).toSection y) x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g)).toFun
          (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1)
              (leviCivitaConnection (I := I) g)) B
            (unitGradFieldCovariantTensor (I := I) (M := M) g s S)) x (B x) -
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g)).toFun
          (unitGradFieldCovariantTensor (I := I) (M := M) g s S) x
          ((leviCivitaConnection (I := I) g).toFun B x (B x)) := by
  classical
  rw [tensorSecondCovDeriv_def]
  rw [sub_apply]
  congr 1
  · have h1 := covDeriv_unit_eval_eq (I := I) (M := M) g (s + 1)
      (covApplyCovGradSectionCovariantTensor (I := I) (M := M) g s S hB) x (B x)
    calc
      _ = (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1)
          (leviCivitaConnection (I := I) g)).toFun
          (fun y : M =>
            (covApply (tensorCov (I := I) g 0 (s + 1)) B
              (fun z : M => (covGrad (I := I) (M := M) g 0 s S).toSection z) y)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x (B x) := by
        simpa only [covApplyCovGradSectionCovariantTensor_apply, tensorCov] using h1
      _ = _ := by
        rw [covApply_unit_eval_eq (I := I) (M := M) g (s + 1)
          (covGrad (I := I) (M := M) g 0 s S).toSection B]
        rfl
  · exact covDeriv_unit_eval_eq (I := I) (M := M) g (s + 1)
      (covGrad (I := I) (M := M) g 0 s S).toSection x ((leviCivitaConnection (I := I) g).toFun B x (B x))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma curry_unitGradFieldCovariantTensor_eq_tensorCov_unit
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    (y : M) (v : TangentSpace I y) :
    Connection.Realization.Tensor0SBridge.curriedSection I M
        (unitGradFieldCovariantTensor (I := I) (M := M) g s S) y v =
      ((tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) y v)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) := by
  calc
    _ = (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from
          tensorCovDerivAt (I := I) (M := M) g 0 s S y
            (tangentSpaceModelContinuousLinearEquiv (I := I) y v))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) :=
      curry_unitGradFieldCovariantTensor_eq (I := I) (M := M) g s S y v
    _ = _ := by
      rw [tensorCovDerivAt_def (I := I) (M := M) g 0 s S y
        (tangentSpaceModelContinuousLinearEquiv (I := I) y v),
        (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm_apply_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma covDeriv_curried_unitGradFieldCovariantTensor_eq_tensorCov_unit
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {Y : Π y : M, TangentSpace I y}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) (x : M) (v : TangentSpace I x) :
    (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
        (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M
          (unitGradFieldCovariantTensor (I := I) (M := M) g s S) y (Y y)) x v =
      ((tensorCov (I := I) g 0 s).toFun
        (covApply (tensorCov (I := I) g 0 s) Y (fun y : M => S.toSection y)) x v)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  let σ : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, (fun y : M => TensorRSSpace 0 s I y)⟯ :=
    ContMDiffSection.mk
      (fun y : M => covApply (tensorCov (I := I) g 0 s) Y (fun z : M => S.toSection z) y)
      (covApplyRS_contMDiff (I := I) g 0 s
        (T := fun z : M => S.toSection z) S.toSection.contMDiff (X := Y) hY)
  have hField : (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M
        (unitGradFieldCovariantTensor (I := I) (M := M) g s S) y (Y y)) =
      (fun y : M => (σ y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) :=
    funext (fun y => curry_unitGradFieldCovariantTensor_eq_tensorCov_unit
      (I := I) (M := M) g s S y (Y y))
  exact (congrArg (fun F : Π y : M, Tensor0SSpace s I y =>
    (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun F x v)
    hField).trans (covDeriv_unit_eval_eq (I := I) (M := M) g s σ x v).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem tensorSecondCovDeriv_eq_covGrad_succ_twoSlotEval
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {X Y : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) (x : M)
    (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
          (covGrad (I := I) (M := M) g 0 (s + 1)
            (covGrad (I := I) (M := M) g 0 s S)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Fin.cons (X x) (Fin.cons (Y x) m)) =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          tensorSecondCovDeriv (I := I) g 0 s X Y (fun y : M => S.toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        m := by
  classical
  let GS : SmoothCcTensor g 0 (s + 1) := covGrad (I := I) (M := M) g 0 s S
  let W : Π y : M, Tensor0SSpace (s + 1) I y :=
    unitGradFieldCovariantTensor (I := I) (M := M) g s S
  let C := tensorCov (I := I) g 0 s
  let D := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)
  have hcurried (y : M) (v : TangentSpace I y) :
      Connection.Realization.Tensor0SBridge.curriedSection I M W y v =
        (C.toFun (fun z : M => S.toSection z) y v)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) :=
    curry_unitGradFieldCovariantTensor_eq_tensorCov_unit (I := I) (M := M) g s S y v
  have hOuter :
      D.toFun (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M W y (Y y)) x (X x) =
        (C.toFun (covApply C Y (fun y : M => S.toSection y)) x (X x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) :=
    covDeriv_curried_unitGradFieldCovariantTensor_eq_tensorCov_unit
      (I := I) (M := M) g s S hY x (X x)
  have hSecond :
      tensor0SCurry (I := I) (M := M) s x
          ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1)
            (leviCivitaConnection (I := I) g)).toFun W x (X x)) (Y x) =
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          tensorSecondCovDeriv (I := I) g 0 s X Y (fun y : M => S.toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
    calc
      _ = D.toFun (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M W y (Y y)) x (X x) -
          Connection.Realization.Tensor0SBridge.curriedSection I M W x
            ((leviCivitaConnection (I := I) g).toFun Y x (X x)) :=
        curry_covDeriv_succ_eq_covDeriv_curriedSection_sub_connCorrection
          (I := I) (M := M) g s W (Vfield := X) (Y := Y) (x := x)
          ((contMDiff_curried_unitGradFieldCovariantTensor (I := I) (M := M) g s S x).mdifferentiableAt (by simp))
          ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
      _ = (C.toFun (covApply C Y (fun y : M => S.toSection y)) x (X x))
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
          (C.toFun (fun y : M => S.toSection y) x
            ((leviCivitaConnection (I := I) g).toFun Y x (X x)))
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) :=
        congrArg₂ (fun a b : Tensor0SSpace s I x => a - b) hOuter
          (hcurried x ((leviCivitaConnection (I := I) g).toFun Y x (X x)))
      _ = _ := by
        simpa only [sub_apply] using
          (congrArg (fun T : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x =>
            T (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
            (tensorSecondCovDeriv_def (I := I) g 0 s X Y
              (fun y : M => S.toSection y) x)).symm
  have hTop :
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        tensorCovDerivAt (I := I) (M := M) g 0 (s + 1) GS x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x)))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1)
        (leviCivitaConnection (I := I) g)).toFun W x (X x) := by
    rw [tensorCovDerivAt_def (I := I) (M := M) g 0 (s + 1) GS x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x)),
      (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm_apply_apply]
    exact covDeriv_unit_eval_eq (I := I) (M := M) g (s + 1) GS.toSection x (X x)
  calc
    _ = Tensor0SSpace.eval
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            tensorCovDerivAt (I := I) (M := M) g 0 (s + 1) GS x
              (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x)))
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) (Fin.cons (Y x) m) := by
      have htail : Matrix.vecTail (Fin.cons (X x) (Fin.cons (Y x) m)) =
          Fin.cons (Y x) m := by
        simp only [Matrix.vecTail]
        exact funext (fun j => by simp [Fin.cons_succ])
      simpa only [Fin.cons_zero, htail] using
        covGrad_apply_unit_eval (I := I) (M := M) g (s + 1) GS x
          (Fin.cons (X x) (Fin.cons (Y x) m))
    _ = Tensor0SSpace.eval
          ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1)
            (leviCivitaConnection (I := I) g)).toFun W x (X x)) (Fin.cons (Y x) m) :=
      congrArg (fun T : Tensor0SSpace (s + 1) I x =>
        Tensor0SSpace.eval T (Fin.cons (Y x) m)) hTop
    _ = Tensor0SSpace.eval
          (tensor0SCurry (I := I) (M := M) s x
            ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1)
              (leviCivitaConnection (I := I) g)).toFun W x (X x)) (Y x)) m :=
      (Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
        (T := (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1)
          (leviCivitaConnection (I := I) g)).toFun W x (X x)) (v0 := Y x) (vs := m)).symm
    _ = _ := congrArg (fun T : Tensor0SSpace s I x => Tensor0SSpace.eval T m) hSecond

end Curvature
end Geometry
end DifferentialGeometry

end
