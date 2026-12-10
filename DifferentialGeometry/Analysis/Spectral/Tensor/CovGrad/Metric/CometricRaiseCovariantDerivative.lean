module

public import DifferentialGeometry.Geometry.Operator.Tensor.CometricRaise
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.LoweredTensors
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.VectorBundle.Constructions

public section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma interior_product_eq_tensor0S_curry (s : ℕ) (x : M) (v : TangentSpace I x)
    (D : Tensor0SSpace (s + 1) I x) :
    DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) s x v D =
      DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (M := M) s x D v := by
  apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  rw [Sobolev.interiorProduct_toModel_eval_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) s x v D w]
  rw [Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
    (T := D) (v0 := v) (vs := w)]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma covDeriv_one_eq_dualToCotangent_cotangentCov
    (g₀ : SmoothRiemannianMetric I M)
    (w : ContMDiffSection I (Tensor0SModel 1 ℝ E) ∞ (fun y : M => Tensor0SSpace 1 I y))
    (x : M) (v0 : TangentSpace I x) :
    TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
        (fun y : M => w y) x v0 =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
        ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
          (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (w b)) x v0) := by
  classical
  apply DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro u
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply,
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_dualToCotangent]
  obtain ⟨Y, hYx⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x u
  have hDmd : TensorSectionMDiffAt (I := I) 1 (fun y : M => w y) x :=
    (w.contMDiff x).mdifferentiableAt (by norm_num)
  have hbridge := tensor0SCovariantDerivative_one_cotangentToCLM
    (I := I) g₀ (fun y : M => w y) hDmd Y v0
  have hθmd : MDiffAtCotangent (I := I) (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (w b)) x := by
    have h1 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : M => TangentSpace I z →L[ℝ] ℝ) b
          (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (w b))) :=
      ConnectionDifference.cotangentToCLMField_contMDiff (I := I) w
    exact (h1 x).mdifferentiableAt (by norm_num)
  have hYmd : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (Y y)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hpair := cotangentCov_dualPairing (leviCivitaConnection (I := I) g₀)
    (θ := fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (w b)) hθmd (Y := fun b : M => Y b) hYmd v0
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
          (fun y : M => w y) x v0) u
      = DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
            (fun y : M => w y) x v0) u from rfl]
  rw [← hYx]
  rw [hbridge, hpair]
  simp only [add_sub_cancel_right, ContinuousLinearMap.coe_coe]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma covDeriv_sharp_field_eq (g₀ : SmoothRiemannianMetric I M)
    (w : ContMDiffSection I (Tensor0SModel 1 ℝ E) ∞ (fun y : M => Tensor0SSpace 1 I y))
    {x : M} (v0 : TangentSpace I x)
    (hsharp : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        (inverseMetricSharpFib (I := I) g₀ y (w y))) x) :
    (leviCivitaConnection (I := I) g₀).toFun
        (fun y : M => inverseMetricSharpFib (I := I) g₀ y (w y)) x v0 =
      inverseMetricSharpFib (I := I) g₀ x
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
          (fun y : M => w y) x v0) := by
  rw [inverseMetricSharpField_covGrad_eq_zero (I := I) g₀ (fun y : M => w y) hsharp v0]
  rw [covDeriv_one_eq_dualToCotangent_cotangentCov (I := I) (M := M) g₀ w x v0]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem tensorCovDerivAt_cometricRaiseSlot0Field_eq (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 (s + 2)) (x : M) (v : E) :
    CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 1 (s + 1)
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s S) x v =
      cometricRaiseSlot0Fib (I := I) g₀ s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
            CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 2) S x v)
          (UnitModel.unitTensor (I := I) (M := M) x)) := by
  classical
  let v0 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v
  apply ContinuousLinearMap.ext
  intro D
  obtain ⟨w, hw⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := Tensor0SModel 1 ℝ E) (V := fun y : M => Tensor0SSpace 1 I y) (n := (⊤ : ℕ∞)) x D
  let Wsec : Π y : M, Tensor0SSpace (s + 2) I y :=
    fun y => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 2) I y from S.toSection y)
      (UnitModel.unitTensor (I := I) (M := M) y)
  have hYsharp_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        (inverseMetricSharpFib (I := I) g₀ y (w y))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (inverseMetricSharpField_contMDiff (I := I) g₀) w.contMDiff
  let Ysharp : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => inverseMetricSharpFib (I := I) g₀ y (w y), hYsharp_smooth⟩
  have hYsharp_app : ∀ y : M, Ysharp y = inverseMetricSharpFib (I := I) g₀ y (w y) :=
    fun _ => rfl
  have hraiseToSection : ∀ y : M,
      (show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection y) =
        cometricRaiseSlot0Fib (I := I) g₀ s y (Wsec y) := fun y =>
    DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field_toSection (I := I) (M := M) g₀ s S y
  have hraise_apply (y : M) (α : Tensor0SSpace 1 I y) :
      (show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection y) α =
      DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (M := M) (s + 1) y (Wsec y)
        (inverseMetricSharpFib (I := I) g₀ y α) := by
    rw [hraiseToSection y, DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Fib_clm_apply,
      interior_product_eq_tensor0S_curry]
  have hWsec_at : TensorSectionMDiffAt (I := I) (s + 2) Wsec x :=
    (contMDiff_unitEvalSection (I := I) (M := M) g₀ (s + 2) S x).mdifferentiableAt (by norm_num)
  have hDderiv : TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 2)
      (leviCivitaConnection (I := I) g₀) Wsec x
        v0 =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 2) S x v)
        (UnitModel.unitTensor (I := I) (M := M) x) := by
    rw [CovariantGradient.tensorCovDerivAt_def]
    exact (covDeriv_unit_eval_eq (I := I) (M := M) g₀ (s + 2)
      S.toSection x v0).symm
  rw [← hw]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ s x _ (w x)]
  rw [interior_product_eq_tensor0S_curry (I := I) (M := M) (s + 1) x
    (inverseMetricSharpFib (I := I) g₀ x (w x)) _]
  rw [CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) g₀ 1 (s + 1)
    (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s S) x v]
  have hHL := TensorNabla.TensorRS.tensorRSCovariantDerivative_apply (I := I) (M := M) 1 (s + 1)
    (leviCivitaConnection (I := I) g₀) (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection w x
      v0
  rw [hHL]
  have hfun : (fun y : M => (show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection y) (w y)) =
      (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M Wsec y (Ysharp y)) := by
    funext y
    exact hraise_apply y (w y)
  have hτD : (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x)
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
          (fun y : M => w y) x
            v0) =
      DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M Wsec x
        (inverseMetricSharpFib (I := I) g₀ x
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
            (fun y : M => w y) x
              v0)) := by
    exact hraise_apply x _
  rw [hfun]
  rw [tensor0SCovariantDerivative_curriedSection_hom_leibniz (I := I) (M := M) g₀ (s + 1)
    Wsec hWsec_at Ysharp v0]
  rw [hτD]
  rw [show (fun y : M => Ysharp y) =
      (fun y : M => inverseMetricSharpFib (I := I) g₀ y (w y)) from funext hYsharp_app]
  rw [covDeriv_sharp_field_eq (I := I) (M := M) g₀ w
    v0
    (hYsharp_smooth.contMDiffAt.mdifferentiableAt (by simp))]
  rw [add_sub_cancel_right, hDderiv, hYsharp_app x]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem covGrad_cometricRaiseSlot0Field_eq (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 (s + 2)) :
    CovariantGradient.covGrad (I := I) (M := M) g₀ 1 (s + 1) (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s S) =
      DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ (s + 1)
        (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin (s + 2 + 1)) 1)
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 (s + 2) S)) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  set W' : SmoothCcTensor g₀ 0 (s + 2 + 1) :=
    RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin (s + 2 + 1)) 1)
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 (s + 2) S) with hW'
  rw [CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g₀ 1 (s + 1)
    (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s S) x D m]
  rw [tensorCovDerivAt_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ s S x (m 0)]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ s x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 2) S x (m 0))
      (UnitModel.unitTensor (I := I) (M := M) x)) D]
  rw [Sobolev.interiorProduct_toModel_eval_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) (s + 1) x (inverseMetricSharpFib (I := I) g₀ x D)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 2) S x (m 0))
      (UnitModel.unitTensor (I := I) (M := M) x)) (Matrix.vecTail m)]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field_toSection (I := I) (M := M) g₀ (s + 1) W' x]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ (s + 1) x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2 + 1) I x from W'.toSection x)
      (UnitModel.unitTensor (I := I) (M := M) x)) D]
  rw [Sobolev.interiorProduct_toModel_eval_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) (s + 2) x (inverseMetricSharpFib (I := I) g₀ x D)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2 + 1) I x from W'.toSection x)
      (UnitModel.unitTensor (I := I) (M := M) x)) m]
  rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2 + 1) I x from W'.toSection x)
          (UnitModel.unitTensor (I := I) (M := M) x)) =
      UnitModel.unitModel (I := I) (M := M) g₀ (s + 2 + 1) W' x from rfl]
  rw [hW', RicciDeTurck.domDomCongrSection_unitModel (I := I) g₀ (Equiv.swap (0 : Fin (s + 2 + 1)) 1)
    (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 (s + 2) S) x]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [show UnitModel.unitModel (I := I) (M := M) g₀ (s + 2 + 1)
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 (s + 2) S) x =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2 + 1) I x from
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 (s + 2) S).toSection x)
          (UnitModel.unitTensor (I := I) (M := M) x)) from rfl]
  have harg : (fun i : Fin (s + 2 + 1) =>
        (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) g₀ x D))
            m : Fin (s + 2 + 1) → E)
          ((Equiv.swap (0 : Fin (s + 2 + 1)) 1) i)) =
      Fin.cons (m 0)
        (Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₀ x D))
          (Matrix.vecTail m)) := by
    have h1eq : (1 : Fin (s + 2 + 1)) = Fin.succ (0 : Fin (s + 2)) := by
      apply Fin.ext
      simp
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Equiv.swap_apply_left, h1eq, Fin.cons_succ, Fin.cons_zero]
    · refine Fin.cases ?_ (fun k => ?_) j
      · rw [h1eq]
        simp only [Equiv.swap_apply_right, Fin.cons_zero, Fin.cons_succ]
      · have hne0 : (Fin.succ (Fin.succ k) : Fin (s + 2 + 1)) ≠ 0 := Fin.succ_ne_zero _
        have hne1 : (Fin.succ (Fin.succ k) : Fin (s + 2 + 1)) ≠ 1 := by
          rw [h1eq]
          exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        simp only [Fin.cons_succ, Matrix.vecTail, Function.comp_apply]
  rw [harg]
  rw [CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g₀ 0 (s + 2) S x
    (UnitModel.unitTensor (I := I) (M := M) x)
    (Fin.cons (m 0)
      (Fin.cons
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) g₀ x D))
        (Matrix.vecTail m)))]
  rfl




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric

end
