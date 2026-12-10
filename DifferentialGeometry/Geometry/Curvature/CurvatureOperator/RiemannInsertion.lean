module

public import DifferentialGeometry.Geometry.Operator.Tensor.SlotPassZero
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.SlotFree
public import DifferentialGeometry.Geometry.Operator.Tensor.CoefficientReindexing
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Operator.Tensor
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

def curvatureInsertionPerm : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩

noncomputable def curvatureInsertionReindexFiber (x : M)
    (A : Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x :=
  A.comp
    ((tensor0SSpaceContinuousLinearEquiv (I := I) 2 x).symm.toContinuousLinearMap.comp
      (((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
            (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv.toContinuousLinearMap).comp
        (tensor0SSpaceContinuousLinearEquiv (I := I) 2 x).toContinuousLinearMap))

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma curvatureInsertionReindexFiber_apply (x : M)
    (A : Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x)
    (D : Tensor0SSpace 2 I x) :
    curvatureInsertionReindexFiber (I := I) x A D =
      A (Tensor0SSpace.ofModel
        (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
          (Tensor0SSpace.toModel D))) := by
  rw [curvatureInsertionReindexFiber, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  congr 1

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem curvatureInsertionReindexFiber_contMDiff
    (g : SmoothRiemannianMetric I M) (R : SmoothCcTensor g 2 4) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 4 ℝ E)
        (E := fun z : M => TensorRSSpace 2 4 I z) x
        (curvatureInsertionReindexFiber (I := I) x
          (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from R.toSection x))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 4 ℝ E) (V₂ := fun x : M => Tensor0SSpace 4 I x)
    (φ := fun x => curvatureInsertionReindexFiber (I := I) x
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from R.toSection x))
  intro Y
  have hYσ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
            (Tensor0SSpace.toModel (Y x))))) := by
    refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x => (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
          (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
            (Tensor0SSpace.toModel (Y x))) : Tensor0SSpace 2 I x))).mpr ?_
    have hYcoord := (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x => Y x)).mp Y.contMDiff
    intro τ x₀
    refine (hYcoord (τ ∘ Equiv.swap (0 : Fin 2) 1) x₀).congr_of_eventuallyEq ?_
    filter_upwards [Filter.univ_mem] with x _
    rw [continuousMultilinearMap_basis_repr, continuousMultilinearMap_basis_repr]
    change (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
        (Tensor0SSpace.toModel (Y x)))
        (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x)
            ((Module.finBasis ℝ E) (τ j)))) = _
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rfl
  have hRY := ContMDiff.clm_bundle_apply (b := id) R.toSection.contMDiff hYσ
  refine hRY.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
    (E := fun z : M => Tensor0SSpace 4 I z) x t)
    (curvatureInsertionReindexFiber_apply (I := I) x
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from R.toSection x) (Y x)).symm

noncomputable def curvatureInsertionReindex
    (g : SmoothRiemannianMetric I M) (R : SmoothCcTensor g 2 4) :
    SmoothCcTensor g 2 4 where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace 2 4 I x from
          curvatureInsertionReindexFiber (I := I) x
            (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from R.toSection x))
      contMDiff_toFun := curvatureInsertionReindexFiber_contMDiff (I := I) (M := M) g R }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma curvatureInsertionReindex_toSection
    (g : SmoothRiemannianMetric I M) (R : SmoothCcTensor g 2 4) (x : M) :
    (curvatureInsertionReindex (I := I) (M := M) g R).toSection x =
      curvatureInsertionReindexFiber (I := I) x
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from R.toSection x) := rfl

noncomputable def curvatureInsertion (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 4 :=
  -rsDomDomCongrSection (I := I) (M := M) g 2 4
    curvatureInsertionPerm
    (curvatureInsertionReindex (I := I) (M := M) g
      (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 1 3 1
        (slotFreeOpCc (I := I) (M := M) g 1)))

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma curvatureInsertion_trace_value
    (g : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) (v : Fin 4 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (rsDomDomCongrSection (I := I) (M := M) g 2 4
            curvatureInsertionPerm
            (curvatureInsertionReindex (I := I) (M := M) g
              (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 1 3 1
                (slotFreeOpCc (I := I) (M := M) g 1)))).toSection x) D) v =
      -Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (riemannOp (leviCivitaConnection (I := I) g) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 3))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))),
          v 1] := by
  classical
  let Rv : TangentSpace I x :=
    riemannOp (leviCivitaConnection (I := I) g) x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 3))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
  rw [rsDomDomCongrSection_toSection,
    toModel_rsDomDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [curvatureInsertionReindex_toSection]
  have hout :
      (fun i : Fin 4 ↦ v (curvatureInsertionPerm i)) =
        ![v 1, v 2, v 3, v 0] := by
    funext i
    fin_cases i <;> rfl
  rw [hout]
  simp only [Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter, Nat.add_zero]
  set D' : Tensor0SSpace 2 I x :=
    Tensor0SSpace.ofModel (I := I) (x := x)
      (ContinuousMultilinearMap.domDomCongr
        (Equiv.swap (0 : Fin 2) 1)
        (Tensor0SSpace.toModel D)) with hD'_def
  have hreindex :
      curvatureInsertionReindexFiber (I := I) x
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
            (slotFreeOpCc (I := I) (M := M) g 1)).toSection x) D =
        DifferentialGeometry.Geometry.OperatorField.Defs.Connection.slotExtendFib (I := I) (M := M) 1 3 x
          (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
            (slotFreeOpCc (I := I) (M := M) g 1).toSection x) D' := by
    rw [hD'_def]
    exact reindexCoefficientInputSlotsFiber_apply
      (I := I) 2 4 (Equiv.swap (0 : Fin 2) 1) x _ D
  rw [hreindex]
  rw [show
    (![v 1, v 2, v 3, v 0] : Fin 4 → E) =
      Fin.cons (v 1)
        (![v 2, v 3, v 0] : Fin 3 → E) from by
    funext i
    fin_cases i <;> rfl]
  rw [DifferentialGeometry.Geometry.OperatorField.Basic.Connection.slotExtendFib_apply_eval
    (I := I) (M := M) 1 3 x
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
      (slotFreeOpCc (I := I) (M := M) g 1).toSection x)
    D' (v 1) (![v 2, v 3, v 0] : Fin 3 → E)]
  let A : Tensor0SSpace 1 I x :=
    tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D'
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
  let m : Fin 1 → TangentSpace I x := fun _ ↦
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)
  let mE : Fin 1 → E := fun _ ↦ v 0
  have hcurv :
      (![v 2, v 3, v 0] : Fin 3 → E) =
        Fin.cons (v 2) (Fin.cons (v 3) mE) := by
    funext i
    fin_cases i <;> rfl
  have hpair :
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x Rv, v 1] =
        Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x Rv)
          (fun _ : Fin 1 ↦ v 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hcurv, hpair]
  change
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
          (slotFreeOpCc (I := I) (M := M) g 1).toSection x) A)
        (Fin.cons (v 2) (Fin.cons (v 3) mE)) =
      -Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x Rv)
          (fun _ : Fin 1 ↦ v 1))
  have hsf :
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
            (slotFreeOpCc (I := I) (M := M) g 1).toSection x) A)
          (Fin.cons (v 2) (Fin.cons (v 3) mE)) =
        -Tensor0SSpace.toModel A
          (Function.update mE 0
            (tangentSpaceModelContinuousLinearEquiv (I := I) x Rv)) := by
    rw [slotFreeOpCc_apply]
    have hraw := slotFreeCurvOpFib_apply_eval
      (I := I) (M := M) g 1 x A
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 3)) m
    simp only [← Tensor0SSpace.toModel_apply_tangent] at hraw
    have hinput :
        (fun i ↦ tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2))
            (Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 3)) m) :
              Fin 3 → TangentSpace I x) i)) =
          Fin.cons (v 2) (Fin.cons (v 3) mE) := by
      funext i
      fin_cases i <;> with_unfolding_all rfl
    have hupdate :
        (fun i ↦ tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Function.update m 0 Rv i)) =
          Function.update mE 0
            (tangentSpaceModelContinuousLinearEquiv (I := I) x Rv) := by
      funext i
      fin_cases i
      with_unfolding_all rfl
    rw [hinput] at hraw
    simp only [Fin.sum_univ_one] at hraw
    rw [hupdate] at hraw
    exact hraw
  rw [hsf]
  have hupd :
      Function.update mE (0 : Fin 1)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x Rv) =
        fun _ : Fin 1 ↦
          tangentSpaceModelContinuousLinearEquiv (I := I) x Rv := by
    funext i
    fin_cases i
    simp
  rw [hupd]
  change
    -Tensor0SSpace.toModel
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x
          D' ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))
        (fun _ : Fin 1 ↦
          tangentSpaceModelContinuousLinearEquiv (I := I) x Rv) =
      -Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x Rv)
          (fun _ : Fin 1 ↦ v 1))
  rw [Multilinear.Bundle.tensor0S_curry_toModel_apply
      (I := I) (M := M),
    hD'_def, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  apply congrArg (Tensor0SSpace.toModel D)
  funext i
  fin_cases i <;> rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem curvatureInsertion_toModel
    (g : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) (v : Fin 4 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (curvatureInsertion (I := I) (M := M) g).toSection x) D) v =
      Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (riemannOp (leviCivitaConnection (I := I) g) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 3))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))),
          v 1] := by
  classical
  have h := curvatureInsertion_trace_value (I := I) (M := M) g x D v
  simpa only [curvatureInsertion, SmoothCcTensor.toSection_neg,
    ContMDiffSection.coe_neg, Pi.neg_apply, Tensor0SSpace.toModel_neg, neg_apply,
    neg_neg] using congrArg Neg.neg h

end Curvature
end Geometry
end DifferentialGeometry
