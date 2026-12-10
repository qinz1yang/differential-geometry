module

public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Data.Bundle
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Model.TensorRS
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.Endomorphism
public import DifferentialGeometry.Geometry.Connection.TensorNabla.RawDefs.MCovariant

@[expose] public section

namespace DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity


open _root_.Bundle Set DifferentialGeometry.Geometry.Connection.TensorNabla.FixedChart
open scoped BigOperators Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

noncomputable def vectorFieldModelPullbackWithin (x₀ : M)
    (X : (x : M) → TangentSpace I x) (z : E) : E :=
  tangentSpaceModelContinuousLinearEquiv (I := 𝓘(𝕜, E)) z
    (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
      X (Set.range I) z)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [IsManifold I ∞ M] in
theorem vector_field_model_pullback_within_eq_mpullback_within (x₀ : M)
    (X : (x : M) → TangentSpace I x) (z : E) :
    vectorFieldModelPullbackWithin (I := I) x₀ X z =
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
        X (Set.range I) z := by
  unfold vectorFieldModelPullbackWithin
  rw [tangentSpaceModelContinuousLinearEquiv_apply]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] in
private theorem fderivWithin_chart_scalar_eq_mvfderiv
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x₀ : M) (φ : E -> 𝕜) (f : M -> 𝕜)
    (hf : MDifferentiableAt I 𝓘(𝕜, 𝕜) f x₀)
    (heq :
      φ =ᶠ[𝓝[Set.range I] (extChartAt I x₀ x₀)]
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f) :
    fderivWithin 𝕜 φ (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) =
      mvfderiv (I := I) f x₀ (X x₀) := by
  let z₀ : E := extChartAt I x₀ x₀
  have hzRange : z₀ ∈ Set.range I :=
    extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)
  have hX :
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
          (fun x => X x) (Set.range I) z₀ =
        X x₀ := by
    simp only [z₀, VectorField.mpullbackWithin_apply]
    rw [extChartAt_to_inv]
    exact mfderivWithin_extChartAt_symm_inverse_apply (I := I) (x := x₀) (X x₀)
  have hfd :
      fderivWithin 𝕜 φ (Set.range I) z₀ =
        fderivWithin 𝕜 (writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f)
          (Set.range I) z₀ :=
    heq.fderivWithin_eq_of_mem hzRange
  change
    fderivWithin 𝕜 φ (Set.range I) z₀
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x) z₀) =
      mvfderiv (I := I) f x₀ (X x₀)
  unfold vectorFieldModelPullbackWithin mvfderiv
  rw [hX, hf.mfderiv, hfd]
  rfl

private theorem tangentFieldModelInChart_fderivWithin_eq_sum_mvfderiv_coord
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : (x : M) -> TangentSpace I x) (x₀ : M)
    (hVmodel :
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
              (extChartAt I x₀ p))) x₀) :
    fderivWithin 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
        (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) =
      ∑ i : Fin (Module.finrank 𝕜 E),
        mvfderiv (I := I)
          (fun p : M =>
            (Module.finBasis 𝕜 E).coord i
              (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
                (extChartAt I x₀ p))) x₀ (X x₀) •
          (Module.finBasis 𝕜 E) i := by
  classical
  let F : E -> E := tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
  let b : Module.Basis (Fin (Module.finrank 𝕜 E)) 𝕜 E := Module.finBasis 𝕜 E
  have hbasis := DifferentialGeometry.Analysis.fderivWithin_eq_sum_basis_coord
    (F := F) (u := Set.range I) (y := extChartAt I x₀ x₀)
    (Xy := vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
      (extChartAt I x₀ x₀))
    hVmodel (I.uniqueDiffOn (extChartAt I x₀ x₀)
      (extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)))
  rw [hbasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  let f : M -> 𝕜 := fun p : M => b.coord i (F (extChartAt I x₀ p))
  let φ : E -> 𝕜 := fun y : E => b.coord i (F y)
  have hφ : DifferentiableWithinAt 𝕜 φ (Set.range I) (extChartAt I x₀ x₀) := by
    exact (LinearMap.toContinuousLinearMap (b.coord i)).differentiableAt.comp_differentiableWithinAt
      (x := extChartAt I x₀ x₀) hVmodel
  have heq :
      φ =ᶠ[𝓝[Set.range I] (extChartAt I x₀ x₀)]
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
    have hright : extChartAt I x₀ ((extChartAt I x₀).symm y) = y :=
      (extChartAt I x₀).right_inv hy
    simp only [φ, f, writtenInExtChartAt, Function.comp_apply, ext_chart_model_space_apply]
    change b.coord i (F y) =
      b.coord i (F (extChartAt I x₀ ((extChartAt I x₀).symm y)))
    rw [hright]
  exact fderivWithin_chart_scalar_eq_mvfderiv
    (I := I) X x₀ φ f (hcoord i) heq

theorem covariantDerivative_modelInChart_center_eq_fderiv_plus_connection
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : (x : M) -> TangentSpace I x) (x₀ : M)
    (hV : MDiffAt (T% V) x₀)
    (hVmodel :
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
              (extChartAt I x₀ p))) x₀) :
    tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
        (fun p : M => (cov V p) (X p)) (extChartAt I x₀ x₀) =
      fderivWithin 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
        (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) +
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀
        (extChartAt I x₀ x₀)
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) := by
  classical
  let b := Module.finBasis 𝕜 E
  let zfun : Fin (Module.finrank 𝕜 E) -> M -> 𝕜 :=
    fun i p =>
      b.coord i
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ p))
  have hsum := covariantDerivative_modelInChart_center_eq_sum
    (𝕜 := 𝕜) (I := I) cov (fun x => X x) V x₀ hV hcoord
  have hderiv :=
    tangentFieldModelInChart_fderivWithin_eq_sum_mvfderiv_coord
      (I := I) X V x₀ hVmodel hcoord
  calc
    tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
        (fun p : M => (cov V p) (X p)) (extChartAt I x₀ x₀)
        =
      (∑ i : Fin (Module.finrank 𝕜 E),
        mvfderiv (I := I) (zfun i) x₀ (X x₀) • b i) +
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀
        (extChartAt I x₀ x₀)
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) := by
          simpa [b, zfun] using hsum
    _ =
      fderivWithin 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
        (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) +
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀
        (extChartAt I x₀ x₀)
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) := by
          rw [hderiv]

omit [CompleteSpace 𝕜] in
private theorem tensor0SModelInChart_apply_modelSlots_center {s : ℕ}
    (A : (x : M) -> TensorField.Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) s x)
    (V : Fin s -> (x : M) -> TangentSpace I x) (x₀ : M) :
    tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        s x₀ A (extChartAt I x₀ x₀)
        (fun a : Fin s =>
          tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
            (extChartAt I x₀ x₀)) =
      A x₀ (fun a : Fin s => V a x₀) := by
  have hcenter : ∀ (V : (x : M) -> TangentSpace I x),
      (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) = V x₀ := by
    intro V
    let e := trivializationAt E (TangentSpace I : M -> Type _) x₀
    unfold tangentFieldModelInChart
    change e.symmL 𝕜 x₀
      (e.continuousLinearMapAt 𝕜 ((extChartAt I x₀).symm (extChartAt I x₀ x₀))
        (V ((extChartAt I x₀).symm (extChartAt I x₀ x₀)))) = V x₀
    rw [extChartAt_to_inv]
    exact e.symmL_continuousLinearMapAt
      (R := 𝕜) (FiberBundle.mem_baseSet_trivializationAt' x₀) (V x₀)
  rw [tensor0SModelInChart_apply]
  rw [extChartAt_to_inv]
  congr
  funext a
  exact hcenter (V a)

omit [CompleteSpace 𝕜] in
private theorem tensor0SModelInChart_apply_update_modelSlot_center {s : ℕ}
    (A : (x : M) -> TensorField.Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) s x)
    (V : Fin s -> (x : M) -> TangentSpace I x)
    (W : (x : M) -> TangentSpace I x) (x₀ : M) (a : Fin s) :
    tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        s x₀ A (extChartAt I x₀ x₀)
        (Function.update
          (fun b : Fin s =>
            tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V b)
              (extChartAt I x₀ x₀))
          a
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ W
            (extChartAt I x₀ x₀))) =
      A x₀ (Function.update (fun b : Fin s => V b x₀) a (W x₀)) := by
  have hcenter : ∀ (V : (x : M) -> TangentSpace I x),
      (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) = V x₀ := by
    intro V
    let e := trivializationAt E (TangentSpace I : M -> Type _) x₀
    unfold tangentFieldModelInChart
    change e.symmL 𝕜 x₀
      (e.continuousLinearMapAt 𝕜 ((extChartAt I x₀).symm (extChartAt I x₀ x₀))
        (V ((extChartAt I x₀).symm (extChartAt I x₀ x₀)))) = V x₀
    rw [extChartAt_to_inv]
    exact e.symmL_continuousLinearMapAt
      (R := 𝕜) (FiberBundle.mem_baseSet_trivializationAt' x₀) (V x₀)
  rw [tensor0SModelInChart_apply]
  rw [extChartAt_to_inv]
  congr
  funext b
  by_cases hb : b = a
  · subst hb
    simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
      ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe,
      Function.comp_apply, Function.update_self]
    exact hcenter W
  · simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
      ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe,
      Function.comp_apply, Function.update_of_ne hb]
    exact hcenter (V b)

omit [CompleteSpace 𝕜] in
private theorem fderivWithin_tensor0S_eval_modelSlots_center_eq_mvfderiv {s : ℕ}
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (α : TensorField.Coordinates.Field.Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (V : Fin s -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => α p (fun a : Fin s => V a p)) x₀) :
    fderivWithin 𝕜
        (fun y : E =>
          tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
            (M := M) s x₀ (fun x => α x) y
            (fun a : Fin s =>
              tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a) y))
        (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) =
      mvfderiv (I := I) (fun p : M => α p (fun a : Fin s => V a p))
        x₀ (X x₀) := by
  let φ : E -> 𝕜 :=
    fun y : E =>
      tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) s x₀ (fun x => α x) y
        (fun a : Fin s =>
          tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a) y)
  let f : M -> 𝕜 := fun p : M => α p (fun a : Fin s => V a p)
  have heq :
      φ =ᶠ[𝓝[Set.range I] (extChartAt I x₀ x₀)]
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
    have hleft : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
      (extChartAt I x₀).map_target hy
    have hbase :
        (extChartAt I x₀).symm y ∈
          (trivializationAt E (TangentSpace I : M -> Type _) x₀).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hleft
    simp only [φ, f, writtenInExtChartAt, Function.comp_apply, ext_chart_model_space_apply]
    rw [tensor0SModelInChart_apply]
    congr
    funext a
    unfold tangentFieldModelInChart
    exact (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL_continuousLinearMapAt
      (R := 𝕜) hbase (V a ((extChartAt I x₀).symm y))
  exact fderivWithin_chart_scalar_eq_mvfderiv
    (I := I) X x₀ φ f hpair heq

omit [CompleteSpace 𝕜] in
private theorem fderivWithin_localTensor0S_eval_modelSlots_center_eq_mvfderiv {s : ℕ}
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (β : (x : M) -> TensorField.Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) s x)
    (V : Fin s -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => β p (fun a : Fin s => V a p)) x₀) :
    fderivWithin 𝕜
        (fun y : E =>
          tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
            (M := M) s x₀ β y
            (fun a : Fin s =>
              tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a) y))
        (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) =
      mvfderiv (I := I) (fun p : M => β p (fun a : Fin s => V a p))
        x₀ (X x₀) := by
  let φ : E -> 𝕜 :=
    fun y : E =>
      tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) s x₀ β y
        (fun a : Fin s =>
          tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a) y)
  let f : M -> 𝕜 := fun p : M => β p (fun a : Fin s => V a p)
  have heq :
      φ =ᶠ[𝓝[Set.range I] (extChartAt I x₀ x₀)]
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
    have hleft : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
      (extChartAt I x₀).map_target hy
    have hbase :
        (extChartAt I x₀).symm y ∈
          (trivializationAt E (TangentSpace I : M -> Type _) x₀).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hleft
    simp only [φ, f, writtenInExtChartAt, Function.comp_apply, ext_chart_model_space_apply]
    rw [tensor0SModelInChart_apply]
    congr
    funext a
    unfold tangentFieldModelInChart
    exact (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL_continuousLinearMapAt
      (R := 𝕜) hbase (V a ((extChartAt I x₀).symm y))
  exact fderivWithin_chart_scalar_eq_mvfderiv
    (I := I) X x₀ φ f hpair heq

omit [CompleteSpace 𝕜] in
private theorem fderivWithin_tensorRS_eval_modelSlots_center_eq_mvfderiv {r s : ℕ}
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (T : TensorField.Coordinates.Field.TensorRSField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r s)
    (β : (x : M) -> TensorField.Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (V : Fin s -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => (T p (β p)) (fun a : Fin s => V a p)) x₀) :
    fderivWithin 𝕜
        (fun y : E =>
          (tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
              (M := M) r s x₀ (fun x => T x) y
            (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
              (M := M) r x₀ β y))
            (fun a : Fin s =>
              tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a) y))
        (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) =
      mvfderiv (I := I) (fun p : M => (T p (β p)) (fun a : Fin s => V a p))
        x₀ (X x₀) := by
  let := TensorField.tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
  let : NormedSpace 𝕜 (TensorField.Tensor0SModel r 𝕜 E) := inferInstance
  let φ : E -> 𝕜 :=
    fun y : E =>
      (tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
          (M := M) r s x₀ (fun x => T x) y
        (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
          (M := M) r x₀ β y))
        (fun a : Fin s =>
          tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a) y)
  let f : M -> 𝕜 := fun p : M => (T p (β p)) (fun a : Fin s => V a p)
  have heq :
      φ =ᶠ[𝓝[Set.range I] (extChartAt I x₀ x₀)]
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
    have hleft : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
      (extChartAt I x₀).map_target hy
    have hbase :
        (extChartAt I x₀).symm y ∈
          (trivializationAt E (TangentSpace I : M -> Type _) x₀).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hleft
    simp only [φ, f, writtenInExtChartAt, Function.comp_apply, ext_chart_model_space_apply]
    unfold tensorRSModelInChart tensorRSModelAt
    rw [TensorField.TensorRSSpace.trivializationAt_apply]
    · congr 2
      · unfold tensor0SModelInChart tensor0SModelAt
        let eβ := trivializationAt (TensorField.Tensor0SModel r 𝕜 E)
          (fun x => TensorField.Tensor0SSpace r I x) x₀
        let p := (extChartAt I x₀).symm y
        have hbaseβ : p ∈ eβ.baseSet := hbase
        change eβ.symmL 𝕜 p ((eβ ⟨p, β p⟩).2) = β p
        have hcoord : (eβ ⟨p, β p⟩).2 = eβ.continuousLinearMapAt 𝕜 p (β p) := by
          rw [Bundle.Trivialization.continuousLinearMapAt_apply]
          rw [eβ.coe_linearMapAt_of_mem (R := 𝕜) hbaseβ]
        rw [hcoord]
        exact eβ.symmL_continuousLinearMapAt (R := 𝕜) hbaseβ (β p)
      · funext a
        unfold tangentFieldModelInChart
        exact (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL_continuousLinearMapAt
          (R := 𝕜) hbase (V a ((extChartAt I x₀).symm y))
    · exact hbase
  exact fderivWithin_chart_scalar_eq_mvfderiv
    (I := I) X x₀ φ f hpair heq

noncomputable def localCovariantDerivTensor0SAt (r : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (β : (x : M) -> TensorField.Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (x₀ : M) : TensorField.Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r x₀ := by
  letI := TensorField.tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
  exact (trivializationAt (TensorField.Tensor0SModel r 𝕜 E)
      (fun x => TensorField.Tensor0SSpace r I x) x₀).symm x₀
    (covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
      (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
      (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
      (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) r x₀ β)
      (Set.range I) (extChartAt I x₀ x₀))

theorem localCovariantDerivTensor0SAt_eval_moving {r : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (β : (x : M) -> TensorField.Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (V : Fin r -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => β p (fun a : Fin r => V a p)) x₀)
    (hβmodel : DifferentiableWithinAt 𝕜
      (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) r x₀ β)
      (Set.range I) (extChartAt I x₀ x₀))
    (hV : ∀ a : Fin r, MDiffAt (T% (V a)) x₀)
    (hVmodel : ∀ a : Fin r,
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a))
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ a : Fin r, ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
              (extChartAt I x₀ p))) x₀) :
    (localCovariantDerivTensor0SAt
      (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)
      (fun a : Fin r => V a x₀) =
      mvfderiv (I := I) (fun p : M => β p (fun a : Fin r => V a p))
        x₀ (X x₀) -
        ∑ a : Fin r,
          β x₀
            (Function.update (fun b : Fin r => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
  have hcenter : ∀ (V : (x : M) -> TangentSpace I x),
      (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) = V x₀ := by
    intro V
    let e := trivializationAt E (TangentSpace I : M -> Type _) x₀
    unfold tangentFieldModelInChart
    change e.symmL 𝕜 x₀
      (e.continuousLinearMapAt 𝕜 ((extChartAt I x₀).symm (extChartAt I x₀ x₀))
        (V ((extChartAt I x₀).symm (extChartAt I x₀ x₀)))) = V x₀
    rw [extChartAt_to_inv]
    exact e.symmL_continuousLinearMapAt
      (R := 𝕜) (FiberBundle.mem_baseSet_trivializationAt' x₀) (V x₀)
  let := TensorField.tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
  classical
  let y₀ : E := extChartAt I x₀ x₀
  let Xmodel : E :=
    vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x) y₀
  let βm : E -> TensorField.Tensor0SModel (𝕜 := 𝕜) (E := E) r :=
    tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x₀ β
  let Vm : Fin r -> E -> E :=
    fun a => tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
  let Γ : E →L[𝕜] E :=
    connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ y₀
  let slots : Fin r -> E := fun a => Vm a y₀
  have hprod :=
    TensorNabla.Model.fderivWithin_tensor0SModel_eval_slots
      (𝕜 := 𝕜) (E := E) (s := r) βm Vm (Set.range I) y₀ Xmodel
      hβmodel hVmodel
      (I.uniqueDiffOn y₀
        (extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)))
  have hpair_deriv :
      fderivWithin 𝕜 (fun y : E => βm y (fun a : Fin r => Vm a y))
          (Set.range I) y₀ Xmodel =
        mvfderiv (I := I) (fun p : M => β p (fun a : Fin r => V a p))
          x₀ (X x₀) := by
    simpa [βm, Vm, Xmodel, y₀] using
      fderivWithin_localTensor0S_eval_modelSlots_center_eq_mvfderiv
        (I := I) X β V x₀ hpair
  have hcov_model : ∀ a : Fin r,
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
          (fun p : M => (cov (V a) p) (X p)) y₀ =
        fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (slots a) := by
    intro a
    simpa [Vm, Xmodel, Γ, slots, y₀] using
      covariantDerivative_modelInChart_center_eq_fderiv_plus_connection
        (I := I) cov X (V a) x₀ (hV a) (hVmodel a) (hcoord a)
  have hslots_center :
      (fun a : Fin r =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
          (slots a)) =
        fun a : Fin r => V a x₀ := by
    funext a
    simpa [slots, Vm, y₀] using
      hcenter (V a)
  have hleft_model :
      (localCovariantDerivTensor0SAt
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)
        (fun a : Fin r => V a x₀) =
      (covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
        (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
        βm (Set.range I) y₀) slots := by
    let eβ := trivializationAt (TensorField.Tensor0SModel r 𝕜 E)
      (fun x => TensorField.Tensor0SSpace r I x) x₀
    let Mβ : TensorField.Tensor0SModel r 𝕜 E :=
      covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
        (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
        βm (Set.range I) y₀
    have hcoordEval :
        ((eβ ⟨x₀, localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀⟩).2)
            slots =
          (localCovariantDerivTensor0SAt
            (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)
            (fun a : Fin r => V a x₀) := by
      have h := TensorField.Tensor0SSpace.trivializationAt_apply
        (𝕜 := 𝕜) (I := I) (x₀ := x₀) (x := x₀) r
        (localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)
        slots
      rw [hslots_center] at h
      exact h
    have hmodel :
        (eβ ⟨x₀, localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀⟩).2 =
          Mβ := by
      unfold localCovariantDerivTensor0SAt
      change (eβ ⟨x₀, eβ.symm x₀ Mβ⟩).2 = Mβ
      rw [eβ.apply_mk_symm
        (mem_baseSet_trivializationAt (TensorField.Tensor0SModel r 𝕜 E)
          (fun x => TensorField.Tensor0SSpace r I x) x₀)]
    calc
      (localCovariantDerivTensor0SAt
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)
        (fun a : Fin r => V a x₀)
          = ((eβ ⟨x₀, localCovariantDerivTensor0SAt
              (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀⟩).2)
              slots := hcoordEval.symm
      _ = Mβ slots := by rw [hmodel]
  have hcorr_sum :
      ∑ a : Fin r,
        βm y₀
          (Function.update slots a
            (fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (slots a))) =
      ∑ a : Fin r,
        β x₀
          (Function.update (fun b : Fin r => V b x₀) a
            ((cov (V a) x₀) (X x₀))) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hcov_model a]
    exact tensor0SModelInChart_apply_update_modelSlot_center
      (I := I) β V (fun p : M => (cov (V a) p) (X p)) x₀ a
  calc
    (localCovariantDerivTensor0SAt
      (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)
      (fun a : Fin r => V a x₀)
        =
      (covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
        (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
        βm (Set.range I) y₀) slots := hleft_model
    _ =
      fderivWithin 𝕜 βm (Set.range I) y₀ Xmodel slots -
        ∑ a : Fin r, βm y₀ (Function.update slots a (Γ (slots a))) := by
          simp [TensorNabla.Model.covariantDeriv_tensor0SModelWithin_apply_slots, βm, Xmodel, Γ, slots, y₀]
    _ =
      mvfderiv (I := I) (fun p : M => β p (fun a : Fin r => V a p))
          x₀ (X x₀) -
        ∑ a : Fin r,
          βm y₀
            (Function.update slots a
              (fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (slots a))) := by
          rw [← hpair_deriv]
          rw [hprod]
          simp_rw [(βm y₀).map_update_add]
          rw [Finset.sum_add_distrib]
          abel
    _ =
      mvfderiv (I := I) (fun p : M => β p (fun a : Fin r => V a p))
          x₀ (X x₀) -
        ∑ a : Fin r,
          β x₀
            (Function.update (fun b : Fin r => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
          rw [hcorr_sum]

omit [CompleteSpace 𝕜] in
private theorem tensorRSModelInChart_apply_modelSlots_center {r s : ℕ}
    (A : (x : M) -> TensorField.TensorRSSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r s x)
    (βm : TensorField.Tensor0SModel r 𝕜 E) (slots : Fin s -> E) (x₀ : M) :
    letI := TensorField.tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
    (tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s x₀ A (extChartAt I x₀ x₀) βm) slots =
      (A x₀
        ((trivializationAt (TensorField.Tensor0SModel r 𝕜 E)
          (fun x => TensorField.Tensor0SSpace r I x) x₀).symmL 𝕜 x₀ βm))
        (fun a : Fin s =>
          (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
            (slots a)) := by
  let := TensorField.tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
  rw [tensorRSModelInChart, extChartAt_to_inv]
  exact TensorField.TensorRSSpace.trivializationAt_apply
    (𝕜 := 𝕜) (I := I) (x₀ := x₀) (x := x₀) r s
    (FiberBundle.mem_baseSet_trivializationAt' x₀) (A x₀) βm slots

omit [CompleteSpace 𝕜] in
private theorem tensorRSModelInChart_apply_update_modelOutputSlot_center {r s : ℕ}
    (A : (x : M) -> TensorField.TensorRSSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r s x)
    (β : (x : M) -> TensorField.Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (V : Fin s -> (x : M) -> TangentSpace I x)
    (W : (x : M) -> TangentSpace I x) (x₀ : M) (a : Fin s) :
    (tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s x₀ A (extChartAt I x₀ x₀)
        (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
          (M := M) r x₀ β (extChartAt I x₀ x₀)))
        (Function.update
          (fun b : Fin s =>
            tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V b)
              (extChartAt I x₀ x₀))
          a
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ W
            (extChartAt I x₀ x₀))) =
      (A x₀ (β x₀)) (Function.update (fun b : Fin s => V b x₀) a (W x₀)) := by
  have hcenter : ∀ (V : (x : M) -> TangentSpace I x),
      (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) = V x₀ := by
    intro V
    let e := trivializationAt E (TangentSpace I : M -> Type _) x₀
    unfold tangentFieldModelInChart
    change e.symmL 𝕜 x₀
      (e.continuousLinearMapAt 𝕜 ((extChartAt I x₀).symm (extChartAt I x₀ x₀))
        (V ((extChartAt I x₀).symm (extChartAt I x₀ x₀)))) = V x₀
    rw [extChartAt_to_inv]
    exact e.symmL_continuousLinearMapAt
      (R := 𝕜) (FiberBundle.mem_baseSet_trivializationAt' x₀) (V x₀)
  let := TensorField.tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
  rw [tensorRSModelInChart_apply_modelSlots_center]
  have hβ :
      (trivializationAt (TensorField.Tensor0SModel r 𝕜 E)
        (fun x => TensorField.Tensor0SSpace r I x) x₀).symmL 𝕜 x₀
          (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
            (M := M) r x₀ β (extChartAt I x₀ x₀)) =
        β x₀ := by
    unfold tensor0SModelInChart tensor0SModelAt
    rw [extChartAt_to_inv]
    let eβ := trivializationAt (TensorField.Tensor0SModel r 𝕜 E)
      (fun x => TensorField.Tensor0SSpace r I x) x₀
    change eβ.symmL 𝕜 x₀ ((eβ ⟨x₀, β x₀⟩).2) = β x₀
    have hcoord : (eβ ⟨x₀, β x₀⟩).2 = eβ.continuousLinearMapAt 𝕜 x₀ (β x₀) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply]
      rw [eβ.coe_linearMapAt_of_mem (R := 𝕜)
        (FiberBundle.mem_baseSet_trivializationAt' x₀)]
    rw [hcoord]
    exact eβ.symmL_continuousLinearMapAt (R := 𝕜)
      (FiberBundle.mem_baseSet_trivializationAt' x₀) (β x₀)
  have hslots :
      (fun b : Fin s =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
          ((Function.update
            (fun b : Fin s =>
              tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V b)
                (extChartAt I x₀ x₀))
            a
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ W
              (extChartAt I x₀ x₀))) b)) =
        Function.update (fun b : Fin s => V b x₀) a (W x₀) := by
    funext b
    by_cases hb : b = a
    · subst hb
      simp only [Function.update_self]
      exact hcenter W
    · simp only [Function.update_of_ne hb]
      exact hcenter (V b)
  rw [hβ, hslots]

theorem localCovDeriv0S_sub {r : ℕ}
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (β : (x : M) -> TensorField.Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (V : Fin r -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => β p (fun a : Fin r => V a p)) x₀)
    (hβmodel : DifferentiableWithinAt 𝕜
      (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) r x₀ β)
      (Set.range I) (extChartAt I x₀ x₀))
    (hV : ∀ a : Fin r, MDiffAt (T% (V a)) x₀)
    (hVmodel : ∀ a : Fin r,
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a))
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ a : Fin r, ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
              (extChartAt I x₀ p))) x₀) :
    (localCovariantDerivTensor0SAt
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀
        (fun a : Fin r => V a x₀) -
      localCovariantDerivTensor0SAt
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov' X β x₀
        (fun a : Fin r => V a x₀)) =
      -∑ a : Fin r,
        β x₀
          (Function.update (fun b : Fin r => V b x₀) a
            (((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀))) := by
  classical
  let slots : Fin r -> TangentSpace I x₀ := fun a => V a x₀
  have hcov := localCovariantDerivTensor0SAt_eval_moving
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    cov X β V x₀ hpair hβmodel hV hVmodel hcoord
  have hcov' := localCovariantDerivTensor0SAt_eval_moving
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    cov' X β V x₀ hpair hβmodel hV hVmodel hcoord
  have hdiff (a : Fin r) :
      β x₀
          (Function.update slots a ((cov (V a) x₀) (X x₀))) -
        β x₀
          (Function.update slots a ((cov' (V a) x₀) (X x₀))) =
        β x₀
          (Function.update slots a
            (((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀))) := by
    have hconn :
        ((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀) =
          ((cov (V a) x₀) (X x₀)) - ((cov' (V a) x₀) (X x₀)) := by
      have h :=
        IsCovariantDerivativeOn.difference_apply
          (hcov := cov.isCovariantDerivativeOnUniv)
          (hcov' := cov'.isCovariantDerivativeOnUniv)
          (σ := V a) (x := x₀) (hx := by trivial) (hV a)
      exact congrArg (fun L : TangentSpace I x₀ →L[𝕜] TangentSpace I x₀ => L (X x₀)) h
    rw [hconn]
    exact ((β x₀).map_update_sub slots a
      ((cov (V a) x₀) (X x₀))
      ((cov' (V a) x₀) (X x₀))).symm
  let D : 𝕜 :=
    mvfderiv (I := I) (fun p : M => β p (fun a : Fin r => V a p))
      x₀ (X x₀)
  let Scov : 𝕜 :=
    ∑ a : Fin r, β x₀ (Function.update slots a ((cov (V a) x₀) (X x₀)))
  let Scov' : 𝕜 :=
    ∑ a : Fin r, β x₀ (Function.update slots a ((cov' (V a) x₀) (X x₀)))
  let Sdiff : 𝕜 :=
    ∑ a : Fin r,
      β x₀
        (Function.update slots a
          (((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀)))
  have hsum : Scov - Scov' = Sdiff := by
    dsimp [Scov, Scov', Sdiff]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact hdiff a
  change
      ((localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀) slots -
        (localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov' X β x₀) slots) =
        -Sdiff
  rw [hcov, hcov']
  change (D - Scov) - (D - Scov') = -Sdiff
  rw [← hsum]
  abel

theorem nablaRSFun_eval_moving {r s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (T : TensorField.Coordinates.Field.TensorRSField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r s)
    (β : (x : M) -> TensorField.Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (V : Fin s -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => (T p (β p)) (fun a : Fin s => V a p)) x₀)
    (hβmodel : DifferentiableWithinAt 𝕜
      (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) r x₀ β)
      (Set.range I) (extChartAt I x₀ x₀))
    (hV : ∀ a : Fin s, MDiffAt (T% (V a)) x₀)
    (hVmodel : ∀ a : Fin s,
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a))
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ a : Fin s, ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
              (extChartAt I x₀ p))) x₀) :
    (nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      r s cov X T x₀) (β x₀) (fun a : Fin s => V a x₀) =
      mvfderiv (I := I) (fun p : M => (T p (β p)) (fun a : Fin s => V a p))
        x₀ (X x₀) -
        (T x₀ (localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀))
          (fun a : Fin s => V a x₀) -
        ∑ a : Fin s,
          (T x₀ (β x₀))
            (Function.update (fun b : Fin s => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
  have hcenter : ∀ (V : (x : M) -> TangentSpace I x),
      (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) = V x₀ := by
    intro V
    let e := trivializationAt E (TangentSpace I : M -> Type _) x₀
    unfold tangentFieldModelInChart
    change e.symmL 𝕜 x₀
      (e.continuousLinearMapAt 𝕜 ((extChartAt I x₀).symm (extChartAt I x₀ x₀))
        (V ((extChartAt I x₀).symm (extChartAt I x₀ x₀)))) = V x₀
    rw [extChartAt_to_inv]
    exact e.symmL_continuousLinearMapAt
      (R := 𝕜) (FiberBundle.mem_baseSet_trivializationAt' x₀) (V x₀)
  let := TensorField.tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
  classical
  let y₀ : E := extChartAt I x₀ x₀
  let Xmodel : E :=
    vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x) y₀
  let Tm : E -> TensorField.TensorRSModel r s 𝕜 E :=
    tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r s x₀ (fun x => T x)
  let βm : E -> TensorField.Tensor0SModel r 𝕜 E :=
    tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x₀ β
  let Vm : Fin s -> E -> E :=
    fun a => tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
  let Γ : E →L[𝕜] E :=
    connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ y₀
  let slots : Fin s -> E := fun a => Vm a y₀
  have hTdiff : DifferentiableWithinAt 𝕜 Tm (Set.range I) y₀ := by
    have hcd := (T.contMDiff x₀)
    rw [contMDiffAt_section_iff] at hcd
    have hsymm :
        ContMDiffWithinAt 𝓘(𝕜, E) I (∞ : WithTop ℕ∞)
          (extChartAt I x₀).symm (Set.range I) y₀ := by
      simpa [y₀] using
        contMDiffWithinAt_extChartAt_symm_range_self
          (I := I) (n := (∞ : WithTop ℕ∞)) x₀
    have hmodel_center :
        ContMDiffAt I 𝓘(𝕜, TensorField.TensorRSModel r s 𝕜 E) (∞ : WithTop ℕ∞)
          (fun x : M => tensorRSModelAt (𝕜 := 𝕜) (E := E) (H := H)
            (I := I) (M := M) r s x₀ x (T x))
          ((extChartAt I x₀).symm y₀) := by
      simpa [tensorRSModelAt, y₀, extChartAt_to_inv] using hcd
    have hcomp := ContMDiffAt.comp_contMDiffWithinAt
      (I := 𝓘(𝕜, E)) (I' := I)
      (I'' := 𝓘(𝕜, TensorField.TensorRSModel r s 𝕜 E))
      (x := y₀) hmodel_center hsymm
    have hdiff := hcomp.contDiffWithinAt.differentiableWithinAt (by simp)
    let hdiff' : DifferentiableWithinAt 𝕜 Tm (Set.range I) y₀ := hdiff
    exact hdiff'
  have hprod := TensorNabla.Model.covariantDeriv_tensorRSModelWithin_eval_derivation
    (𝕜 := 𝕜) (E := E) (r := r) (s := s)
    Tm βm Vm
    (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
    (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
    (Set.range I) y₀ hTdiff hβmodel hVmodel
    (I.uniqueDiffOn y₀
      (extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)))
  have hpair_deriv :
      fderivWithin 𝕜 (fun y : E => (Tm y (βm y)) (fun a : Fin s => Vm a y))
          (Set.range I) y₀ Xmodel =
        mvfderiv (I := I) (fun p : M => (T p (β p)) (fun a : Fin s => V a p))
          x₀ (X x₀) := by
    simpa [Tm, βm, Vm, Xmodel, y₀] using
      fderivWithin_tensorRS_eval_modelSlots_center_eq_mvfderiv
        (I := I) X T β V x₀ hpair
  have hcov_model : ∀ a : Fin s,
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
          (fun p : M => (cov (V a) p) (X p)) y₀ =
        fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (slots a) := by
    intro a
    simpa [Vm, Xmodel, Γ, slots, y₀] using
      covariantDerivative_modelInChart_center_eq_fderiv_plus_connection
        (I := I) cov X (V a) x₀ (hV a) (hVmodel a) (hcoord a)
  have hslots_center :
      (fun a : Fin s =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
          (slots a)) =
        fun a : Fin s => V a x₀ := by
    funext a
    simpa [slots, Vm, y₀] using
      hcenter (V a)
  have hleft_model :
      (nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s cov X T x₀) (β x₀) (fun a : Fin s => V a x₀) =
        (covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E) r s
          (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
          (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
          Tm (Set.range I) y₀ (βm y₀)) slots := by
    have hβcenter :
        (trivializationAt (TensorField.Tensor0SModel r 𝕜 E)
          (fun x => TensorField.Tensor0SSpace r I x) x₀).symmL 𝕜 x₀ (βm y₀) =
          β x₀ := by
      unfold βm tensor0SModelInChart tensor0SModelAt
      rw [extChartAt_to_inv]
      let eβ := trivializationAt (TensorField.Tensor0SModel r 𝕜 E)
        (fun x => TensorField.Tensor0SSpace r I x) x₀
      change eβ.symmL 𝕜 x₀ ((eβ ⟨x₀, β x₀⟩).2) = β x₀
      have hcoord : (eβ ⟨x₀, β x₀⟩).2 = eβ.continuousLinearMapAt 𝕜 x₀ (β x₀) := by
        rw [Bundle.Trivialization.continuousLinearMapAt_apply]
        rw [eβ.coe_linearMapAt_of_mem (R := 𝕜)
          (FiberBundle.mem_baseSet_trivializationAt' x₀)]
      rw [hcoord]
      exact eβ.symmL_continuousLinearMapAt (R := 𝕜)
        (FiberBundle.mem_baseSet_trivializationAt' x₀) (β x₀)
    let F : (p : M) -> TensorField.TensorRSSpace (𝕜 := 𝕜) (E := E) (H := H)
        (I := I) (M := M) r s p := fun p =>
      nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s cov X T p
    have hmodel :
        tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
            r s x₀ F y₀ =
          covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E) r s
            (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
            (connectionEndomorphismInChart
              (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
            Tm (Set.range I) y₀ := by
      unfold tensorRSModelInChart
      dsimp only [y₀]
      rw [extChartAt_to_inv]
      dsimp only [F]
      unfold nablaRSFun TensorNabla.mcovariantDerivTensorRSFromConnection
        TensorNabla.mcovariantDerivTensorRSWithinFromConnection
      rw [RawDefs.modelAt_mcovariantDeriv]
      simp only [Tm, Set.preimage_univ, Set.univ_inter]
      rfl
    calc
      (nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s cov X T x₀) (β x₀) (fun a : Fin s => V a x₀) =
          (tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H)
            (I := I) (M := M) r s x₀ F y₀ (βm y₀)) slots := by
            rw [tensorRSModelInChart_apply_modelSlots_center,
              hβcenter, hslots_center]
      _ = (covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E) r s
          (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
          (connectionEndomorphismInChart
            (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
          Tm (Set.range I) y₀ (βm y₀)) slots := by rw [hmodel]
  have hinput :
      (Tm y₀
        (covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
          (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
          (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
          βm (Set.range I) y₀)) slots =
        (T x₀ (localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀))
          (fun a : Fin s => V a x₀) := by
    have h := tensorRSModelInChart_apply_modelSlots_center
      (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (r := r) (s := s) (A := fun x => T x)
      (βm := covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
        (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
        βm (Set.range I) y₀)
      (slots := slots) x₀
    rw [hslots_center] at h
    rw [Trivialization.symmL_apply _
      (FiberBundle.mem_baseSet_trivializationAt' x₀)] at h
    simpa [Tm, βm, localCovariantDerivTensor0SAt, Xmodel, Γ, y₀] using h
  have houtput_sum :
      (∑ a : Fin s,
        (Tm y₀ (βm y₀))
          (Function.update (fun b : Fin s => Vm b y₀) a
            (fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (Vm a y₀)))) =
        ∑ a : Fin s,
          (T x₀ (β x₀))
            (Function.update (fun b : Fin s => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hcov_model a]
    simpa [Tm, βm, Vm, slots, y₀] using
      tensorRSModelInChart_apply_update_modelOutputSlot_center
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        (r := r) (s := s) (A := fun x => T x) (β := β)
        (V := V) (W := fun p : M => (cov (V a) p) (X p)) x₀ a
  calc
    (nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      r s cov X T x₀) (β x₀) (fun a : Fin s => V a x₀)
        =
      (covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E) r s
          (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
          (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
          Tm (Set.range I) y₀ (βm y₀)) slots := hleft_model
    _ =
      fderivWithin 𝕜 (fun y : E => (Tm y (βm y)) (fun a : Fin s => Vm a y))
          (Set.range I) y₀ Xmodel -
        (Tm y₀
          (covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
            (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
            (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
            βm (Set.range I) y₀))
          (fun a : Fin s => Vm a y₀) -
        ∑ a : Fin s,
          (Tm y₀ (βm y₀))
            (Function.update
              (fun b : Fin s => Vm b y₀)
              a
              (fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (Vm a y₀))) := by
          simpa [Xmodel, Γ, slots] using hprod
    _ =
      mvfderiv (I := I) (fun p : M => (T p (β p)) (fun a : Fin s => V a p))
          x₀ (X x₀) -
        (T x₀ (localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀))
          (fun a : Fin s => V a x₀) -
        ∑ a : Fin s,
          (T x₀ (β x₀))
            (Function.update (fun b : Fin s => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
          rw [hpair_deriv, hinput, houtput_sum]

theorem nablaRSFun_connection_difference_apply {r s : ℕ}
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (T : TensorField.Coordinates.Field.TensorRSField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r s)
    (β : (x : M) -> TensorField.Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (V : Fin s -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => (T p (β p)) (fun a : Fin s => V a p)) x₀)
    (hβmodel : DifferentiableWithinAt 𝕜
      (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) r x₀ β)
      (Set.range I) (extChartAt I x₀ x₀))
    (hV : ∀ a : Fin s, MDiffAt (T% (V a)) x₀)
    (hVmodel : ∀ a : Fin s,
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a))
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ a : Fin s, ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
              (extChartAt I x₀ p))) x₀) :
    (nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s cov X T x₀ (β x₀) (fun a : Fin s => V a x₀) -
      nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s cov' X T x₀ (β x₀) (fun a : Fin s => V a x₀)) =
      -(((T x₀
          (localCovariantDerivTensor0SAt
            (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀))
          (fun a : Fin s => V a x₀)) -
        ((T x₀
          (localCovariantDerivTensor0SAt
            (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov' X β x₀))
          (fun a : Fin s => V a x₀))) -
      ∑ a : Fin s,
        (T x₀ (β x₀))
          (Function.update (fun b : Fin s => V b x₀) a
            (((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀))) := by
  classical
  let slots : Fin s -> TangentSpace I x₀ := fun a => V a x₀
  have hcov := nablaRSFun_eval_moving
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    cov X T β V x₀ hpair hβmodel hV hVmodel hcoord
  have hcov' := nablaRSFun_eval_moving
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    cov' X T β V x₀ hpair hβmodel hV hVmodel hcoord
  have hdiff (a : Fin s) :
      (T x₀ (β x₀))
          (Function.update slots a ((cov (V a) x₀) (X x₀))) -
        (T x₀ (β x₀))
          (Function.update slots a ((cov' (V a) x₀) (X x₀))) =
        (T x₀ (β x₀))
          (Function.update slots a
            (((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀))) := by
    have hconn :
        ((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀) =
          ((cov (V a) x₀) (X x₀)) - ((cov' (V a) x₀) (X x₀)) := by
      have h :=
        IsCovariantDerivativeOn.difference_apply
          (hcov := cov.isCovariantDerivativeOnUniv)
          (hcov' := cov'.isCovariantDerivativeOnUniv)
          (σ := V a) (x := x₀) (hx := by trivial) (hV a)
      exact congrArg (fun L : TangentSpace I x₀ →L[𝕜] TangentSpace I x₀ => L (X x₀)) h
    rw [hconn]
    exact ((T x₀ (β x₀)).map_update_sub slots a
      ((cov (V a) x₀) (X x₀))
      ((cov' (V a) x₀) (X x₀))).symm
  let D : 𝕜 :=
    mvfderiv (I := I) (fun p : M => (T p (β p)) (fun a : Fin s => V a p))
      x₀ (X x₀)
  let Lcov : 𝕜 :=
    (T x₀
      (localCovariantDerivTensor0SAt
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)) slots
  let Lcov' : 𝕜 :=
    (T x₀
      (localCovariantDerivTensor0SAt
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov' X β x₀)) slots
  let Scov : 𝕜 :=
    ∑ a : Fin s, (T x₀ (β x₀))
      (Function.update slots a ((cov (V a) x₀) (X x₀)))
  let Scov' : 𝕜 :=
    ∑ a : Fin s, (T x₀ (β x₀))
      (Function.update slots a ((cov' (V a) x₀) (X x₀)))
  let Sdiff : 𝕜 :=
    ∑ a : Fin s,
      (T x₀ (β x₀))
        (Function.update slots a
          (((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀)))
  have hsum : Scov - Scov' = Sdiff := by
    dsimp [Scov, Scov', Sdiff]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact hdiff a
  rw [hcov, hcov']
  change (D - Lcov - Scov) - (D - Lcov' - Scov') = -(Lcov - Lcov') - Sdiff
  rw [← hsum]
  abel

private theorem localCovariantDerivTensor0SAt_eq_nabla0SFun {r : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (α : TensorField.Coordinates.Field.Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r)
    (x₀ : M) :
    localCovariantDerivTensor0SAt
      (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X
      (fun x => α x) x₀ =
      nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X α x₀ := by
  simp only [localCovariantDerivTensor0SAt, nabla0SFun,
    TensorNabla.mcovariantDerivTensor0SFromConnection,
    TensorNabla.mcovariantDerivTensor0SWithinFromConnection,
    TensorNabla.mcovariantDerivTensor0SWithin,
    Set.preimage_univ, Set.univ_inter]
  rfl

theorem nabla0SFun_eval_coordFrame_moving {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : Fin s -> (x : M) -> TangentSpace I x)
    (α : TensorField.Coordinates.Field.Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => α p (fun a : Fin s => V a p)) x₀)
    (hV : ∀ a : Fin s, MDiffAt (T% (V a)) x₀)
    (hVmodel : ∀ a : Fin s,
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a))
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ a : Fin s, ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
              (extChartAt I x₀ p))) x₀) :
    (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      s cov X α x₀) (fun a : Fin s => V a x₀) =
      mvfderiv (I := I) (fun p : M => α p (fun a : Fin s => V a p))
        x₀ (X x₀) -
        ∑ a : Fin s,
          α x₀
            (Function.update (fun b : Fin s => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
  have hβmodel : DifferentiableWithinAt 𝕜
      (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) s x₀ (fun x => α x))
      (Set.range I) (extChartAt I x₀ x₀) := by
    have hcd := tensor0SModelInChart_contMDiffWithinAt
      (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s x₀ α
    simpa only [Set.preimage_univ, Set.univ_inter] using
      hcd.contDiffWithinAt.differentiableWithinAt (by simp)
  rw [← localCovariantDerivTensor0SAt_eq_nabla0SFun
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    (r := s) cov X α x₀]
  exact localCovariantDerivTensor0SAt_eval_moving
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    (r := s) cov X (fun x => α x) V x₀ hpair hβmodel hV hVmodel hcoord


end DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity
