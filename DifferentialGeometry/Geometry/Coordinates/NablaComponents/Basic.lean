module

public import DifferentialGeometry.Geometry.Coordinates.Connection.Coefficients

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Coordinates.NablaComponents

open _root_.Bundle Set DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Connection.TensorNabla
open scoped BigOperators Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]

def coordDeriv0SAt {s : ℕ}
    (X : (x : M) -> TangentSpace I x) (x₀ : M)
    (α : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) s x)
    (slots : Fin s -> CoordinateIdx (𝕜 := 𝕜) E) : 𝕜 :=
  mvfderiv (I := I)
    (fun y : M => α y (fun a => coordinateFrameAt (I := I) x₀ (slots a) y))
    x₀ (X x₀)

def modelDeriv0SAt {s : ℕ}
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x₀ : M)
    (α : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) s x)
    (slots : Fin s -> CoordinateIdx (𝕜 := 𝕜) E) : 𝕜 :=
  let X' : E → E := fun z =>
    tangentSpaceModelContinuousLinearEquiv z
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
        (fun x => X x) (Set.range I) z)
  let α' : E -> ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E) 𝕜 :=
    fun y => tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H)
      (I := I) (M := M) s x₀ α y
  fderivWithin 𝕜 α'
    (((extChartAt I x₀).symm ⁻¹' Set.univ) ∩ Set.range I)
    (extChartAt I x₀ x₀) (X' (extChartAt I x₀ x₀))
    (fun a => (Module.finBasis 𝕜 E) (slots a))

def ModelDerivEqCoordDeriv0SAt {s : ℕ}
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x₀ : M)
    (α : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) s x) : Prop :=
  forall slots : Fin s -> CoordinateIdx (𝕜 := 𝕜) E,
    modelDeriv0SAt (I := I) X x₀ α slots =
      coordDeriv0SAt (I := I) (fun x => X x) x₀ α slots

omit [IsManifold I 2 M] in
omit [CompleteSpace 𝕜] in
theorem tensor0SModelAt_coordComponent0SAt {s : ℕ} (x₀ : M)
    (A : Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) s x₀)
    (slots : Fin s -> CoordinateIdx (𝕜 := 𝕜) E) :
    tensor0SModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        s x₀ x₀ A (fun a => (Module.finBasis 𝕜 E) (slots a)) =
      coordComponent0SAt (I := I) A slots := by
  rw [coordComponent0SAt_apply]
  rw [coordinateFrameAt_toBasis_eq_finBasis (I := I) x₀]
  change
    (((trivializationAt E (TangentSpace I : M -> Type _) x₀).continuousMultilinearMap
        𝕜 s) ⟨x₀, A⟩).2 (fun a => (Module.finBasis 𝕜 E) (slots a)) =
      A (fun a => (Module.finBasis 𝕜 E) (slots a))
  rw [Bundle.Trivialization.continuousMultilinearMap_apply]
  change
    A (fun a =>
      (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
        ((Module.finBasis 𝕜 E) (slots a))) =
      A (fun a => (Module.finBasis 𝕜 E) (slots a))
  congr 1
  funext a
  have hx_source : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  rw [TangentBundle.symmL_trivializationAt (I := I) (𝕜 := 𝕜) hx_source]
  rw [mfderivWithin_range_extChartAt_symm]
  rfl

omit [IsManifold I 2 M] in
omit [CompleteSpace 𝕜] in
private theorem model_component_eq_coord_component_comp_eventually {s : ℕ}
    (x₀ : M)
    (α : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) s x)
    (slots : Fin s -> CoordinateIdx (𝕜 := 𝕜) E) :
    (fun y : E =>
        tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
          s x₀ α y (fun a => (Module.finBasis 𝕜 E) (slots a))) =ᶠ[
      𝓝[Set.range I] (extChartAt I x₀ x₀)]
    (fun y : E =>
        α ((extChartAt I x₀).symm y)
          (fun a => coordinateFrameAt (I := I) x₀ (slots a)
            ((extChartAt I x₀).symm y))) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
  unfold tensor0SModelInChart tensor0SModelAt
  change
    (((trivializationAt E (TangentSpace I : M -> Type _) x₀).continuousMultilinearMap
        𝕜 s) ⟨(extChartAt I x₀).symm y, α ((extChartAt I x₀).symm y)⟩).2
        (fun a => (Module.finBasis 𝕜 E) (slots a)) =
      α ((extChartAt I x₀).symm y)
        (fun a => coordinateFrameAt (I := I) x₀ (slots a) ((extChartAt I x₀).symm y))
  rw [Bundle.Trivialization.continuousMultilinearMap_apply]
  change
    α ((extChartAt I x₀).symm y)
        (fun a =>
          (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜
            ((extChartAt I x₀).symm y) ((Module.finBasis 𝕜 E) (slots a))) =
      α ((extChartAt I x₀).symm y)
        (fun a => coordinateFrameAt (I := I) x₀ (slots a) ((extChartAt I x₀).symm y))
  congr 1
  funext a
  have hy_source : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hy
  have hy_base : (extChartAt I x₀).symm y ∈ coordinateFrameSet (I := I) x₀ := by
    simpa [coordinateFrameSet, coordinateTrivializationAt] using hy_source
  rw [coordinateFrameAt_apply_of_mem (I := I) hy_base (slots a)]
  rw [TangentBundle.symmL_trivializationAt (I := I) (𝕜 := 𝕜) hy_source]
  rfl

omit [IsManifold I 2 M] in
omit [CompleteSpace 𝕜] in
theorem modelDeriv_eq_coordDeriv0SAt {s : ℕ}
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x₀ : M)
    (α : Coordinates.Field.Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    ModelDerivEqCoordDeriv0SAt (I := I) X x₀ (fun x => α x) := by
  classical
  let := TensorField.tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H)
    (I := I) (M := M) s
  let := TensorField.tensor0SBundleFiber (𝕜 := 𝕜) (E := E) (H := H)
    (I := I) (M := M) s
  let := TensorField.tensor0SBundle_vector (𝕜 := 𝕜) (E := E) (H := H)
    (I := I) (M := M) s
  let : NormedSpace 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E) 𝕜) :=
    TensorField.tensor0SModelNormedSpace (𝕜 := 𝕜) (E := E) s
  let : NormedSpace 𝕜 (Tensor0SModel s 𝕜 E) :=
    TensorField.tensor0SModelNormedSpace (𝕜 := 𝕜) (E := E) s
  intro slots
  let z₀ : E := extChartAt I x₀ x₀
  let S : Set E := ((extChartAt I x₀).symm ⁻¹' Set.univ) ∩ Set.range I
  let u : Fin s -> E := fun a => (Module.finBasis 𝕜 E) (slots a)
  let Achart : E -> ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E) 𝕜 :=
    fun y => tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H)
      (I := I) (M := M) s x₀ (fun x => α x) y
  let f : M -> 𝕜 :=
    fun y => α y (fun a => coordinateFrameAt (I := I) x₀ (slots a) y)
  have hS : S = Set.range I := by
    ext y
    simp [S]
  have hzRange : z₀ ∈ Set.range I := by
    exact extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)
  have hzS : z₀ ∈ S := by
    simpa [hS] using hzRange
  have huniq : UniqueDiffWithinAt 𝕜 S z₀ := by
    simpa [hS, z₀] using I.uniqueDiffOn z₀ hzRange
  have hX :
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
          (fun x => X x) (Set.range I) z₀ =
        X x₀ := by
    simp only [z₀, VectorField.mpullbackWithin_apply]
    rw [extChartAt_to_inv]
    exact mfderivWithin_extChartAt_symm_inverse_apply (I := I) (x := x₀) (X x₀)
  have hmodel_eventually :
      (fun y : E => Achart y u) =ᶠ[𝓝[S] z₀]
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f := by
    have h := model_component_eq_coord_component_comp_eventually
      (I := I) (M := M) (s := s) x₀ (fun x => α x) slots
    rw [hS]
    refine h.trans (Filter.Eventually.of_forall ?_)
    intro y
    simp only [f, writtenInExtChartAt, Function.comp_apply, extChartAt_self_apply,
      modelWithCornersSelf_coe, Function.id_def]
  have hα_model := by
    have h := α.contMDiff x₀
    rw [contMDiffAt_section_iff] at h
    simpa [tensor0SModelAt, Tensor0SModel] using h
  have hsymm :
      ContMDiffWithinAt 𝓘(𝕜, E) I (∞ : WithTop ℕ∞)
        (extChartAt I x₀).symm S z₀ := by
    simpa [S, z₀] using
      contMDiffWithinAt_extChartAt_symm_range_self
        (I := I) (n := (∞ : WithTop ℕ∞)) x₀
  have hα_model_center :
      ContMDiffAt I
        𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E) 𝕜)
        (∞ : WithTop ℕ∞)
        (fun x : M =>
          tensor0SModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
            s x₀ x (α x))
        ((extChartAt I x₀).symm z₀) := by
    rw [show (extChartAt I x₀).symm z₀ = x₀ by simp [z₀]]
    change ContMDiffAt I
      𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E) 𝕜)
      (∞ : WithTop ℕ∞)
      (fun x : M =>
        ((trivializationAt
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E) 𝕜)
          (fun x => Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) s x)
          x₀) ⟨x, α x⟩).2) x₀
    exact hα_model
  have hAchart_cd := by
    have hcomp := ContMDiffAt.comp_contMDiffWithinAt
      (I := 𝓘(𝕜, E)) (I' := I)
      (I'' := 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E) 𝕜))
      (x := z₀) hα_model_center hsymm
    simpa [Achart, tensor0SModelInChart, Function.comp, z₀] using hcomp
  have hAchart_diff :
      DifferentiableWithinAt 𝕜 Achart S z₀ := by
    exact hAchart_cd.contDiffWithinAt.differentiableWithinAt (by simp)
  have hscalar_diff :
      DifferentiableWithinAt 𝕜 (fun y : E => Achart y u) S z₀ := by
    exact hAchart_diff.continuousMultilinear_apply_const u
  have hwritten_diff :
      DifferentiableWithinAt 𝕜
        (writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f) (Set.range I) z₀ := by
    have hscalar_diff_range :
        DifferentiableWithinAt 𝕜 (fun y : E => Achart y u) (Set.range I) z₀ := by
      simpa [hS] using hscalar_diff
    have hmodel_range :
        (fun y : E => Achart y u) =ᶠ[𝓝[Set.range I] z₀]
          writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f := by
      simpa [hS] using hmodel_eventually
    exact (hmodel_range.differentiableWithinAt_iff_of_mem hzRange).mp hscalar_diff_range
  have hf_md : MDifferentiableAt I 𝓘(𝕜, 𝕜) f x₀ := by
    rw [mdifferentiableAt_iff_source_of_mem_source (I := I) (I' := 𝓘(𝕜, 𝕜))
      (x := x₀) (x' := x₀) (mem_chart_source H x₀)]
    rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
    have hwrite :
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f =
          fun y : E => f ((extChartAt I x₀).symm y) := by
      funext y
      rw [writtenInExtChartAt, extChartAt_model_space_eq_id]
      rfl
    rw [hwrite] at hwritten_diff
    simpa [z₀, extChartAt, Function.comp_def] using hwritten_diff
  unfold modelDeriv0SAt coordDeriv0SAt
  have hXmodel :
      tangentSpaceModelContinuousLinearEquiv z₀
          (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
            (fun x => X x) (Set.range I) z₀) =
        tangentSpaceModelContinuousLinearEquiv (I := I) x₀ (X x₀) := by
    unfold tangentSpaceModelContinuousLinearEquiv
    exact hX
  change
    (fderivWithin 𝕜 Achart S z₀
        (tangentSpaceModelContinuousLinearEquiv z₀
          (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
            (fun x => X x) (Set.range I) z₀))) u =
      mvfderiv (I := I) f x₀ (X x₀)
  rw [hXmodel]
  unfold mvfderiv
  rw [hf_md.mfderiv]
  have happly :
      (fderivWithin 𝕜 Achart S z₀
          (tangentSpaceModelContinuousLinearEquiv (I := I) x₀ (X x₀))) u =
        fderivWithin 𝕜 (fun y : E => Achart y u) S z₀
          (tangentSpaceModelContinuousLinearEquiv (I := I) x₀ (X x₀)) := by
    exact (fderivWithin_continuousMultilinear_apply_const_apply
      huniq hAchart_diff u
        (tangentSpaceModelContinuousLinearEquiv (I := I) x₀ (X x₀))).symm
  rw [happly]
  have hfd :
      fderivWithin 𝕜 (fun y : E => Achart y u) S z₀ =
        fderivWithin 𝕜 (writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f) S z₀ :=
    hmodel_eventually.fderivWithin_eq_of_mem hzS
  rw [hfd]
  rw [hS]
  rfl

theorem nabla0S_model_coordFrame_slots {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (α : Coordinates.Field.Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x₀ : M) (slots : Fin s -> CoordinateIdx (𝕜 := 𝕜) E) :
    coordComponent0SAt (I := I)
        (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
          s cov X α x₀)
        slots =
      modelDeriv0SAt (I := I) X x₀ (fun x => α x) slots -
        ∑ a : Fin s, ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
          Connection.christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            x₀ (X x₀) (slots a) k *
            coordComponent0SAt (I := I) (α x₀) (Function.update slots a k) := by
  classical
  simp only [nabla0SFun, Connection.TensorNabla.mcovariantDerivTensor0SFromConnection,
    Connection.TensorNabla.mcovariantDerivTensor0SWithinFromConnection]
  rw [← tensor0SModelAt_coordComponent0SAt (I := I) x₀
    (Connection.TensorNabla.mcovariantDerivTensor0SWithin
      (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s X
      (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
      α Set.univ x₀) slots]
  have hmodel := Connection.TensorNabla.mcovariantDeriv_tensor0SWithin_apply_basis_slots
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞)) (Idx := CoordinateIdx (𝕜 := 𝕜) E)
    (basis := Module.finBasis 𝕜 E)
    (X := X)
    (ΓX := connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
    (α := α)
    (u := Set.univ)
    (x₀ := x₀)
    (slots := slots)
  refine hmodel.trans ?_
  simp_rw [Connection.connCoeff_eq_christoffelAlong_coord (I := I) cov (fun x => X x) x₀]
  change
    modelDeriv0SAt (I := I) X x₀ (fun x => α x) slots -
        (∑ a : Fin s, ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
          Connection.christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            x₀ (X x₀) (slots a) k *
            (tensor0SModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
              s x₀ x₀ (α x₀))
              (Function.update (fun b : Fin s => (Module.finBasis 𝕜 E) (slots b))
                a ((Module.finBasis 𝕜 E) k))) =
      modelDeriv0SAt (I := I) X x₀ (fun x => α x) slots -
        ∑ a : Fin s, ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
          Connection.christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            x₀ (X x₀) (slots a) k *
            coordComponent0SAt (I := I) (α x₀) (Function.update slots a k)
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← tensor0SModelAt_coordComponent0SAt (I := I) x₀ (α x₀)
    (Function.update slots a k)]
  congr 1
  funext b
  by_cases hb : b = a
  · subst hb
    simp
  · simp [Function.update, hb]

theorem nabla0S_coordFrame_slots {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (α : Coordinates.Field.Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x₀ : M) (hderiv : ModelDerivEqCoordDeriv0SAt (I := I) X x₀ (fun x => α x))
    (slots : Fin s -> CoordinateIdx (𝕜 := 𝕜) E) :
    coordComponent0SAt (I := I)
        (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
          s cov X α x₀)
        slots =
      coordDeriv0SAt (I := I) (fun x => X x) x₀ (fun x => α x) slots -
        ∑ a : Fin s, ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
          Connection.christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            x₀ (X x₀) (slots a) k *
            coordComponent0SAt (I := I) (α x₀) (Function.update slots a k) := by
  rw [nabla0S_model_coordFrame_slots (I := I) cov X α x₀ slots, hderiv slots]

theorem nabla0S_coordFrame_slots_of_smooth {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (α : Coordinates.Field.Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x₀ : M) (slots : Fin s -> CoordinateIdx (𝕜 := 𝕜) E) :
    coordComponent0SAt (I := I)
        (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
          s cov X α x₀)
        slots =
      coordDeriv0SAt (I := I) (fun x => X x) x₀ (fun x => α x) slots -
        ∑ a : Fin s, ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
          Connection.christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            x₀ (X x₀) (slots a) k *
            coordComponent0SAt (I := I) (α x₀) (Function.update slots a k) := by
  exact nabla0S_coordFrame_slots (I := I) cov X α x₀
    (modelDeriv_eq_coordDeriv0SAt (I := I) X x₀ α) slots

end DifferentialGeometry.Geometry.Coordinates.NablaComponents
