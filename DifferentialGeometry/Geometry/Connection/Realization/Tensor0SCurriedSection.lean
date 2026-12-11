module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.Defs
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.VectorBundle.Equiv.Smoothness

public section

noncomputable section

open scoped Manifold ContDiff Topology
open Bundle CovariantDerivative
open DifferentialGeometry.Geometry.TensorField

namespace DifferentialGeometry.Geometry.Connection.Realization


variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem scalarFn_apply (T : Π x : M, Tensor0SSpace 0 I x) (x : M) :
    Tensor0SBridge.scalarFn I M T x = Tensor0SBridge.tensor0Iso I M x (T x) := rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem scalarFn_add (T₁ T₂ : Π x : M, Tensor0SSpace 0 I x) :
    Tensor0SBridge.scalarFn I M (T₁ + T₂) = Tensor0SBridge.scalarFn I M T₁ + Tensor0SBridge.scalarFn I M T₂ := by
  funext x
  change Tensor0SBridge.tensor0Iso I M x ((T₁ + T₂) x) =
    Tensor0SBridge.tensor0Iso I M x (T₁ x) + Tensor0SBridge.tensor0Iso I M x (T₂ x)
  change Tensor0SBridge.tensor0Iso I M x (T₁ x + T₂ x) = _
  exact map_add (Tensor0SBridge.tensor0Iso I M x) (T₁ x) (T₂ x)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem scalarFn_zero :
    Tensor0SBridge.scalarFn I M (0 : Π x : M, Tensor0SSpace 0 I x) = 0 := by
  funext x
  change Tensor0SBridge.tensor0Iso I M x ((0 : Π x : M, Tensor0SSpace 0 I x) x) = 0
  change Tensor0SBridge.tensor0Iso I M x (0 : Tensor0SSpace 0 I x) = 0
  exact map_zero (Tensor0SBridge.tensor0Iso I M x)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem curriedSection_apply {s : ℕ}
    (T : Π x : M, Tensor0SSpace (s+1) I x) (x : M) :
    Tensor0SBridge.curriedSection I M T x = tensor0SCurry (I := I) (M := M) s x (T x) := rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem curriedSection_add {s : ℕ} (T₁ T₂ : Π x : M, Tensor0SSpace (s+1) I x) :
    Tensor0SBridge.curriedSection I M (T₁ + T₂) = Tensor0SBridge.curriedSection I M T₁ + Tensor0SBridge.curriedSection I M T₂ := by
  funext x
  change tensor0SCurry (I := I) (M := M) s x ((T₁ + T₂) x) =
    tensor0SCurry (I := I) (M := M) s x (T₁ x) +
    tensor0SCurry (I := I) (M := M) s x (T₂ x)
  change tensor0SCurry (I := I) (M := M) s x (T₁ x + T₂ x) = _
  exact map_add (tensor0SCurry (I := I) (M := M) s x) (T₁ x) (T₂ x)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem curriedSection_zero {s : ℕ} :
    Tensor0SBridge.curriedSection I M (0 : Π x : M, Tensor0SSpace (s+1) I x) = 0 := by
  funext x
  change tensor0SCurry (I := I) (M := M) s x ((0 : Π x : M, Tensor0SSpace (s+1) I x) x) = 0
  change tensor0SCurry (I := I) (M := M) s x (0 : Tensor0SSpace (s+1) I x) = 0
  exact map_zero (tensor0SCurry (I := I) (M := M) s x)

theorem compContinuousLinearMap_fin0
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => F₁) ℝ)
    (g : ∀ _ : Fin 0, F₂ →L[ℝ] F₁) :
    f.compContinuousLinearMap g =
      (ContinuousMultilinearMap.constOfIsEmpty ℝ _ (f 0) :
        ContinuousMultilinearMap ℝ (fun _ : Fin 0 => F₂) ℝ) := by
  ext v
  have hv : v = 0 := Subsingleton.elim _ _
  subst hv
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply]
  congr 1
  exact Subsingleton.elim _ _

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem scalarFn_eq_apply_zero (T : Π x : M, Tensor0SSpace 0 I x) (x : M) :
    Tensor0SBridge.scalarFn I M T x = (T x) 0 := by
  rfl


omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem contMDiff_trivialSection_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F (E := fun _ : M => F) x (f x)) ↔
    ContMDiff I 𝓘(ℝ, F) ∞ f := by
  constructor
  · intro h x
    have hx := (contMDiffAt_section_iff (F := F) (E := fun _ : M => F) x).mp (h x)
    simpa using hx
  · intro h x
    rw [contMDiffAt_section_iff (F := F) (E := fun _ : M => F) x]
    simpa using h x

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem mdifferentiableAt_trivialSection_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} {x : M} :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun x => TotalSpace.mk' F (E := fun _ : M => F) x (f x)) x ↔
    MDifferentiableAt I 𝓘(ℝ, F) f x := by
  rw [mdifferentiableAt_section (F := F) (E := fun _ : M => F)]
  simp

omit [CompleteSpace E] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] in
theorem mdifferentiableAt_continuousMultilinearMap_arity_zero_iff_scalar
    (f : M → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ) f x ↔
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => f y 0) x := by
  have h := mdifferentiableAt_model_iff_comp_continuousLinearEquiv
    (I := I) (e := (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv) (f := f) (x := x)
  simpa using h

omit [CompleteSpace E] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] in
theorem contMDiffAt_continuousMultilinearMap_arity_zero_iff_scalar
    (n : WithTop ℕ∞)
    (f : M → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ) (x : M) :
    ContMDiffAt I 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ) n f x ↔
    ContMDiffAt I 𝓘(ℝ, ℝ) n (fun y => f y 0) x := by
  have h := contMDiffAt_model_iff_comp_continuousLinearEquiv
    (I := I) (n := n) (e := (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv) (f := f) (x := x)
  simpa using h

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem trivializationAt_tensor0SBundle_zero_eq_scalarFn
    (T : Π x : M, Tensor0SSpace 0 I x) (x₀ y : M) :
    (trivializationAt (Tensor0SModel 0 ℝ E)
      (fun x : M => Tensor0SSpace 0 I x) x₀ ⟨y, T y⟩).2 =
    (continuousMultilinearCurryFin0 ℝ E ℝ).symm (Tensor0SBridge.scalarFn I M T y) := by
  change ((Tensor0SSpace.toModel (T y)).compContinuousLinearMap
    (fun _ : Fin 0 =>
      (tangentSpaceModelContinuousLinearEquiv (I := I) y).toContinuousLinearMap.comp
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y))) =
    ContinuousMultilinearMap.constOfIsEmpty ℝ _ (Tensor0SBridge.scalarFn I M T y)
  rw [compContinuousLinearMap_fin0]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem trivializationAt_tensor0SBundle_succ_fiber_eq {s : ℕ}
    (T : Π x : M, Tensor0SSpace (s+1) I x) (x₀ y : M) :
    (trivializationAt (Tensor0SModel (s+1) ℝ E)
      (fun x : M => Tensor0SSpace (s+1) I x) x₀ ⟨y, T y⟩).2 =
    (Tensor0SSpace.toModel (T y)).compContinuousLinearMap
      (fun _ : Fin (s+1) =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) y).toContinuousLinearMap.comp
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y)) := by
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem trivializationAt_homBundle_curriedSection_fiber_eq {s : ℕ}
    (T : Π x : M, Tensor0SSpace (s+1) I x) (x₀ y : M) :
    (trivializationAt (E →L[ℝ] Tensor0SModel s ℝ E)
      (fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y) x₀
      ⟨y, Tensor0SBridge.curriedSection I M T y⟩).2 =
    ((trivializationAt (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x) x₀).continuousLinearMapAt ℝ y).comp
      ((Tensor0SBridge.curriedSection I M T y).comp
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y)) := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem tensor0SBundle_linearMapAt_apply_of_mem {s : ℕ} (x₀ y : M)
    (hy : y ∈ (trivializationAt (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x) x₀).baseSet)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) (v : Fin s → E) :
    (((trivializationAt (Tensor0SModel s ℝ E)
        (fun x : M => Tensor0SSpace s I x) x₀).linearMapAt ℝ y)
      ((tensor0SSpaceContinuousLinearEquiv (I := I) s y).symm f)) v =
    f (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) y
      ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y (v j))) := by
  have h_apply := congr_fun
    (Trivialization.coe_linearMapAt_of_mem (R := ℝ)
      (e := trivializationAt (Tensor0SModel s ℝ E)
        (fun x : M => Tensor0SSpace s I x) x₀) hy)
    ((tensor0SSpaceContinuousLinearEquiv (I := I) s y).symm f)
  rw [h_apply]
  change ((f.compContinuousLinearMap (fun _ : Fin s =>
    (tangentSpaceModelContinuousLinearEquiv (I := I) y).toContinuousLinearMap.comp
      ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y))) v) = _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem trivializationAt_homBundle_curriedSection_eq_curry_of_mem {s : ℕ}
    (T : Π x : M, Tensor0SSpace (s+1) I x) (x₀ y : M)
    (hy : y ∈ (trivializationAt (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x) x₀).baseSet) :
    (trivializationAt (E →L[ℝ] Tensor0SModel s ℝ E)
      (fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y) x₀
      ⟨y, Tensor0SBridge.curriedSection I M T y⟩).2 =
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (s+1) => E) ℝ
      ((trivializationAt (Tensor0SModel (s+1) ℝ E)
        (fun x : M => Tensor0SSpace (s+1) I x) x₀ ⟨y, T y⟩).2) := by
  rw [trivializationAt_homBundle_curriedSection_fiber_eq (I := I) (M := M) T x₀ y]
  rw [trivializationAt_tensor0SBundle_succ_fiber_eq (I := I) (M := M) T x₀ y]
  ext w v
  change (((trivializationAt (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x) x₀).linearMapAt ℝ y)
      ((tensor0SSpaceContinuousLinearEquiv (I := I) s y).symm
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (s+1) => E) ℝ)
          (Tensor0SSpace.toModel (T y))
          (tangentSpaceModelContinuousLinearEquiv (I := I) y
            ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y w))))) v =
    ((Tensor0SSpace.toModel (T y)).compContinuousLinearMap
        (fun _ : Fin (s+1) =>
          (tangentSpaceModelContinuousLinearEquiv (I := I) y).toContinuousLinearMap.comp
            ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y)))
      (Fin.cons w v)
  rw [tensor0SBundle_linearMapAt_apply_of_mem (I := I) (M := M) x₀ y hy]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [continuousMultilinearCurryLeftEquiv_apply]
  congr 1
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem contMDiff_tensor0SCurry_equiv_section {s : ℕ} :
    ContMDiff I
      (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E →L[ℝ]
        (E →L[ℝ] Tensor0SModel s ℝ E))) ∞
      (fun x => TotalSpace.mk'
        (Tensor0SModel (s + 1) ℝ E →L[ℝ] (E →L[ℝ] Tensor0SModel s ℝ E))
        (E := fun y : M =>
          Tensor0SSpace (s + 1) I y →L[ℝ] (TangentSpace I y →L[ℝ] Tensor0SSpace s I y))
        x (tensor0SCurry (I := I) (M := M) s x)) := by
  let : TopologicalSpace (TotalSpace (Tensor0SModel (s + 1) ℝ E)
      (fun x : M => Tensor0SSpace (s + 1) I x)) :=
    tensor0SBundleTopology (s + 1)
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let C : Tensor0SModel (s + 1) ℝ E →L[ℝ] (E →L[ℝ] Tensor0SModel s ℝ E) :=
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (s + 1) => E) ℝ
  have hconst : ContMDiffAt I
      𝓘(ℝ, Tensor0SModel (s + 1) ℝ E →L[ℝ] (E →L[ℝ] Tensor0SModel s ℝ E))
      ∞ (fun _ : M => C) x₀ :=
    contMDiffAt_const
  refine hconst.congr_of_eventuallyEq ?_
  filter_upwards [
    (trivializationAt (Tensor0SModel (s + 1) ℝ E)
      (fun x : M => Tensor0SSpace (s + 1) I x) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _),
    (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _),
    (trivializationAt (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _)] with y hy₁ hyT hy₂
  have hyW : y ∈ (trivializationAt (E →L[ℝ] Tensor0SModel s ℝ E)
      (fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hyT, hy₂⟩
  refine ContinuousLinearMap.ext fun A => ?_
  rw [ContinuousLinearMap.inCoordinates_eq hy₁ hyW]
  rw [Trivialization.coe_continuousLinearEquivAt_eq' _ hyW,
    Trivialization.symm_continuousLinearEquivAt_eq' _ hy₁]
  change (Trivialization.continuousLinearMapAt ℝ
      (trivializationAt (E →L[ℝ] Tensor0SModel s ℝ E)
        (fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y) x₀) y)
      ((tensor0SCurry s y)
        ((trivializationAt (Tensor0SModel (s + 1) ℝ E)
          (fun x : M => Tensor0SSpace (s + 1) I x) x₀).symmL ℝ y A)) = C A
  rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (e := trivializationAt (E →L[ℝ] Tensor0SModel s ℝ E)
      (fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y) x₀) hyW]
  let T : Π z : M, Tensor0SSpace (s + 1) I z :=
    fun z => (trivializationAt (Tensor0SModel (s + 1) ℝ E)
      (fun x : M => Tensor0SSpace (s + 1) I x) x₀).symmL ℝ z A
  change (trivializationAt (E →L[ℝ] Tensor0SModel s ℝ E)
      (fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y) x₀
      ⟨y, Tensor0SBridge.curriedSection I M T y⟩).2 = C A
  rw [trivializationAt_homBundle_curriedSection_eq_curry_of_mem (I := I) (M := M) T x₀ y hy₂]
  dsimp only [T]
  rw [Trivialization.symmL_apply _ hy₁]
  rw [congrArg Prod.snd (Trivialization.apply_mk_symm _ hy₁ A)]
  rfl


omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem contMDiff_tensor0Iso_equiv_section :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (Tensor0SModel 0 ℝ E →L[ℝ] ℝ)
        (E := fun y : M => Tensor0SSpace 0 I y →L[ℝ] ℝ)
        x (Tensor0SBridge.tensor0Iso I M x)) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let C : Tensor0SModel 0 ℝ E →L[ℝ] ℝ := continuousMultilinearCurryFin0 ℝ E ℝ
  have hconst : ContMDiffAt I 𝓘(ℝ, Tensor0SModel 0 ℝ E →L[ℝ] ℝ)
      ∞ (fun _ : M => C) x₀ :=
    contMDiffAt_const
  refine hconst.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (Tensor0SModel 0 ℝ E)
    (fun x : M => Tensor0SSpace 0 I x) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ _)] with y hy
  have hyW : y ∈ (trivializationAt ℝ (fun _ : M => ℝ) x₀).baseSet := by
    simp
  refine ContinuousLinearMap.ext fun A => ?_
  rw [ContinuousLinearMap.inCoordinates_eq hy hyW]
  rw [Trivialization.coe_continuousLinearEquivAt_eq' _ hyW,
    Trivialization.symm_continuousLinearEquivAt_eq' _ hy]
  change (trivializationAt ℝ (fun _ : M => ℝ) x₀).continuousLinearMapAt ℝ y
      (Tensor0SBridge.tensor0Iso I M y
        ((trivializationAt (Tensor0SModel 0 ℝ E)
          (fun x : M => Tensor0SSpace 0 I x) x₀).symmL ℝ y A)) = C A
  let T : Π z : M, Tensor0SSpace 0 I z :=
    fun z => (trivializationAt (Tensor0SModel 0 ℝ E)
      (fun x : M => Tensor0SSpace 0 I x) x₀).symmL ℝ z A
  change (trivializationAt ℝ (fun _ : M => ℝ) x₀).continuousLinearMapAt ℝ y
      (Tensor0SBridge.tensor0Iso I M y (T y)) = C A
  have hzero := congrArg (continuousMultilinearCurryFin0 ℝ E ℝ)
    (trivializationAt_tensor0SBundle_zero_eq_scalarFn (I := I) (M := M) T x₀ y)
  have hcoord : (trivializationAt (Tensor0SModel 0 ℝ E)
      (fun x : M => Tensor0SSpace 0 I x) x₀ ⟨y, T y⟩).2 = A := by
    dsimp only [T]
    rw [Trivialization.symmL_apply _ hy]
    rw [congrArg Prod.snd (Trivialization.apply_mk_symm _ hy A)]
  rw [hcoord] at hzero
  rw [show Tensor0SBridge.tensor0Iso I M y (T y) = C A from by simpa [C, scalarFn_apply] using hzero.symm]
  simp



omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem contMDiff_scalarFn_iff_section
    (T : Π x : M, Tensor0SSpace 0 I x) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (Tensor0SBridge.scalarFn I M T) ↔
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E)) ∞
      (fun y => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun x : M => Tensor0SSpace 0 I x) y (T y)) := by
  have hφ := contMDiff_tensor0Iso_equiv_section (I := I) (M := M)
  have hφinv := contMDiffOn_continuousLinearEquiv_symm
    (I := I) (M := M) (V := fun x => Tensor0SSpace 0 I x)
    (W := fun _ : M => ℝ) (F := Tensor0SModel 0 ℝ E) (G := ℝ)
    (n := ∞) (s := Set.univ) (φ := Tensor0SBridge.tensor0Iso I M) hφ.contMDiffOn
  rw [← contMDiff_trivialSection_iff]
  simpa only [contMDiffOn_univ, Tensor0SBridge.scalarFn] using
    (contMDiff_section_iff_comp_continuousLinearEquiv
      (I := I) (M := M) (V := fun x => Tensor0SSpace 0 I x)
      (W := fun _ : M => ℝ) (F := Tensor0SModel 0 ℝ E) (G := ℝ)
      (n := ∞) (s := Set.univ) (φ := Tensor0SBridge.tensor0Iso I M)
      hφ.contMDiffOn hφinv T).symm

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem mdifferentiableAt_scalarFn_iff_section
    (T : Π x : M, Tensor0SSpace 0 I x) {x : M} :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (Tensor0SBridge.scalarFn I M T) x ↔
    MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E))
      (fun y => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun x : M => Tensor0SSpace 0 I x) y (T y)) x := by
  have hφ := contMDiff_tensor0Iso_equiv_section (I := I) (M := M)
  have hφinv := contMDiffOn_continuousLinearEquiv_symm
    (I := I) (M := M) (V := fun x => Tensor0SSpace 0 I x)
    (W := fun _ : M => ℝ) (F := Tensor0SModel 0 ℝ E) (G := ℝ)
    (n := ∞) (s := Set.univ) (φ := Tensor0SBridge.tensor0Iso I M) hφ.contMDiffOn
  rw [← mdifferentiableAt_trivialSection_iff (I := I) (M := M) (F := ℝ)]
  simpa only [Tensor0SBridge.scalarFn] using
    (mdifferentiableAt_section_iff_comp_continuousLinearEquiv
      (I := I) (M := M) (V := fun x => Tensor0SSpace 0 I x)
      (W := fun _ : M => ℝ) (F := Tensor0SModel 0 ℝ E) (G := ℝ)
      (x := x) (φ := Tensor0SBridge.tensor0Iso I M)
      (hφ.mdifferentiableAt (n := ∞) (by simp))
      ((contMDiffOn_univ.mp hφinv).mdifferentiableAt (n := ∞) (by simp)) T).symm

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem contMDiff_curriedSection_iff_section {s : ℕ}
    (T : Π x : M, Tensor0SSpace (s+1) I x) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s+1) ℝ E)) ∞
      (fun y => TotalSpace.mk' (Tensor0SModel (s+1) ℝ E)
        (E := fun x : M => Tensor0SSpace (s+1) I x) y (T y)) ↔
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y)
        y (Tensor0SBridge.curriedSection I M T y)) := by
  have hφ := contMDiff_tensor0SCurry_equiv_section (I := I) (M := M) (s := s)
  have hφinv := contMDiffOn_continuousLinearEquiv_symm
    (I := I) (M := M) (V := fun x => Tensor0SSpace (s + 1) I x)
    (W := fun x => TangentSpace I x →L[ℝ] Tensor0SSpace s I x)
    (F := Tensor0SModel (s + 1) ℝ E) (G := E →L[ℝ] Tensor0SModel s ℝ E)
    (n := ∞) (s := Set.univ) (φ := tensor0SCurry (I := I) (M := M) s)
    hφ.contMDiffOn
  simpa only [contMDiffOn_univ, Tensor0SBridge.curriedSection] using
    contMDiff_section_iff_comp_continuousLinearEquiv
      (I := I) (M := M) (V := fun x => Tensor0SSpace (s + 1) I x)
      (W := fun x => TangentSpace I x →L[ℝ] Tensor0SSpace s I x)
      (F := Tensor0SModel (s + 1) ℝ E) (G := E →L[ℝ] Tensor0SModel s ℝ E)
      (n := ∞) (s := Set.univ) (φ := tensor0SCurry (I := I) (M := M) s)
      hφ.contMDiffOn hφinv T

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem mdifferentiableAt_curriedSection_iff_section {s : ℕ}
    (T : Π x : M, Tensor0SSpace (s+1) I x) {x : M} :
    MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel (s+1) ℝ E))
      (fun y => TotalSpace.mk' (Tensor0SModel (s+1) ℝ E)
        (E := fun x : M => Tensor0SSpace (s+1) I x) y (T y)) x ↔
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E))
      (fun y => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y)
        y (Tensor0SBridge.curriedSection I M T y)) x := by
  have hφ := contMDiff_tensor0SCurry_equiv_section (I := I) (M := M) (s := s)
  have hφinv := contMDiffOn_continuousLinearEquiv_symm
    (I := I) (M := M) (V := fun x => Tensor0SSpace (s + 1) I x)
    (W := fun x => TangentSpace I x →L[ℝ] Tensor0SSpace s I x)
    (F := Tensor0SModel (s + 1) ℝ E) (G := E →L[ℝ] Tensor0SModel s ℝ E)
    (n := ∞) (s := Set.univ) (φ := tensor0SCurry (I := I) (M := M) s)
    hφ.contMDiffOn
  simpa only [Tensor0SBridge.curriedSection] using
    mdifferentiableAt_section_iff_comp_continuousLinearEquiv
      (I := I) (M := M) (V := fun x => Tensor0SSpace (s + 1) I x)
      (W := fun x => TangentSpace I x →L[ℝ] Tensor0SSpace s I x)
      (F := Tensor0SModel (s + 1) ℝ E) (G := E →L[ℝ] Tensor0SModel s ℝ E)
      (x := x) (φ := tensor0SCurry (I := I) (M := M) s)
      (hφ.mdifferentiableAt (n := ∞) (by simp))
      ((contMDiffOn_univ.mp hφinv).mdifferentiableAt (n := ∞) (by simp)) T



end DifferentialGeometry.Geometry.Connection.Realization
end
