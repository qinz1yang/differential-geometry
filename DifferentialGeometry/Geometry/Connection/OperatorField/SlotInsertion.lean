module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.TensorAction.Field

@[expose] public section

noncomputable section

open Bundle Manifold CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
theorem slotInsertEndoFib_comp (s : ℕ) (k : Fin s) (x : M)
    (A B : TangentSpace I x →L[ℝ] TangentSpace I x) :
    ContinuousLinearMap.comp
        (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x A)
        (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x B) =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x
        (ContinuousLinearMap.comp B A) := by
  apply ContinuousLinearMap.ext
  intro D
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x).injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  change Tensor0SSpace.eval
      (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x A
        (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x B D)) m =
    Tensor0SSpace.eval
      (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x (B.comp A) D) m
  rw [slotInsertEndoFib_apply_natural,
    slotInsertEndoFib_apply_natural, slotInsertEndoFib_apply_natural,
    ContinuousLinearMap.comp_apply, Function.update_self, Function.update_idem]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
theorem slotInsertEndoFib_id (s : ℕ) (k : Fin s) (x : M) :
    SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x
        (ContinuousLinearMap.id ℝ (TangentSpace I x)) =
      ContinuousLinearMap.id ℝ (Tensor0SSpace s I x) := by
  apply ContinuousLinearMap.ext
  intro A
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x).injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  change Tensor0SSpace.eval
      (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x
        (ContinuousLinearMap.id ℝ (TangentSpace I x)) A) m =
    Tensor0SSpace.eval ((ContinuousLinearMap.id ℝ (Tensor0SSpace s I x)) A) m
  rw [slotInsertEndoFib_apply_natural, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, Function.update_eq_self]

noncomputable def endoCovariantDerivativeOf
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    CovariantDerivative I (E →L[ℝ] E)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) :=
  DifferentialGeometry.Geometry.Connection.HomBundle.Basic.homBundleCovariantDerivative I M
    E (fun x : M => TangentSpace I x) E (fun x : M => TangentSpace I x) cov cov

noncomputable instance endoCovariantDerivativeOf_contMDiff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiffCovariantDerivative (endoCovariantDerivativeOf (I := I) (M := M) cov) ∞ :=
  DifferentialGeometry.Geometry.Connection.HomBundle.Basic.homBundleCovariantDerivative_contMDiff I M
    E (fun x : M => TangentSpace I x) E (fun x : M => TangentSpace I x) cov cov

noncomputable def endoSlotZeroSection (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ContMDiffSection I (TensorRSModel (s + 1) (s + 1) ℝ E) ∞
      (fun x : M => TensorRSSpace (s + 1) (s + 1) I x) where
  toFun := fun x : M =>
    TensorRSSpace.ofCLM (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x (Λ x))
  contMDiff_toFun :=
    slotInsertEndoFib_contMDiff (I := I) (M := M) g (s + 1) 0
      (fun x : M => Λ x) Λ.contMDiff

open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
lemma tensor0SCovariantDerivative_curriedSection_hom_leibniz_of_connection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (s : ℕ)
    (W : Π x : M, Tensor0SSpace (s + 1) I x) {x : M}
    (hW : TensorSectionMDiffAt (I := I) (s + 1) W x)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    tensor0SCovariantDerivative I M s cov
        (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M W y (Y y)) x v =
      tensor0SCurry (I := I) (M := M) s x
          (tensor0SCovariantDerivative I M (s + 1) cov W x v)
          (Y x) +
        Connection.Realization.Tensor0SBridge.curriedSection I M W x
          (cov.toFun (fun y => Y y) x v) := by
  classical
  have hC := mdifferentiableAt_curriedSection_of_section (I := I) (M := M) s W hW
  obtain ⟨Vfield, hVx⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  have hVfield : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Vfield y)) x :=
    Vfield.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hYfield : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hHom := DifferentialGeometry.Geometry.Connection.HomBundle.Basic.homBundleCovariantDerivativeFun_apply_eq
    (I := I) (M := M) (E_U := E) (U := TangentSpace I) (F := Tensor0SModel s ℝ E)
    (V := fun x : M => Tensor0SSpace s I x)
    (cov_U := cov)
    (cov_V := tensor0SCovariantDerivative I M s cov)
    (τ := Connection.Realization.Tensor0SBridge.curriedSection I M W) (x := x) hC
    (V_field := fun y => Vfield y) (Y := fun y => Y y) hVfield hYfield
  have hsucc : tensor0SCurry (I := I) (M := M) s x
      (tensor0SCovariantDerivative I M (s + 1) cov W x v) =
      DifferentialGeometry.Geometry.Connection.HomBundle.Basic.homBundleCovariantDerivativeFun (I := I) (M := M) (E_U := E) (U := TangentSpace I)
        (F := Tensor0SModel s ℝ E)
        (V := fun x : M => Tensor0SSpace s I x)
        (cov_U := cov)
        (cov_V := tensor0SCovariantDerivative I M s cov)
        (τ := Connection.Realization.Tensor0SBridge.curriedSection I M W) x v := by
    rw [tensor0SCovariantDerivative_succ_eq, tensor0SCovariantDerivative_succ_apply]
    exact (tensor0SCurry (I := I) (M := M) s x).apply_symm_apply _
  rw [hsucc]
  rw [show v = Vfield x from hVx.symm]
  rw [hHom]
  abel

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
theorem endoApplySection_contMDiff_aux
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (Y : ContMDiffSection I E ∞ (fun y : M => TangentSpace I y)) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y ((Λ y) (Y y))) := by
  have hΛsm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) y (Λ y)) := Λ.contMDiff
  exact ContMDiff.clm_bundle_apply (b := id) hΛsm Y.contMDiff

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem endoCovariantDerivativeOf_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (Y : ContMDiffSection I E ∞ (TangentSpace I)) (x : M) (v : TangentSpace I x) :
    ((endoCovariantDerivativeOf (I := I) (M := M) cov) Λ x v) (Y x) =
      cov (fun y => (Λ y) (Y y)) x v -
        (Λ x) (cov (fun y => Y y) x v) :=
  DifferentialGeometry.Geometry.Connection.HomBundle.Basic.homBundleCovariantDerivative_apply I M
    E (fun x : M => TangentSpace I x) E (fun x : M => TangentSpace I x) cov cov Λ Y x v

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
lemma curry_slotInsertEndoFib_zero_aux (s : ℕ) (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x) (A : Tensor0SSpace (s + 1) I x) :
    tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x Λ A) =
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) A).comp Λ := by
  apply ContinuousLinearMap.ext
  intro v0
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x).injective
  refine ContinuousMultilinearMap.ext (fun vt => ?_)
  change Tensor0SSpace.eval
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x Λ A) v0) vt =
    Tensor0SSpace.eval
      (((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x A).comp Λ) v0) vt
  rw [tensor0S_curry_apply_eval, slotInsertEndoFib_apply_natural,
    ContinuousLinearMap.comp_apply, tensor0S_curry_apply_eval]
  congr 1
  rw [Fin.cons_zero, Fin.update_cons_zero]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem core_slotInsert_curry_reading_of_connection
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞ (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (x : M) (v : TangentSpace I x) (D : Tensor0SSpace (s + 1) I x) (v0 : TangentSpace I x) :
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((show Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          tensorRSCovariantDerivative I M (s + 1) (s + 1) cov
            (endoSlotZeroSection (I := I) (M := M) g s Λ) x v) D)) v0 =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x D)
        (((endoCovariantDerivativeOf (I := I) (M := M) cov).toFun
          (fun y : M => Λ y) x v) v0) := by
  classical
  obtain ⟨w, hw⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := Tensor0SModel (s + 1) ℝ E) (V := fun y : M => Tensor0SSpace (s + 1) I y)
    (n := (⊤ : ℕ∞)) x D
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E) (V := fun y : M => TangentSpace I y) (n := (⊤ : ℕ∞)) x v0
  set SIΛ := endoSlotZeroSection (I := I) (M := M) g s Λ with hSIΛ
  have hlamY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y ((Λ y) (Y y))) :=
    endoApplySection_contMDiff_aux (I := I) (M := M) Λ Y
  let lamY : Cₛ^∞⟮I; E, (fun y : M => TangentSpace I y)⟯ :=
    ⟨fun y : M => (Λ y) (Y y), hlamY⟩
  have hw_at : TensorSectionMDiffAt (I := I) (s + 1) (fun y : M => w y) x :=
    (w.contMDiff x).mdifferentiableAt (by norm_num)
  have hU_smooth : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) y
        ((show Tensor0SSpace (s + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from SIΛ y)
          (w y))) :=
    ContMDiff.clm_bundle_apply (b := id) SIΛ.contMDiff w.contMDiff
  have hU_at : TensorSectionMDiffAt (I := I) (s + 1)
      (fun y : M => (show Tensor0SSpace (s + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from
        SIΛ y) (w y)) x :=
    (hU_smooth x).mdifferentiableAt (by norm_num)
  have hCL_wlamY := tensor0SCovariantDerivative_curriedSection_hom_leibniz_of_connection (I := I) (M := M) cov s
    (fun y : M => w y) (x := x) hw_at lamY v
  have hCL_U := tensor0SCovariantDerivative_curriedSection_hom_leibniz_of_connection (I := I) (M := M) cov s
    (fun y : M => (show Tensor0SSpace (s + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from SIΛ
      y) (w y))
    (x := x) hU_at Y v
  have hHL_SI := tensorRSCovariantDerivative_apply (I := I) (M := M) (s + 1) (s + 1)
    cov
    SIΛ w x v
  have hEndo := endoCovariantDerivativeOf_apply cov Λ Y x v
  have hslot (y : M) (T : Tensor0SSpace (s + 1) I y) :
      tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
          ((show Tensor0SSpace (s + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from
            SIΛ y) T) =
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y T).comp (Λ y) := by
    rw [hSIΛ]
    exact curry_slotInsertEndoFib_zero_aux (I := I) (M := M) s y (Λ y) T
  have hfun : (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M
        (fun z : M => (show Tensor0SSpace (s + 1) I z →L[ℝ] Tensor0SSpace (s + 1) I z from
          SIΛ z) (w z)) y (Y y)) =
      (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M (fun z : M => w z) y (lamY y)) := by
    funext y
    exact congrArg (fun A : TangentSpace I y →L[ℝ] Tensor0SSpace s I y => A (Y y))
      (hslot y (w y))
  have hcurU_op : Connection.Realization.Tensor0SBridge.curriedSection I M
        (fun z : M => (show Tensor0SSpace (s + 1) I z →L[ℝ] Tensor0SSpace (s + 1) I z from
          SIΛ z) (w z)) x =
      (Connection.Realization.Tensor0SBridge.curriedSection I M (fun z : M => w z) x).comp (Λ x) := hslot x (w x)
  rw [← hw, ← hY]
  rw [hHL_SI, map_sub, sub_apply]
  rw [show (⇑w : ∀ z : M, Tensor0SSpace (s + 1) I z) = (fun z : M => w z) from rfl]
  rw [eq_sub_of_add_eq hCL_U.symm]
  rw [hfun, hCL_wlamY]
  rw [show Connection.Realization.Tensor0SBridge.curriedSection I M
        (fun z : M => (show Tensor0SSpace (s + 1) I z →L[ℝ] Tensor0SSpace (s + 1) I z from
          SIΛ z) (w z)) x =
      (Connection.Realization.Tensor0SBridge.curriedSection I M (fun z : M => w z) x).comp (Λ x) from hcurU_op]
  rw [hslot, ContinuousLinearMap.comp_apply]
  have hlamY_eq : ∀ y : M, lamY y = (Λ y) (Y y) := fun _ => rfl
  simp only [hlamY_eq]
  rw [ContinuousLinearMap.comp_apply]
  rw [eq_add_of_sub_eq hEndo.symm]
  rw [map_add]
  rw [show Connection.Realization.Tensor0SBridge.curriedSection I M (fun y : M => w y) x =
      tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x (w x) from rfl]
  rw [← add_assoc, add_sub_cancel_right, add_sub_cancel_left]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem tensorRSCovariantDerivative_endoSlotZeroSection
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) (x : M) :
    tensorRSCovariantDerivative I M (s + 1) (s + 1) cov
        (endoSlotZeroSection (I := I) (M := M) g s Λ) x =
      (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x).comp
        ((endoCovariantDerivativeOf (I := I) (M := M) cov).toFun
          (fun y : M => Λ y) x) := by
  funext v
  apply ContinuousLinearMap.ext
  intro D
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) (s + 1) x).injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  change Tensor0SSpace.eval
      ((show Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        tensorRSCovariantDerivative I M (s + 1) (s + 1) cov
          (endoSlotZeroSection (I := I) (M := M) g s Λ) x v) D) m =
    Tensor0SSpace.eval
      ((SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x
        (((endoCovariantDerivativeOf (I := I) (M := M) cov).toFun
          (fun y : M => Λ y) x) v)) D) m
  rw [show m = Fin.cons (m 0) (Matrix.vecTail m) from (Fin.cons_self_tail m).symm]
  rw [slotInsertEndoFib_apply_natural]
  rw [← tensor0S_curry_apply_eval (I := I) (M := M) (n := s)
    (T := (show Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      tensorRSCovariantDerivative I M (s + 1) (s + 1) cov
        (endoSlotZeroSection (I := I) (M := M) g s Λ) x v) D)
    (v0 := m 0) (vs := Matrix.vecTail m)]
  rw [core_slotInsert_curry_reading_of_connection (I := I) (M := M) g cov s Λ x v D (m 0)]
  rw [tensor0S_curry_apply_eval]
  congr 1
  rw [Fin.cons_zero, Fin.update_cons_zero]

end Connection
end Geometry
end DifferentialGeometry

end
