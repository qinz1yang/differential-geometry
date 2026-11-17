module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Geometry.Bundle.TangentSpace
public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [IsManifold I 1 M] [IsManifold I 2 M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [IsManifold I 1 M] [IsManifold I 2 M] in
private theorem mfderiv_subtype_val_eq_modelLift
    (U : TopologicalSpace.Opens M) (x : U) (v : TangentSpace I x) :
    mfderiv I I (Subtype.val : U → M) x v =
      (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).symm
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v) := by
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).injective
  rw [mfderiv_subtype_val_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact (tangentSpaceModelContinuousLinearEquiv_apply (I := I) (x : M) v).trans
    (tangentSpaceModelContinuousLinearEquiv_apply (I := I) x v).symm

open Classical in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [IsManifold I 2 M] in
theorem restrictOpenPush_contMDiffWithinAt
    {Idx : Type} (U : TopologicalSpace.Opens M)
    [IsManifold I 1 U] {frame : Idx → (x : U) → TangentSpace I x} {u : Set U}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u) (i : Idx) (x : U) (hxu : x ∈ u) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        (if h : y ∈ U then
          (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
            (tangentSpaceModelContinuousLinearEquiv (I := I) (⟨y, h⟩ : U)
              (frame i ⟨y, h⟩))
        else 0)) (Subtype.val '' u) (x : M) := by
  set cor : M → U := fun y => if h : y ∈ U then ⟨y, h⟩ else x with hcor_def
  have hcorval : ∀ z : U, cor (z : M) = z := by
    intro z; rw [hcor_def]; simp only [dite_eq_left z.2, Subtype.coe_eta]
  have hcor : ContMDiffAt I I (∞ : WithTop ℕ∞) cor (x : M) := by
    rw [← contMDiffAt_subtype_iff (I := I) (I' := I) (U := U) (n := ∞) (x := x)]
    have hid : (fun z : U => cor (z : M)) = id := by funext z; simpa using hcorval z
    rw [hid]
    exact contMDiffAt_id
  have hpush : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
      (fun z : U => tangentMap I I (Subtype.val : U → M)
        (TotalSpace.mk' E (E := fun w : U => TangentSpace I w) z (frame i z))) u x :=
    ((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).contMDiff_tangentMap
      (by simp)).contMDiffAt.comp_contMDiffWithinAt x (hframe.contMDiffOn i x hxu)
  have hmaps : Set.MapsTo cor (Subtype.val '' u) u := by
    rintro y ⟨z, hz, rfl⟩
    rw [hcorval z]; exact hz
  have hpush' : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
      (fun z : U => tangentMap I I (Subtype.val : U → M)
        (TotalSpace.mk' E (E := fun w : U => TangentSpace I w) z (frame i z))) u (cor (x : M)) := by
    rw [hcorval x]; exact hpush
  have hgcor : ∀ z : M, (hz : z ∈ U) →
      (fun z : U => tangentMap I I (Subtype.val : U → M)
        (TotalSpace.mk' E (E := fun w : U => TangentSpace I w) z (frame i z))) (cor z)
        = TotalSpace.mk' E (E := fun w : M => TangentSpace I w) z
            (if h : z ∈ U then
              (tangentSpaceModelContinuousLinearEquiv (I := I) z).symm
                (tangentSpaceModelContinuousLinearEquiv (I := I) (⟨z, h⟩ : U)
                  (frame i ⟨z, h⟩))
            else 0) := by
    intro z hz
    have hcz : cor z = ⟨z, hz⟩ := by simp only [hcor_def, dite_eq_left hz]
    rw [dite_eq_left hz, hcz]
    change TotalSpace.mk' E (E := fun w : M => TangentSpace I w) z
        (mfderiv I I (Subtype.val : U → M) (⟨z, hz⟩ : U) (frame i ⟨z, hz⟩)) =
      TotalSpace.mk' E (E := fun w : M => TangentSpace I w) z
        ((tangentSpaceModelContinuousLinearEquiv (I := I) z).symm
          (tangentSpaceModelContinuousLinearEquiv (I := I) (⟨z, hz⟩ : U)
            (frame i ⟨z, hz⟩)))
    congr 1
    exact mfderiv_subtype_val_eq_modelLift (I := I) U (⟨z, hz⟩ : U)
      (frame i ⟨z, hz⟩)
  refine (hpush'.comp (x : M) hcor.contMDiffWithinAt hmaps).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds ((U.isOpen).mem_nhds x.2)] with z hz
    exact (hgcor z hz).symm
  · exact (hgcor (x : M) x.2).symm

open Classical in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [IsManifold I 2 M] in
theorem isLocalFrameOn_restrictOpenPush
    {Idx : Type} (U : TopologicalSpace.Opens M)
    [IsManifold I 1 U] {frame : Idx → (x : U) → TangentSpace I x} {u : Set U}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u) :
    IsLocalFrameOn (V := (TangentSpace I : M → Type _)) I E (∞ : WithTop ℕ∞)
      (fun i (y : M) => if h : y ∈ U then
        (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          (tangentSpaceModelContinuousLinearEquiv (I := I) (⟨y, h⟩ : U)
            (frame i ⟨y, h⟩))
      else 0) (Subtype.val '' u) where
  linearIndependent {y} hy := by
    obtain ⟨x, hxu, rfl⟩ := hy
    have hxU : (x : M) ∈ U := x.2
    let eM : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (x : M) :=
      (tangentSpaceModelContinuousLinearEquiv (I := I) x).toLinearEquiv.trans
        (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).symm.toLinearEquiv
    let basisM := (hframe.toBasisAt hxu).map eM
    have hval :
        (fun i => if h : (x : M) ∈ U then
          (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).symm
            (tangentSpaceModelContinuousLinearEquiv (I := I) (⟨(x : M), h⟩ : U)
              (frame i ⟨(x : M), h⟩))
        else 0) = fun i => basisM i := by
      funext i
      rw [dite_eq_left hxU, Module.Basis.map_apply, IsLocalFrameOn.toBasisAt_coe]
      rfl
    exact hval.symm ▸ basisM.linearIndependent
  generating {y} hy := by
    obtain ⟨x, hxu, rfl⟩ := hy
    have hxU : (x : M) ∈ U := x.2
    let eM : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (x : M) :=
      (tangentSpaceModelContinuousLinearEquiv (I := I) x).toLinearEquiv.trans
        (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).symm.toLinearEquiv
    let basisM := (hframe.toBasisAt hxu).map eM
    have hval :
        (fun i => if h : (x : M) ∈ U then
          (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).symm
            (tangentSpaceModelContinuousLinearEquiv (I := I) (⟨(x : M), h⟩ : U)
              (frame i ⟨(x : M), h⟩))
        else 0) = fun i => basisM i := by
      funext i
      rw [dite_eq_left hxU, Module.Basis.map_apply, IsLocalFrameOn.toBasisAt_coe]
      rfl
    exact hval.symm ▸ (Module.Basis.span_eq basisM).ge
  contMDiffOn i := by
    intro y hy
    obtain ⟨x, hxu, rfl⟩ := hy
    exact restrictOpenPush_contMDiffWithinAt (I := I) U hframe i x hxu

end DifferentialGeometry.Geometry.Bundle
