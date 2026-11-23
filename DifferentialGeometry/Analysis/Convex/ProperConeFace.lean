module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed

@[expose] public section

section

open Set
open scoped RealInnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

section

variable {E F : Type*}
  [TopologicalSpace E] [AddCommGroup E] [ContinuousAdd E] [Module ℝ E]
  [ContinuousConstSMul ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [ContinuousAdd F] [Module ℝ F]
  [ContinuousConstSMul ℝ F]

omit [ContinuousAdd E] [ContinuousConstSMul ℝ E] in
theorem ProperCone.coe_map_continuousLinearEquiv
    (C : ProperCone ℝ E) (e : E ≃L[ℝ] F) :
    (C.map e.toContinuousLinearMap : Set F) = e '' C := by
  change closure (e '' (C : Set E)) = e '' C
  exact (e.toHomeomorph.isClosedMap (C : Set E) C.isClosed).closure_eq

omit [ContinuousAdd E] [ContinuousConstSMul ℝ E] in
theorem ProperCone.mem_map_continuousLinearEquiv_iff
    (C : ProperCone ℝ E) (e : E ≃L[ℝ] F) (y : F) :
    y ∈ C.map e.toContinuousLinearMap ↔ e.symm y ∈ C := by
  change y ∈ (C.map e.toContinuousLinearMap : Set F) ↔ e.symm y ∈ C
  rw [show (C.map e.toContinuousLinearMap : Set F) = e '' C from
    ProperCone.coe_map_continuousLinearEquiv C e]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨e.symm y, hy, e.apply_symm_apply y⟩

@[simp]
theorem ProperCone.map_continuousLinearEquiv_symm
    (C : ProperCone ℝ E) (e : E ≃L[ℝ] F) :
    (C.map e.toContinuousLinearMap).map e.symm.toContinuousLinearMap = C := by
  apply ProperCone.ext
  intro x
  rw [ProperCone.mem_map_continuousLinearEquiv_iff]
  rw [ProperCone.mem_map_continuousLinearEquiv_iff]
  simp

end

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem LinearIsometryEquiv.mapsTo_innerDual
    (e : E ≃ₗᵢ[ℝ] F) {C : Set E} :
    MapsTo e (ProperCone.innerDual C) (ProperCone.innerDual (e '' C)) := by
  intro y hy
  change ∀ ⦃x : F⦄, x ∈ e '' C → 0 ≤ ⟪x, e y⟫
  rintro _ ⟨x, hx, rfl⟩
  rw [e.inner_map_map]
  with_unfolding_all exact hy hx

theorem LinearIsometryEquiv.image_innerDual
    (e : E ≃ₗᵢ[ℝ] F) (C : Set E) :
    e '' ProperCone.innerDual C = ProperCone.innerDual (e '' C) := by
  apply Set.Subset.antisymm
  · exact (LinearIsometryEquiv.mapsTo_innerDual e).image_subset
  intro y hy
  have hmap := LinearIsometryEquiv.mapsTo_innerDual e.symm hy
  refine ⟨e.symm y, ?_, by simp⟩
  simpa using hmap

theorem ProperCone.innerDual_map_linearIsometryEquiv
    (C : ProperCone ℝ E) (e : E ≃ₗᵢ[ℝ] F) :
    ProperCone.innerDual
        (C.map e.toContinuousLinearEquiv.toContinuousLinearMap : Set F) =
      (ProperCone.innerDual (C : Set E)).map
        e.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ProperCone.ext
  intro y
  have hC :
      (C.map e.toContinuousLinearEquiv.toContinuousLinearMap : Set F) =
        e '' (C : Set E) :=
    ProperCone.coe_map_continuousLinearEquiv C e.toContinuousLinearEquiv
  have hdual :
      ((ProperCone.innerDual (C : Set E)).map
          e.toContinuousLinearEquiv.toContinuousLinearMap : Set F) =
        e '' ProperCone.innerDual (C : Set E) :=
    ProperCone.coe_map_continuousLinearEquiv
      (ProperCone.innerDual (C : Set E)) e.toContinuousLinearEquiv
  change y ∈ ProperCone.innerDual
      (C.map e.toContinuousLinearEquiv.toContinuousLinearMap : Set F) ↔
    y ∈ ((ProperCone.innerDual (C : Set E)).map
      e.toContinuousLinearEquiv.toContinuousLinearMap : Set F)
  rw [hC, hdual, LinearIsometryEquiv.image_innerDual]
  rfl

end DifferentialGeometry.Analysis.InnerProductSpace

end

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis.Convex

variable {E F : Type*}
  [TopologicalSpace E] [AddCommGroup E] [ContinuousAdd E] [Module ℝ E]
  [ContinuousConstSMul ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [ContinuousAdd F] [Module ℝ F]
  [ContinuousConstSMul ℝ F]

def ProperCone.IsDualElement
    (C : ProperCone ℝ E) (phi : StrongDual ℝ E) : Prop :=
  ∀ x ∈ C, 0 ≤ phi x

omit [ContinuousAdd E] [ContinuousConstSMul ℝ E] in
@[simp]
theorem ProperCone.isDualElement_iff
    {C : ProperCone ℝ E} {phi : StrongDual ℝ E} :
    ProperCone.IsDualElement C phi ↔ ∀ x ∈ C, 0 ≤ phi x :=
  Iff.rfl

noncomputable def ProperCone.dualZeroFace
    (C : ProperCone ℝ E) (phi : StrongDual ℝ E) : ProperCone ℝ E :=
  C ⊓ (⊥ : ProperCone ℝ ℝ).comap phi

omit [ContinuousAdd E] [ContinuousConstSMul ℝ E] in
@[simp]
theorem ProperCone.mem_dualZeroFace
    {C : ProperCone ℝ E} {phi : StrongDual ℝ E} {x : E} :
    x ∈ ProperCone.dualZeroFace C phi ↔ x ∈ C ∧ phi x = 0 := by
  simp [ProperCone.dualZeroFace]

omit [ContinuousAdd E] [ContinuousConstSMul ℝ E] in
@[simp]
theorem ProperCone.dualZeroFace_zero (C : ProperCone ℝ E) :
    ProperCone.dualZeroFace C 0 = C := by
  ext x
  simp

omit [ContinuousAdd E] [ContinuousConstSMul ℝ E] in
theorem ProperCone.dualZeroFace_le
    (C : ProperCone ℝ E) (phi : StrongDual ℝ E) :
    ProperCone.dualZeroFace C phi ≤ C := by
  intro x hx
  exact (ProperCone.mem_dualZeroFace.mp hx).1

omit [ContinuousAdd E] [ContinuousConstSMul ℝ E] in
theorem ProperCone.dualZeroFace_isExposed
    (C : ProperCone ℝ E) {phi : StrongDual ℝ E}
    (hphi : ProperCone.IsDualElement C phi) :
    IsExposed ℝ (C : Set E) (ProperCone.dualZeroFace C phi : Set E) := by
  intro _
  refine ⟨-phi, Set.ext fun x ↦ ?_⟩
  constructor
  · intro hx
    obtain ⟨hxC, hphix⟩ := ProperCone.mem_dualZeroFace.mp hx
    refine ⟨hxC, fun z hz ↦ ?_⟩
    have hznonneg : 0 ≤ phi z := hphi z hz
    simp only [neg_apply]
    rw [hphix]
    simpa using neg_nonpos.mpr hznonneg
  · rintro ⟨hxC, hxmax⟩
    have hxnonneg : 0 ≤ phi x := hphi x hxC
    have hxmax0 := hxmax 0 C.zero_mem
    have hxnonpos : phi x ≤ 0 := by
      simpa using hxmax0
    exact ProperCone.mem_dualZeroFace.mpr
      ⟨hxC, le_antisymm hxnonpos hxnonneg⟩

omit [ContinuousAdd E] [ContinuousConstSMul ℝ E] in
theorem ProperCone.dualZeroFace_isExtreme
    (C : ProperCone ℝ E) {phi : StrongDual ℝ E}
    (hphi : ProperCone.IsDualElement C phi) :
    IsExtreme ℝ (C : Set E) (ProperCone.dualZeroFace C phi : Set E) :=
  (ProperCone.dualZeroFace_isExposed C hphi).isExtreme

omit [ContinuousAdd E] [ContinuousConstSMul ℝ E] in
theorem ProperCone.IsDualElement.comp_symm
    {C : ProperCone ℝ E} {phi : StrongDual ℝ E}
    (hphi : ProperCone.IsDualElement C phi) (e : E ≃L[ℝ] F) :
    ProperCone.IsDualElement (C.map e.toContinuousLinearMap)
      (phi.comp e.symm.toContinuousLinearMap) := by
  intro y hy
  exact hphi (e.symm y)
    ((DifferentialGeometry.Analysis.InnerProductSpace.ProperCone.mem_map_continuousLinearEquiv_iff
      C e y).mp hy)

omit [ContinuousAdd E] [ContinuousConstSMul ℝ E] in
@[simp]
theorem ProperCone.dualZeroFace_map_continuousLinearEquiv
    (C : ProperCone ℝ E) (e : E ≃L[ℝ] F) (phi : StrongDual ℝ E) :
    (ProperCone.dualZeroFace C phi).map e.toContinuousLinearMap =
      ProperCone.dualZeroFace (C.map e.toContinuousLinearMap)
        (phi.comp e.symm.toContinuousLinearMap) := by
  apply ProperCone.ext
  intro y
  simp only [
    DifferentialGeometry.Analysis.InnerProductSpace.ProperCone.mem_map_continuousLinearEquiv_iff,
    ProperCone.mem_dualZeroFace, ContinuousLinearMap.comp_apply]
  rfl

end DifferentialGeometry.Analysis.Convex
