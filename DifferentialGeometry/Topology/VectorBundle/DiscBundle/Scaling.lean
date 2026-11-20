module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.VectorBundle.Basic
public import DifferentialGeometry.Topology.VectorBundle.Homotopy

public section

set_option autoImplicit false

noncomputable section

open Bundle

namespace DifferentialGeometry.Topology.VectorBundle

section Transport

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {N : Type*} [TopologicalSpace N]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V]
  [VectorBundle ℝ F V] in
theorem norm_symm_apply_smul_unit (e : TotalSpace F V ≃ₜ N) {T : ℝ} (hT : 0 < T)
    (z : {z : TotalSpace F V // ‖z.2‖ = 1}) :
    ‖(e.symm (e ⟨z.val.proj, T • z.val.2⟩)).2‖ = T := by
  rw [e.symm_apply_apply]
  change ‖T • z.val.2‖ = T
  rw [norm_smul, z.property, mul_one, Real.norm_eq_abs, abs_of_pos hT]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V]
  [VectorBundle ℝ F V] in
theorem norm_inv_smul_symm_eq_one (e : TotalSpace F V ≃ₜ N) {T : ℝ} (hT : 0 < T)
    (x : {x : N // ‖(e.symm x).2‖ = T}) :
    ‖((⟨(e.symm x.val).proj, T⁻¹ • (e.symm x.val).2⟩ : TotalSpace F V)).2‖ = 1 := by
  change ‖T⁻¹ • (e.symm x.val).2‖ = 1
  rw [norm_smul, x.property, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT),
    inv_mul_cancel₀ hT.ne']

end Transport

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

@[expose] def sphereBundleScaleHomeomorph (c : ℝ) (hc : 0 < c) :
    {z : TotalSpace F V // ‖z.2‖ = 1} ≃ₜ {z : TotalSpace F V // ‖z.2‖ = c} :=
  { toFun := fun z => ⟨⟨z.val.proj, c • z.val.2⟩, by
      change ‖c • z.val.2‖ = c
      rw [norm_smul, z.property, mul_one, Real.norm_eq_abs, abs_of_pos hc]⟩
    invFun := fun z => ⟨⟨z.val.proj, c⁻¹ • z.val.2⟩, by
      change ‖c⁻¹ • z.val.2‖ = 1
      rw [norm_smul, z.property, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc),
        inv_mul_cancel₀ hc.ne']⟩
    left_inv := fun z => by
      apply Subtype.ext
      change (⟨z.val.proj, c⁻¹ • c • z.val.2⟩ : TotalSpace F V) = z.val
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    right_inv := fun z => by
      apply Subtype.ext
      change (⟨z.val.proj, c • c⁻¹ • z.val.2⟩ : TotalSpace F V) = z.val
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    continuous_toFun :=
      ((_root_.VectorBundle.continuous_totalSpace_smul (𝕜 := ℝ) (F := F) (V := V)).comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk (fun z => by
          change ‖c • z.val.2‖ = c
          rw [norm_smul, z.property, mul_one, Real.norm_eq_abs, abs_of_pos hc])
    continuous_invFun :=
      ((_root_.VectorBundle.continuous_totalSpace_smul (𝕜 := ℝ) (F := F) (V := V)).comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk (fun z => by
          change ‖c⁻¹ • z.val.2‖ = 1
          rw [norm_smul, z.property, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc),
            inv_mul_cancel₀ hc.ne']) }

@[simp] theorem sphereBundleScaleHomeomorph_apply (c : ℝ) (hc : 0 < c)
    (z : {z : TotalSpace F V // ‖z.2‖ = 1}) :
    (sphereBundleScaleHomeomorph c hc z).val =
      (⟨z.val.proj, c • z.val.2⟩ : TotalSpace F V) := rfl

section Transported

variable {N : Type*} [TopologicalSpace N]

@[expose] def sphereBundleTransportHomeomorph (e : TotalSpace F V ≃ₜ N) (c : ℝ) (hc : 0 < c) :
    {z : TotalSpace F V // ‖z.2‖ = 1} ≃ₜ {x : N // ‖(e.symm x).2‖ = c} :=
  (sphereBundleScaleHomeomorph c hc).trans
    { toFun := fun z => ⟨e z.val, by
        rw [e.symm_apply_apply]
        exact z.property⟩
      invFun := fun x => ⟨e.symm x.val, x.property⟩
      left_inv := fun z => by
        apply Subtype.ext
        exact e.symm_apply_apply z.val
      right_inv := fun x => by
        apply Subtype.ext
        exact e.apply_symm_apply x.val
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk (fun z => by
        change ‖(e.symm (e z.val)).2‖ = c
        rw [e.symm_apply_apply]
        exact z.property)
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun x => x.property) }

@[simp] theorem sphereBundleTransportHomeomorph_apply (e : TotalSpace F V ≃ₜ N)
    (c : ℝ) (hc : 0 < c) (z : {z : TotalSpace F V // ‖z.2‖ = 1}) :
    (sphereBundleTransportHomeomorph e c hc z).val = e ⟨z.val.proj, c • z.val.2⟩ := rfl

end Transported

end DifferentialGeometry.Topology.VectorBundle
