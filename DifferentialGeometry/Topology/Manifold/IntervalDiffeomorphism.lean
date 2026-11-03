module

public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace Diffeomorph

variable {a b : ℝ} [Fact (a < b)]

noncomputable def of_image_Icc (D : ℝ ≃ₘ[ℝ] ℝ) (h : D '' Icc a b = Icc a b) :
    Diffeomorph (𝓡∂ 1) (𝓡∂ 1) (Icc a b) (Icc a b) ∞ := by
  let H := (D.toHomeomorph.image (Icc a b)).trans (Homeomorph.setCongr h)
  have hval (t : Icc a b) : (H t).val = D t.val := rfl
  have hival (t : Icc a b) : (H.symm t).val = D.symm t.val := by
    apply D.injective
    change D (H.symm t).val = D (D.symm t.val)
    rw [← hval, Homeomorph.apply_symm_apply, D.apply_symm_apply]
  refine ⟨H.toEquiv, ?_, ?_⟩
  · apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    refine ⟨H.continuous, ?_⟩
    exact D.contMDiff.comp contMDiff_subtypeVal_Icc
  · apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    refine ⟨H.symm.continuous, ?_⟩
    exact (D.symm.contMDiff.comp contMDiff_subtypeVal_Icc).congr hival

theorem of_image_Icc_apply (D : ℝ ≃ₘ[ℝ] ℝ) (h : D '' Icc a b = Icc a b) (t : Icc a b) :
    (of_image_Icc D h t).val = D t.val := rfl

end Diffeomorph
