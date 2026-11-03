module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

open Module
open scoped RealInnerProductSpace

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_linearIsometryEquiv_unit {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ e : E ≃ₗᵢ[ℝ] E, e u = v := by
  classical
  have hu_ne : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; exact one_ne_zero hu.symm
  have : Nontrivial E := nontrivial_of_ne u 0 hu_ne
  have hn : 0 < finrank ℝ E := finrank_pos
  let i0 : Fin (finrank ℝ E) := ⟨0, hn⟩
  have card_eq : finrank ℝ E = Fintype.card (Fin (finrank ℝ E)) :=
    (Fintype.card_fin _).symm
  have hsingle : ∀ (w : E), ‖w‖ = 1 →
      Orthonormal ℝ (({i0} : Set (Fin (finrank ℝ E))).domRestrict (fun _ => w)) := by
    intro w hw
    have : Subsingleton ↥({i0} : Set (Fin (finrank ℝ E))) :=
      ⟨fun a b => Subtype.ext
        ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)⟩
    rw [orthonormal_iff_ite]
    intro i j
    rw [Subsingleton.elim i j, ite_eq_left rfl]
    change inner ℝ w w = 1
    rw [real_inner_self_eq_norm_mul_norm, hw, mul_one]
  obtain ⟨bu, hbu⟩ :=
    (hsingle u hu).exists_orthonormalBasis_extension_of_card_eq card_eq
  obtain ⟨bv, hbv⟩ :=
    (hsingle v hv).exists_orthonormalBasis_extension_of_card_eq card_eq
  have hbu0 : bu i0 = u := hbu i0 (by simp)
  have hbv0 : bv i0 = v := hbv i0 (by simp)
  refine ⟨bu.equiv bv (Equiv.refl (Fin (finrank ℝ E))), ?_⟩
  calc bu.equiv bv (Equiv.refl (Fin (finrank ℝ E))) u
      = bu.equiv bv (Equiv.refl (Fin (finrank ℝ E))) (bu i0) := by rw [hbu0]
    _ = bv ((Equiv.refl (Fin (finrank ℝ E))) i0) := by
          rw [OrthonormalBasis.equiv_apply_basis]
    _ = bv i0 := by rw [Equiv.refl_apply]
    _ = v := hbv0


theorem exists_linearIsometryEquiv_apply_eq_of_det_pos
    (h : 2 ≤ finrank ℝ E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ A : E ≃ₗᵢ[ℝ] E, A u = v ∧ 0 < LinearMap.det (A.toLinearEquiv : E →ₗ[ℝ] E) := by
  classical
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_unit hu hv
  by_cases hpos : 0 < LinearMap.det (e.toLinearEquiv : E →ₗ[ℝ] E)
  · exact ⟨e, he, hpos⟩
  · have hv_ne : v ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hv
      exact one_ne_zero hv.symm
    have hdim : 0 < finrank ℝ (ℝ ∙ v)ᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ) (E := E) (ℝ ∙ v)
      rw [finrank_span_singleton hv_ne] at hsum
      omega
    obtain ⟨w₀, hw₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim
    let w : E := w₀
    have hw_ne : w ≠ 0 := fun hzero => hw₀ (Subtype.ext hzero)
    have hwv : inner ℝ w v = 0 := by
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp w₀.property
    have hvK : v ∈ (ℝ ∙ w)ᗮ :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr (by
        simpa only [real_inner_comm] using hwv)
    let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ w)ᗮ.reflection
    have hRv : R v = v := Submodule.reflection_mem_subspace_eq_self hvK
    have hdetR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
      change LinearMap.det ((ℝ ∙ w)ᗮ.reflection.toLinearMap) = -1
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton hw_ne]
      norm_num
    have hdet_ne : LinearMap.det (e.toLinearEquiv : E →ₗ[ℝ] E) ≠ 0 :=
      (e.toLinearEquiv.isUnit_det').ne_zero
    have hneg : LinearMap.det (e.toLinearEquiv : E →ₗ[ℝ] E) < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) hdet_ne
    refine ⟨R * e, ?_, ?_⟩
    · change R (e u) = v
      rw [he, hRv]
    · rw [show ((R * e).toLinearEquiv : E →ₗ[ℝ] E) =
          R.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.toLinearMap by rfl,
        LinearMap.det_comp, hdetR]
      linarith

end DifferentialGeometry
