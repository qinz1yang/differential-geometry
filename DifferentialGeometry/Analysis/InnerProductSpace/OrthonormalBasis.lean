module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem exists_orthonormalBasis_head_eq_normalized
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E} (hv : v ≠ 0) :
    ∃ e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E,
      e ⟨0, Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v, hv⟩⟩ = (‖v‖)⁻¹ • v := by
  classical
  let hpos : 0 < Module.finrank ℝ E :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v, hv⟩
  let e0 : E := (‖v‖)⁻¹ • v
  let f : Fin (Module.finrank ℝ E) → E := fun i => if i = ⟨0, hpos⟩ then e0 else 0
  let s : Set (Fin (Module.finrank ℝ E)) := fun i => i = ⟨0, hpos⟩
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have he0_norm : ‖e0‖ = 1 := by
    dsimp [e0]
    rw [norm_smul]
    have hinv_nonneg : 0 ≤ (‖v‖)⁻¹ := inv_nonneg.mpr (norm_nonneg v)
    rw [Real.norm_of_nonneg hinv_nonneg]
    exact inv_mul_cancel₀ hvnorm
  have he0_inner : Inner.inner ℝ e0 e0 = 1 :=
    inner_self_eq_one_of_norm_eq_one he0_norm
  have horth : Orthonormal ℝ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.2.trans j.2.symm)
    subst j
    have hval : s.domRestrict f i = e0 := by
      change f i = e0
      dsimp [f]
      have hi0 : (i : Fin (Module.finrank ℝ E)) = ⟨0, hpos⟩ := i.2
      rw [ite_eq_left hi0]
    rw [hval]
    simp [he0_norm]
  have hcard : Module.finrank ℝ E = Fintype.card (Fin (Module.finrank ℝ E)) := by
    simp
  obtain ⟨b, hb⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (𝕜 := ℝ) (E := E) (ι := Fin (Module.finrank ℝ E))
      hcard horth
  refine ⟨b, ?_⟩
  have h0 : (⟨0, hpos⟩ : Fin (Module.finrank ℝ E)) ∈ s := rfl
  have hb0 := hb ⟨0, hpos⟩ h0
  simpa [f, e0] using hb0

end DifferentialGeometry.Analysis.InnerProductSpace
