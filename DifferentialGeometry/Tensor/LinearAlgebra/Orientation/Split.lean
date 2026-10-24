import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false
noncomputable section

open Function Module

namespace DifferentialGeometry.Tensor.LinearAlgebra

variable {F V E : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup E] [Module ℝ E] {ιF ιV ιE : Type*}

private theorem prod_toMatrix_eq_fromBlocks [DecidableEq ιF]
    (bF : Basis ιF ℝ F) (bV bV' : Basis ιV ℝ V) :
    (bF.prod bV).toMatrix (bF.prod bV') = Matrix.fromBlocks 1 0 0 (bV.toMatrix bV') := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Basis.toMatrix_apply, Basis.prod_repr_inl, Basis.prod_repr_inr, Basis.prod_apply,
      Matrix.one_apply, Finsupp.single_apply, eq_comm]

private theorem orientation_cases_of_neg {X : Type*} [AddCommGroup X] [Module ℝ X]
    {o p q : Orientation ℝ X ιE} (hq : q = -p) (hop : o = p ∨ o = -p) :
    (p = o ↔ ¬ q = o) := by
  rw [hq]
  rcases hop with h | h
  · subst h
    exact ⟨fun _ h' => Module.Ray.ne_neg_self o h'.symm, fun _ => rfl⟩
  · subst h
    refine ⟨fun h' => absurd h' (Module.Ray.ne_neg_self p), fun h' => absurd rfl h'⟩

private def splitFrame (bF : Basis ιF ℝ F) (bV : Basis ιV ℝ V) (σ : ιF ⊕ ιV ≃ ιE)
    (L : (F × V) ≃ₗ[ℝ] E) : Basis ιE ℝ E :=
  ((bF.prod bV).reindex σ).map L

variable [Fintype ιV] [DecidableEq ιV] [Fintype ιE] [DecidableEq ιE]

private theorem splitFrame_det (bF : Basis ιF ℝ F) (bV bV' : Basis ιV ℝ V)
    (σ : ιF ⊕ ιV ≃ ιE) (L : (F × V) ≃ₗ[ℝ] E) :
    (splitFrame bF bV σ L).det (splitFrame bF bV' σ L) = bV.det bV' := by
  classical
  let _ : Fintype ιF := by
    let _ : Fintype (ιF ⊕ ιV) := Fintype.ofEquiv ιE σ.symm
    exact Fintype.ofInjective (Sum.inl : ιF → ιF ⊕ ιV) Sum.inl_injective
  rw [splitFrame, Basis.det_map]
  have h1 : (L.symm ∘ ⇑(splitFrame bF bV' σ L)) = ⇑((bF.prod bV').reindex σ) := by
    funext i
    simp [splitFrame]
  rw [h1, Basis.det_reindex]
  have h2 : (⇑((bF.prod bV').reindex σ) ∘ ⇑σ) = ⇑(bF.prod bV') := by
    funext i
    simp
  rw [h2, Basis.det_apply, Basis.det_apply, prod_toMatrix_eq_fromBlocks,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

open Classical in
private def splitOrientationAux (bF : Basis ιF ℝ F) (bV : Basis ιV ℝ V)
    (σ : ιF ⊕ ιV ≃ ιE) (L : (F × V) ≃ₗ[ℝ] E) (oE : Orientation ℝ E ιE) :
    Orientation ℝ V ιV :=
  if (splitFrame bF bV σ L).orientation = oE then bV.orientation else -bV.orientation

private theorem splitOrientationAux_basis_independent (bF : Basis ιF ℝ F)
    (bV bV' : Basis ιV ℝ V) (σ : ιF ⊕ ιV ≃ ιE) (L : (F × V) ≃ₗ[ℝ] E)
    (oE : Orientation ℝ E ιE) :
    splitOrientationAux bF bV σ L oE = splitOrientationAux bF bV' σ L oE := by
  classical
  have hdet := splitFrame_det bF bV bV' σ L
  have hne : bV.det bV' ≠ 0 := (bV.isUnit_det bV').ne_zero
  unfold splitOrientationAux
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hV : bV'.orientation = -bV.orientation := by
      rw [← Basis.orientation_ne_iff_eq_neg]
      intro h
      rw [eq_comm, Basis.orientation_eq_iff_det_pos] at h
      exact lt_asymm hneg h
    have hE : (splitFrame bF bV' σ L).orientation =
        -(splitFrame bF bV σ L).orientation := by
      rw [← Basis.orientation_ne_iff_eq_neg]
      intro h
      rw [eq_comm, Basis.orientation_eq_iff_det_pos, hdet] at h
      exact lt_asymm hneg h
    have hiff := orientation_cases_of_neg hE
      ((splitFrame bF bV σ L).orientation_eq_or_eq_neg oE)
    by_cases h : (splitFrame bF bV σ L).orientation = oE
    · rw [ite_eq_left h, ite_eq_right (hiff.mp h), hV]
      exact (neg_neg bV.orientation).symm
    · have h' : (splitFrame bF bV' σ L).orientation = oE := by
        by_contra h''
        exact h (hiff.mpr h'')
      rw [ite_eq_right h, ite_eq_left h', hV]
  · have hV : bV.orientation = bV'.orientation := (Basis.orientation_eq_iff_det_pos _ _).mpr hpos
    have hE : (splitFrame bF bV σ L).orientation = (splitFrame bF bV' σ L).orientation :=
      (Basis.orientation_eq_iff_det_pos _ _).mpr (hdet ▸ hpos)
    rw [hE, hV]

private theorem splitOrientationAux_eq_iff {bF : Basis ιF ℝ F} (bV : Basis ιV ℝ V)
    {b : Basis ιV ℝ V} {σ : ιF ⊕ ιV ≃ ιE} {L : (F × V) ≃ₗ[ℝ] E}
    {oE : Orientation ℝ E ιE} :
    b.orientation = splitOrientationAux bF bV σ L oE ↔
      (splitFrame bF b σ L).orientation = oE := by
  classical
  rw [splitOrientationAux_basis_independent bF bV b σ L oE]
  unfold splitOrientationAux
  by_cases h : (splitFrame bF b σ L).orientation = oE
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun h' => absurd h' (Module.Ray.ne_neg_self b.orientation), fun h' => absurd h' h⟩

theorem existsUnique_splitInducedOrientation {bF : Basis ιF ℝ F} {σ : ιF ⊕ ιV ≃ ιE}
    {L : (F × V) ≃ₗ[ℝ] E} {oE : Orientation ℝ E ιE}
    (bV : Basis ιV ℝ V) (hV : Module.finrank ℝ V = Fintype.card ιV) :
    ∃! oV : Orientation ℝ V ιV, ∀ b : Basis ιV ℝ V,
      b.orientation = oV ↔ (((bF.prod b).reindex σ).map L).orientation = oE := by
  classical
  let oV := splitOrientationAux bF bV σ L oE
  refine ⟨oV, fun b => splitOrientationAux_eq_iff bV, ?_⟩
  intro o ho
  have hbV := ho bV
  have hiff : bV.orientation = o ↔ bV.orientation = oV :=
    hbV.trans (splitOrientationAux_eq_iff bV).symm
  by_cases h : bV.orientation = oV
  · exact ((hiff.mpr h).symm.trans h)
  · have ho' : bV.orientation ≠ o := fun h' => h (hiff.mp h')
    let : FiniteDimensional ℝ V := bV.finiteDimensional_of_finite
    have hne : bV.orientation ≠ oV := h
    rw [Orientation.ne_iff_eq_neg _ _ hV.symm] at ho' hne
    have ho'' : o = -bV.orientation := by
      simpa only [neg_neg] using (congrArg Neg.neg ho').symm
    have hne' : -bV.orientation = oV := by
      simpa only [neg_neg] using congrArg Neg.neg hne
    exact ho''.trans hne'

end DifferentialGeometry.Tensor.LinearAlgebra
