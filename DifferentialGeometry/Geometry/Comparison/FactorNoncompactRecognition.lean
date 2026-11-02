import DifferentialGeometry.Geometry.Comparison.FactorGeometry
import DifferentialGeometry.Geometry.Comparison.NoncompactRecognition
import DifferentialGeometry.Geometry.Comparison.FactorGlobalModels

set_option autoImplicit false

open Set Metric
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace IsometryEquiv

variable {X E Y : Type*} [MetricSpace X] [MetricSpace E] [MetricSpace Y]

private noncomputable def factorIsometryEquivOfFstEq {Z : Type*} [MetricSpace Z]
    (e : X ≃ᵢ WithLp 2 (E × Y)) (F : X ≃ᵢ WithLp 2 (E × Z)) (p : X)
    (hF : ∀ x, (F x).fst = (e x).fst) : Y ≃ᵢ Z := by
  let u := (e p).fst
  let g : {x : X // (e x).fst = u} ≃ᵢ {x : X // (F x).fst = u} :=
    { toFun := fun x => ⟨x.1, by rw [hF x.1]; exact x.2⟩
      invFun := fun x => ⟨x.1, by rw [← hF x.1]; exact x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := fun _ _ => rfl }
  exact (e.l2ProductSlice u).trans (g.trans (F.l2ProductSlice u).symm)

theorem exists_line_or_ray_product_of_noncompact_factor [CompleteSpace X]
    (e : X ≃ᵢ WithLp 2 (E × Y))
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    (hcomp : fourPointComparison 0 (univ : Set X))
    (hdim : dimH (univ : Set Y) ≤ 1) (hnot : ¬ IsCompact (univ : Set Y)) (p : X) :
    (∃ F : X ≃ᵢ WithLp 2 (E × ℝ), (F p).snd = 0 ∧ ∀ x, (F x).fst = (e x).fst) ∨
    (∃ a : ℝ, 0 ≤ a ∧ ∃ F : X ≃ᵢ WithLp 2 (E × Ici (0 : ℝ)),
      ((F p).snd : ℝ) = a ∧ ∀ x, (F x).fst = (e x).fst) := by
  rcases e.exists_product_model_of_dimH_factor_le_one hsegments hcomp hdim p with
    ⟨F, hF⟩ | ⟨F, hF0, hF⟩ | ⟨a, ha, F, hFa, hF⟩ |
      ⟨L, hL, a, ha, F, hFa, hF⟩ | ⟨L, hL, F, hF0, hF⟩
  · let F' : X ≃ᵢ WithLp 2 (E × EuclideanSpace ℝ (Fin 0)) :=
      F.trans (withLpProdUnique 2 E (EuclideanSpace ℝ (Fin 0))).symm
    have hF' : ∀ x, (F' x).fst = (e x).fst := by
      intro x
      simp only [F', IsometryEquiv.trans_apply,
        IsometryEquiv.withLpProdUnique_symm_apply, WithLp.toLp_fst]
      exact hF x
    have hY : Y ≃ᵢ EuclideanSpace ℝ (Fin 0) := factorIsometryEquivOfFstEq e F' p hF'
    have hc : IsCompact (univ : Set Y) := by
      let : CompactSpace Y := hY.symm.toHomeomorph.compactSpace
      exact isCompact_univ
    exact absurd hc hnot
  · exact Or.inl ⟨F, hF0, hF⟩
  · exact Or.inr ⟨a, ha, F, hFa, hF⟩
  · have hY : Y ≃ᵢ Icc (0 : ℝ) L := factorIsometryEquivOfFstEq e F p hF
    have hc : IsCompact (univ : Set Y) := by
      let : CompactSpace Y := hY.symm.toHomeomorph.compactSpace
      exact isCompact_univ
    exact absurd hc hnot
  · let : Fact (0 < L) := ⟨hL⟩
    have hY : Y ≃ᵢ AddCircle L := factorIsometryEquivOfFstEq e F p hF
    have hc : IsCompact (univ : Set Y) := by
      let : CompactSpace Y := hY.symm.toHomeomorph.compactSpace
      exact isCompact_univ
    exact absurd hc hnot

end IsometryEquiv
