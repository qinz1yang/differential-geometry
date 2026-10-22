import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedCloudKernel
import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockProfile

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def bmConst_BAUGC : ℝ :=
  Classical.choose exists_boundaryBlock_derivative_bounds

theorem one_le_bmConst_BAUGC : 1 ≤ bmConst_BAUGC :=
  (Classical.choose_spec exists_boundaryBlock_derivative_bounds).1

theorem norm_fderiv_boundaryBlock_le_bmConst_BAUGC (t : ℝ) :
    ‖fderiv ℝ boundaryBlock t‖ ≤ bmConst_BAUGC :=
  (Classical.choose_spec exists_boundaryBlock_derivative_bounds).2.1 t

theorem norm_fderiv_fderiv_boundaryBlock_le_bmConst_BAUGC (t : ℝ) :
    ‖fderiv ℝ (fderiv ℝ boundaryBlock) t‖ ≤ bmConst_BAUGC :=
  (Classical.choose_spec exists_boundaryBlock_derivative_bounds).2.2 t

section Own

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem leftInverse_fderiv_BAUGC (P : F →L[ℝ] E) {Φ : E → F} (hP : ∀ u, P (Φ u) = u) {u : E}
    (hΦ : DifferentiableAt ℝ Φ u) (v : E) : P (fderiv ℝ Φ u v) = v := by
  have hcomp : (fun z => P (Φ z)) = id := funext hP
  have h := fderiv_comp u P.differentiableAt hΦ
  rw [ContinuousLinearMap.fderiv] at h
  have h2 : fderiv ℝ (fun z => P (Φ z)) u = ContinuousLinearMap.id ℝ E := by
    rw [hcomp]
    exact fderiv_id
  have h3 : (P.comp (fderiv ℝ Φ u)) v = v := by
    rw [← h]
    change fderiv ℝ (fun z => P (Φ z)) u v = v
    rw [h2]
    rfl
  exact h3

theorem clm_fderiv_of_fixed_BAUGC (L : F →L[ℝ] F) {Φ : E → F} (hfix : ∀ u, L (Φ u) = Φ u) {u : E}
    (hΦ : DifferentiableAt ℝ Φ u) (v : E) : L (fderiv ℝ Φ u v) = fderiv ℝ Φ u v := by
  have h := L.hasFDerivAt.comp u hΦ.hasFDerivAt
  have hcomp : (L ∘ Φ) = Φ := funext hfix
  rw [hcomp] at h
  have h2 := h.fderiv
  calc L (fderiv ℝ Φ u v) = (L.comp (fderiv ℝ Φ u)) v := rfl
    _ = fderiv ℝ Φ u v := by rw [← h2]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem augDeriv_injective_BAUGC (Pc : BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E)
    (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²)) (hPc : ∀ v, Pc (Tint v) = v)
    (Tb : κ → E →L[ℝ] ℝ × ℝ) : Function.Injective (augDeriv_BAUGC Tint Tb) := by
  intro v w h
  have hc := augIntProj_comp_augDeriv_BAUGC Tint Tb
  have hv : Pc (augIntProjCLM_BAUGC (augDeriv_BAUGC Tint Tb v)) = v := by
    rw [← ContinuousLinearMap.comp_apply augIntProjCLM_BAUGC, hc, hPc]
  have hw : Pc (augIntProjCLM_BAUGC (augDeriv_BAUGC Tint Tb w)) = w := by
    rw [← ContinuousLinearMap.comp_apply augIntProjCLM_BAUGC, hc, hPc]
  rw [← hv, ← hw, h]

theorem finrank_range_augDeriv_BAUGC
    (Pc : BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E) (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²))
    (hPc : ∀ v, Pc (Tint v) = v) (Tb : κ → E →L[ℝ] ℝ × ℝ) :
    Module.finrank ℝ (LinearMap.range (augDeriv_BAUGC Tint Tb :
      E →ₗ[ℝ] BlockSpace (fun _ : ι ⊕ κ => ℝ²))) = Module.finrank ℝ E :=
  LinearMap.finrank_range_of_inj (augDeriv_injective_BAUGC Pc Tint hPc Tb)

end Own

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem blockRestrict_disjSum_augDeriv_BAUGC (s : Finset ι)
    (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²)) (hfix : ∀ v, blockRestrict s (Tint v) = Tint v)
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (v : E) :
    blockRestrict (s.disjSum Finset.univ) (augDeriv_BAUGC Tint Tb v) = augDeriv_BAUGC Tint Tb v := by
  refine PiLp.ext fun t => ?_
  rw [blockRestrict_apply]
  rcases t with i | b
  · by_cases hi : i ∈ s
    · rw [ite_eq_left (Finset.inl_mem_disjSum.mpr hi)]
    · rw [ite_eq_right (fun h => hi (Finset.inl_mem_disjSum.mp h)), augDeriv_apply_inl_BAUGC]
      have h := congrArg (fun z : BlockSpace (fun _ : ι => ℝ²) => z i) (hfix v)
      simp only [blockRestrict_apply, ite_eq_right hi] at h
      exact h
  · rw [ite_eq_left (Finset.inr_mem_disjSum.mpr (Finset.mem_univ b))]

end Restrict

section Normal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_orthogonal_starProjection_le_BAUGC (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (y w : H) (hw : w ∈ K) : ‖Kᗮ.starProjection y‖ ≤ ‖y - w‖ := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, fun _ ⟨_, hz⟩ => hz ▸ norm_nonneg _⟩ (⟨w, hw⟩ : K)

end Normal

section Functionals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι]
  [Fintype κ] [DecidableEq κ]

theorem blockMarkerCLM_inl_augDeriv_BAUGC (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (t : ι) (v : E) :
    blockMarkerCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) (augDeriv_BAUGC Tint Tb v) =
      (Tint v t).snd := by
  rw [blockMarkerCLM_apply, augDeriv_apply_inl_BAUGC]

theorem blockProjCLM_inl_augDeriv_BAUGC (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (t : ι) (v : E) :
    blockProjCLM_PLN (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) (augDeriv_BAUGC Tint Tb v) =
      Tint v t := by
  rw [blockProjCLM_apply_PLN, augDeriv_apply_inl_BAUGC]

theorem range_augDeriv_le_ker_marker_BAUGC (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (t : ι) (h : ∀ v, (Tint v t).snd = 0) :
    LinearMap.range (augDeriv_BAUGC Tint Tb : E →ₗ[ℝ] BlockSpace (fun _ : ι ⊕ κ => ℝ²)) ≤
      LinearMap.ker ((blockMarkerCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) :
        BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] ℝ) : BlockSpace (fun _ : ι ⊕ κ => ℝ²) →ₗ[ℝ] ℝ) := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker]
  change blockMarkerCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) (augDeriv_BAUGC Tint Tb v) = 0
  rw [blockMarkerCLM_inl_augDeriv_BAUGC]
  exact h v

theorem range_augDeriv_le_ker_block_BAUGC (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (t : ι) (h : ∀ v, Tint v t = 0) :
    LinearMap.range (augDeriv_BAUGC Tint Tb : E →ₗ[ℝ] BlockSpace (fun _ : ι ⊕ κ => ℝ²)) ≤
      LinearMap.ker ((blockProjCLM_PLN (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) :
        BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] WithLp 2 (ℝ² × ℝ)) :
          BlockSpace (fun _ : ι ⊕ κ => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  rintro _ ⟨v, rfl⟩
  exact LinearMap.mem_ker.mpr
    ((blockProjCLM_inl_augDeriv_BAUGC Tint Tb t v).trans (h v))

end Functionals

section Dimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem augmented_plane_dimension_BAUGC
    (Kint : BlockSpace (fun _ : ι => ℝ²) →L[ℝ] BlockSpace (fun _ : ι => ℝ²))
    (Φint : E → BlockSpace (fun _ : ι => ℝ²)) (J : Set κ) (Φb : κ → E → ℝ × ℝ) {z : E}
    (Pc : BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E) (hPc : ∀ u, Pc ((Kint ∘ Φint) u) = u)
    (s : Finset ι) (hQ : ∀ u, blockRestrict s ((Kint ∘ Φint) u) = (Kint ∘ Φint) u)
    (hint : DifferentiableAt ℝ (Kint ∘ Φint) z) (hb : ∀ b ∈ J, DifferentiableAt ℝ (Φb b) z) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (augmentedPrune_BAUGC Kint ∘
        augmentedModel_BAUGC Φint J Φb) z : E →ₗ[ℝ] BlockSpace (fun _ : ι ⊕ κ => ℝ²))) =
      Module.finrank ℝ E ∧
    ∀ w ∈ LinearMap.range (fderiv ℝ (augmentedPrune_BAUGC Kint ∘
        augmentedModel_BAUGC Φint J Φb) z : E →ₗ[ℝ] BlockSpace (fun _ : ι ⊕ κ => ℝ²)),
      blockRestrict (s.disjSum Finset.univ) w = w := by
  rw [fderiv_augmented_pruned_BAUGC Kint hint hb]
  refine ⟨finrank_range_augDeriv_BAUGC Pc _ (leftInverse_fderiv_BAUGC Pc hPc hint) _, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact blockRestrict_disjSum_augDeriv_BAUGC s _
    (clm_fderiv_of_fixed_BAUGC (blockRestrict s) hQ hint) _ v

end Dimension

end DifferentialGeometry.Geometry.Collapse
