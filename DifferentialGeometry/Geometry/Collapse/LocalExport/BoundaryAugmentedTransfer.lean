module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedModelTable
public import DifferentialGeometry.Geometry.Fibration.StagePlaneData
public import DifferentialGeometry.Analysis.Calculus.FDeriv.Fixed
public import DifferentialGeometry.Analysis.Calculus.FDeriv.LeftInverse

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology ContDiff Manifold

open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def bmConst : ℝ :=
  Classical.choose exists_boundaryBlock_derivative_bounds

theorem one_le_bmConst : 1 ≤ bmConst :=
  (Classical.choose_spec exists_boundaryBlock_derivative_bounds).1

theorem norm_fderiv_boundaryBlock_le_bmConst (t : ℝ) :
    ‖fderiv ℝ boundaryBlock t‖ ≤ bmConst :=
  (Classical.choose_spec exists_boundaryBlock_derivative_bounds).2.1 t

theorem norm_fderiv_fderiv_boundaryBlock_le_bmConst (t : ℝ) :
    ‖fderiv ℝ (fderiv ℝ boundaryBlock) t‖ ≤ bmConst :=
  (Classical.choose_spec exists_boundaryBlock_derivative_bounds).2.2 t

section Own

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private theorem fromTangentSpace_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (x v : G) : NormedSpace.fromTangentSpace (𝕜 := ℝ) x v = v := rfl

theorem leftInverse_fderiv (P : F →L[ℝ] E) {Φ : E → F} (hP : ∀ u, P (Φ u) = u) {u : E}
    (hΦ : DifferentiableAt ℝ Φ u) (v : E) : P (fderiv ℝ Φ u v) = v := by
  have h := ContinuousLinearMap.comp_fderiv_eq_id_of_comp_eq_id P hP hΦ
  exact congrArg (fun L : E →L[ℝ] E => L v) h

theorem clm_fderiv_of_fixed (L : F →L[ℝ] F) {Φ : E → F} (hfix : ∀ u, L (Φ u) = Φ u) {u : E}
    (hΦ : DifferentiableAt ℝ Φ u) (v : E) : L (fderiv ℝ Φ u v) = fderiv ℝ Φ u v := by
  have _ := hΦ
  have heq : (fun y => L (Φ y)) =ᶠ[𝓝 u] Φ := Filter.Eventually.of_forall hfix
  have h := DifferentialGeometry.Analysis.clm_mvfderiv_eq_of_eventually_eq
    (I := 𝓘(ℝ, E)) (M := E) L heq v
  rw [mvfderiv_eq_fderiv] at h
  change L ((fderiv ℝ Φ u) v) = (fderiv ℝ Φ u) v at h
  exact h

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem augDeriv_injective (Pc : BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E)
    (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²)) (hPc : ∀ v, Pc (Tint v) = v)
    (Tb : κ → E →L[ℝ] ℝ × ℝ) : Function.Injective (augDeriv Tint Tb) := by
  let R : BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] E := Pc.comp augIntProjCLM
  have hleft : ∀ v, R (augDeriv Tint Tb v) = v := by
    intro v
    change Pc (augIntProjCLM (augDeriv Tint Tb v)) = v
    rw [← ContinuousLinearMap.comp_apply augIntProjCLM, augIntProj_comp_augDeriv,
      hPc]
  have hcomp := ContinuousLinearMap.comp_fderiv_eq_id_of_comp_eq_id (u := (0 : E)) R hleft
    (augDeriv Tint Tb).differentiableAt
  have hR : R.comp (augDeriv Tint Tb) = ContinuousLinearMap.id ℝ E := by
    simpa only [ContinuousLinearMap.fderiv] using hcomp
  intro v w h
  calc
    v = R (augDeriv Tint Tb v) := (hleft v).symm
    _ = R (augDeriv Tint Tb w) := by rw [h]
    _ = w := hleft w

theorem finrank_range_augDeriv
    (Pc : BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E) (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²))
    (hPc : ∀ v, Pc (Tint v) = v) (Tb : κ → E →L[ℝ] ℝ × ℝ) :
    Module.finrank ℝ (LinearMap.range (augDeriv Tint Tb :
      E →ₗ[ℝ] BlockSpace (fun _ : ι ⊕ κ => ℝ²))) = Module.finrank ℝ E :=
  LinearMap.finrank_range_of_inj (augDeriv_injective Pc Tint hPc Tb)

end Own

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem blockRestrict_disjSum_augDeriv (s : Finset ι)
    (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²)) (hfix : ∀ v, blockRestrict s (Tint v) = Tint v)
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (v : E) :
    blockRestrict (s.disjSum Finset.univ) (augDeriv Tint Tb v) = augDeriv Tint Tb v := by
  have hfix' : ∀ y, blockRestrict (s.disjSum Finset.univ) (augDeriv Tint Tb y) =
      augDeriv Tint Tb y := by
    intro y
    refine PiLp.ext fun t => ?_
    rw [blockRestrict_apply]
    rcases t with i | b
    · by_cases hi : i ∈ s
      · rw [ite_eq_left (Finset.inl_mem_disjSum.mpr hi)]
      · rw [ite_eq_right (fun h => hi (Finset.inl_mem_disjSum.mp h)), augDeriv_apply_inl]
        have h := congrArg (fun z : BlockSpace (fun _ : ι => ℝ²) => z i) (hfix y)
        simp only [blockRestrict_apply, ite_eq_right hi] at h
        exact h
    · rw [ite_eq_left (Finset.inr_mem_disjSum.mpr (Finset.mem_univ b))]
  have h := DifferentialGeometry.Analysis.clm_mvfderiv_eq_of_eventually_eq
    (I := 𝓘(ℝ, E)) (M := E) (blockRestrict (s.disjSum Finset.univ))
    (f := (augDeriv Tint Tb : E →L[ℝ] BlockSpace (fun _ : ι ⊕ κ => ℝ²)))
    (x := (0 : E)) (Filter.Eventually.of_forall hfix') v
  have hfderiv : fderiv ℝ (fun y => augDeriv Tint Tb y) (0 : E) =
      augDeriv Tint Tb := (augDeriv Tint Tb).fderiv
  rw [mvfderiv_eq_fderiv, hfderiv] at h
  change blockRestrict (s.disjSum Finset.univ) ((augDeriv Tint Tb) v) =
    (augDeriv Tint Tb) v at h
  exact h

end Restrict

section Normal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_orthogonal_starProjection_le (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (y w : H) (hw : w ∈ K) : ‖Kᗮ.starProjection y‖ ≤ ‖y - w‖ := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, fun _ ⟨_, hz⟩ => hz ▸ norm_nonneg _⟩ (⟨w, hw⟩ : K)

end Normal

section Functionals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι]
  [Fintype κ] [DecidableEq κ]

theorem blockMarkerCLM_inl_augDeriv (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (t : ι) (v : E) :
    blockMarkerCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) (augDeriv Tint Tb v) =
      (Tint v t).snd := by
  rw [blockMarkerCLM_apply, augDeriv_apply_inl]

theorem blockProjCLM_inl_augDeriv (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (t : ι) (v : E) :
    blockProjCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) (augDeriv Tint Tb v) =
      Tint v t := by
  rw [blockProjCLM_apply, augDeriv_apply_inl]

theorem range_augDeriv_le_ker_marker (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (t : ι) (h : ∀ v, (Tint v t).snd = 0) :
    LinearMap.range (augDeriv Tint Tb : E →ₗ[ℝ] BlockSpace (fun _ : ι ⊕ κ => ℝ²)) ≤
      LinearMap.ker ((blockMarkerCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) :
        BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] ℝ) : BlockSpace (fun _ : ι ⊕ κ => ℝ²) →ₗ[ℝ] ℝ) := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker]
  change blockMarkerCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) (augDeriv Tint Tb v) = 0
  rw [blockMarkerCLM_inl_augDeriv]
  exact h v

theorem range_augDeriv_le_ker_block (Tint : E →L[ℝ] BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (t : ι) (h : ∀ v, Tint v t = 0) :
    LinearMap.range (augDeriv Tint Tb : E →ₗ[ℝ] BlockSpace (fun _ : ι ⊕ κ => ℝ²)) ≤
      LinearMap.ker ((blockProjCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) :
        BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] WithLp 2 (ℝ² × ℝ)) :
          BlockSpace (fun _ : ι ⊕ κ => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  rintro _ ⟨v, rfl⟩
  exact LinearMap.mem_ker.mpr
    ((blockProjCLM_inl_augDeriv Tint Tb t v).trans (h v))

end Functionals

section Dimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem augmented_plane_dimension
    (Kint : BlockSpace (fun _ : ι => ℝ²) →L[ℝ] BlockSpace (fun _ : ι => ℝ²))
    (Φint : E → BlockSpace (fun _ : ι => ℝ²)) (J : Set κ) (Φb : κ → E → ℝ × ℝ) {z : E}
    (Pc : BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E) (hPc : ∀ u, Pc ((Kint ∘ Φint) u) = u)
    (s : Finset ι) (hQ : ∀ u, blockRestrict s ((Kint ∘ Φint) u) = (Kint ∘ Φint) u)
    (hint : DifferentiableAt ℝ (Kint ∘ Φint) z) (hb : ∀ b ∈ J, DifferentiableAt ℝ (Φb b) z) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (augmentedPrune Kint ∘
        augmentedModel Φint J Φb) z : E →ₗ[ℝ] BlockSpace (fun _ : ι ⊕ κ => ℝ²))) =
      Module.finrank ℝ E ∧
    ∀ w ∈ LinearMap.range (fderiv ℝ (augmentedPrune Kint ∘
        augmentedModel Φint J Φb) z : E →ₗ[ℝ] BlockSpace (fun _ : ι ⊕ κ => ℝ²)),
      blockRestrict (s.disjSum Finset.univ) w = w := by
  rw [fderiv_augmented_pruned Kint hint hb]
  refine ⟨finrank_range_augDeriv Pc _ (leftInverse_fderiv Pc hPc hint) _, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact blockRestrict_disjSum_augDeriv s _
    (clm_fderiv_of_fixed (blockRestrict s) hQ hint) _ v

end Dimension

end DifferentialGeometry.Geometry.Collapse
