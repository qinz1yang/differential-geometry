module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedModelTable
public import DifferentialGeometry.Geometry.Collapse.Fibration.StagePlaneData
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

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem augDeriv_injective (Pc : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E)
    (Tint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (hPc : ∀ v, Pc (Tint v) = v)
    (Tb : κ → E →L[ℝ] ℝ × ℝ) : Function.Injective (augDeriv Tint Tb) := by
  let R : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] E := Pc.comp augIntProjCLM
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

end Own

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem blockRestrict_disjSum_augDeriv (s : Finset ι)
    (Tint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (hfix : ∀ v, DifferentialGeometry.Geometry.Metric.blockRestrict s (Tint v) = Tint v)
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (v : E) :
    DifferentialGeometry.Geometry.Metric.blockRestrict (s.disjSum Finset.univ) (augDeriv Tint Tb v) = augDeriv Tint Tb v := by
  have hfix' : ∀ y, DifferentialGeometry.Geometry.Metric.blockRestrict (s.disjSum Finset.univ) (augDeriv Tint Tb y) =
      augDeriv Tint Tb y := by
    intro y
    refine PiLp.ext fun t => ?_
    rw [DifferentialGeometry.Geometry.Metric.blockRestrict_apply]
    rcases t with i | b
    · by_cases hi : i ∈ s
      · rw [ite_eq_left (Finset.inl_mem_disjSum.mpr hi)]
      · rw [ite_eq_right (fun h => hi (Finset.inl_mem_disjSum.mp h)), augDeriv_apply_inl]
        have h := congrArg (fun z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) => z i) (hfix y)
        simp only [DifferentialGeometry.Geometry.Metric.blockRestrict_apply, ite_eq_right hi] at h
        exact h
    · rw [ite_eq_left (Finset.inr_mem_disjSum.mpr (Finset.mem_univ b))]
  have h := DifferentialGeometry.Analysis.clm_mvfderiv_eq_of_eventually_eq
    (I := 𝓘(ℝ, E)) (M := E) (DifferentialGeometry.Geometry.Metric.blockRestrict (s.disjSum Finset.univ))
    (f := (augDeriv Tint Tb : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)))
    (x := (0 : E)) (Filter.Eventually.of_forall hfix') v
  have hfderiv : fderiv ℝ (fun y => augDeriv Tint Tb y) (0 : E) =
      augDeriv Tint Tb := (augDeriv Tint Tb).fderiv
  rw [mvfderiv_eq_fderiv, hfderiv] at h
  change DifferentialGeometry.Geometry.Metric.blockRestrict (s.disjSum Finset.univ) ((augDeriv Tint Tb) v) =
    (augDeriv Tint Tb) v at h
  exact h

end Restrict

section Functionals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι]
  [Fintype κ] [DecidableEq κ]

theorem blockMarkerCLM_inl_augDeriv (Tint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (t : ι) (v : E) :
    blockMarkerCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) (augDeriv Tint Tb v) =
      (Tint v t).snd := by
  rw [blockMarkerCLM_apply, augDeriv_apply_inl]

theorem blockProjCLM_inl_augDeriv (Tint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (t : ι) (v : E) :
    blockProjCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) (augDeriv Tint Tb v) =
      Tint v t := by
  rw [blockProjCLM_apply, augDeriv_apply_inl]

theorem range_augDeriv_le_ker_marker (Tint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (t : ι) (h : ∀ v, (Tint v t).snd = 0) :
    LinearMap.range (augDeriv Tint Tb : E →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) ≤
      LinearMap.ker ((blockMarkerCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] ℝ) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →ₗ[ℝ] ℝ) := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker]
  change blockMarkerCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) (augDeriv Tint Tb v) = 0
  rw [blockMarkerCLM_inl_augDeriv]
  exact h v

theorem range_augDeriv_le_ker_block (Tint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (t : ι) (h : ∀ v, Tint v t = 0) :
    LinearMap.range (augDeriv Tint Tb : E →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) ≤
      LinearMap.ker ((blockProjCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] WithLp 2 (ℝ² × ℝ)) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  rintro _ ⟨v, rfl⟩
  exact LinearMap.mem_ker.mpr
    ((blockProjCLM_inl_augDeriv Tint Tb t v).trans (h v))

end Functionals

section Dimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem augmented_plane_dimension
    (Kint : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (J : Set κ) (Φb : κ → E → ℝ × ℝ) {z : E}
    (Pc : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E) (hPc : ∀ u, Pc ((Kint ∘ Φint) u) = u)
    (s : Finset ι) (hQ : ∀ u, DifferentialGeometry.Geometry.Metric.blockRestrict s ((Kint ∘ Φint) u) = (Kint ∘ Φint) u)
    (hint : DifferentiableAt ℝ (Kint ∘ Φint) z) (hb : ∀ b ∈ J, DifferentiableAt ℝ (Φb b) z) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (augmentedPrune Kint ∘
        augmentedModel Φint J Φb) z : E →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²))) =
      Module.finrank ℝ E ∧
    ∀ w ∈ LinearMap.range (fderiv ℝ (augmentedPrune Kint ∘
        augmentedModel Φint J Φb) z : E →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)),
      DifferentialGeometry.Geometry.Metric.blockRestrict (s.disjSum Finset.univ) w = w := by
  rw [fderiv_augmented_pruned Kint hint hb]
  refine ⟨LinearMap.finrank_range_of_inj (augDeriv_injective Pc _ (leftInverse_fderiv Pc hPc hint) _), ?_⟩
  rintro _ ⟨v, rfl⟩
  have hfix : ∀ v, DifferentialGeometry.Geometry.Metric.blockRestrict s (fderiv ℝ (Kint ∘ Φint) z v) =
      fderiv ℝ (Kint ∘ Φint) z v := fun v => by
    have h := DifferentialGeometry.Analysis.clm_mvfderiv_eq_of_eventually_eq
      (I := 𝓘(ℝ, E)) (M := E) (DifferentialGeometry.Geometry.Metric.blockRestrict s) (f := fun y => (Kint ∘ Φint) y)
      (x := z) (Filter.Eventually.of_forall hQ) v
    rw [mvfderiv_eq_fderiv] at h
    change DifferentialGeometry.Geometry.Metric.blockRestrict s ((fderiv ℝ (Kint ∘ Φint) z) v) =
      (fderiv ℝ (Kint ∘ Φint) z) v at h
    exact h
  exact blockRestrict_disjSum_augDeriv s _ hfix _ v

end Dimension

end DifferentialGeometry.Geometry.Collapse
