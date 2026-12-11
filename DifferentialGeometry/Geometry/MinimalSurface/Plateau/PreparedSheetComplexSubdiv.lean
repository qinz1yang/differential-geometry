module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexFlat
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexTriangle

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology ContDiff NNReal Pointwise

namespace DifferentialGeometry.Geometry

def levelC (b : Bool) : ℝ := if b then 3 / 4 else 1 / 2

theorem levelC_pos (b : Bool) : 0 < levelC b := by
  cases b <;> norm_num [levelC]

theorem levelC_lt_one (b : Bool) : levelC b < 1 := by
  cases b <;> norm_num [levelC]

def levelSet : Set ℂ := {z | triGauge z = 1 / 2 ∨ triGauge z = 3 / 4}

theorem triBoundary_space_eq : triBoundary.space = {z | triGauge z = 1} := by
  rw [← frontier_triSet, convexHull_triVerts, frontier_triSet_eq]

def scaleEquiv (c : ℝ) (hc : c ≠ 0) : ℂ ≃ᵃ[ℝ] ℂ :=
  (LinearEquiv.smulOfNeZero ℝ ℂ c hc).toAffineEquiv

theorem scaleEquiv_image (c : ℝ) (hc : c ≠ 0) (S : Set ℂ) :
    scaleEquiv c hc '' S = c • S := by
  ext x
  simp [scaleEquiv, Set.mem_smul_set]

def famC : (triComplex.faces ⊕ (triBoundary.faces × Bool)) → Set ℂ
  | Sum.inl s => convexHull ℝ (s.1 : Set ℂ)
  | Sum.inr p => levelC p.2 • convexHull ℝ (p.1.1 : Set ℂ)

instance finite_triBoundary_faces : Finite triBoundary.faces :=
  (simplexBoundary_faces_finite triVerts triVerts_indep).to_subtype

theorem famC_isHPolytope (j : triComplex.faces ⊕ (triBoundary.faces × Bool)) :
    IsHPolytope (famC j) := by
  rcases j with s | p
  · exact isHPolytope_convexHull_of_affineIndependent _ (triComplex.indep s.2)
  · have h := isHPolytope_convexHull_of_affineIndependent (p.1.1) (triBoundary.indep p.1.2)
    have h2 := h.image_affineEquiv (scaleEquiv (levelC p.2) (levelC_pos _).ne')
    rwa [scaleEquiv_image] at h2

theorem famC_inr_subset (σ : triBoundary.faces) (b : Bool) :
    famC (Sum.inr (σ, b)) ⊆ {z | triGauge z = levelC b} := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ triBoundary.space :=
    triBoundary.convexHull_subset_space σ.2 hx
  rw [triBoundary_space_eq, mem_ofPred_eq] at hx'
  rw [mem_ofPred_eq, triGauge_smul (levelC_pos b).le, hx', mul_one]

theorem famC_iUnion : (⋃ j, famC j) = triComplex.space := by
  apply Subset.antisymm
  · rw [iUnion_subset_iff]
    rintro (s | p)
    · exact triComplex.convexHull_subset_space s.2
    · intro z hz
      have := famC_inr_subset p.1 p.2 hz
      rw [triComplex_space, mem_ofPred_eq]
      rw [mem_ofPred_eq] at this
      rw [this]
      exact (levelC_lt_one p.2).le
  · intro z hz
    obtain ⟨s, hs, hzs⟩ := triComplex.mem_space_iff.mp hz
    exact mem_iUnion.mpr ⟨Sum.inl ⟨s, hs⟩, hzs⟩

theorem card_le_of_hull_subset {s t : Finset ℂ} (hs : AffineIndependent ℝ ((↑) : s → ℂ))
    (h : convexHull ℝ (s : Set ℂ) ⊆ convexHull ℝ (t : Set ℂ)) : s.card ≤ t.card := by
  refine hs.card_le_card_of_subset_affineSpan ?_
  exact (subset_convexHull ℝ _).trans (h.trans (convexHull_subset_affineSpan _))

theorem exists_subdiv :
    ∃ R : _root_.Geometry.SimplicialComplex ℝ ℂ, R.faces.Finite ∧
      R.space = triComplex.space ∧
      (∀ s ∈ R.faces, s.card = 3 → ∃ t ∈ triComplex.faces, t.card = 3 ∧
        convexHull ℝ (s : Set ℂ) ⊆ convexHull ℝ (t : Set ℂ)) ∧
      (⋃ s ∈ {s ∈ R.faces | convexHull ℝ (s : Set ℂ) ⊆ levelSet},
        convexHull ℝ (s : Set ℂ)) = levelSet ∧
      (∀ b, levelC b • tri ∈ R.vertices) := by
  classical
  obtain ⟨R, hRfin, hRspace, hcover⟩ :=
    exists_simplicialComplex_of_forall_isHPolytope famC famC_isHPolytope
  refine ⟨R, hRfin, hRspace.trans famC_iUnion, ?_, ?_, ?_⟩
  · intro s hs hc
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hx : s.centroid ℝ id ∈ Analysis.Convex.openSimplex s := centroid_mem_openSimplex hne
    have hxR : s.centroid ℝ id ∈ R.space :=
      R.convexHull_subset_space hs (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull s hx)
    rw [hRspace, mem_iUnion] at hxR
    obtain ⟨j, hj⟩ := hxR
    have hj' := hj
    rw [hcover j, mem_iUnion₂] at hj'
    obtain ⟨s', ⟨hs', hsub⟩, hxs'⟩ := hj'
    have hss' : s ⊆ s' := face_subset_of_mem_openSimplex_of_mem_convexHull R hs hs' hx hxs'
    have hhull : convexHull ℝ (s : Set ℂ) ⊆ famC j :=
      (convexHull_mono (Finset.coe_subset.mpr hss')).trans hsub
    rcases j with u | p
    · have hcard := card_le_of_hull_subset (R.indep hs) hhull
      have h3 : u.1.card ≤ 3 := triComplex_dim_le u.1 u.2
      exact ⟨u.1, u.2, by omega, hhull⟩
    · exfalso
      have hcl : famC (Sum.inr p) =
          convexHull ℝ (((levelC p.2 • p.1.1 : Finset ℂ)) : Set ℂ) := by
        simp only [famC]
        rw [Finset.coe_smul_finset, convexHull_smul]
      rw [hcl] at hhull
      have hcard := card_le_of_hull_subset (R.indep hs) hhull
      have h1 : (levelC p.2 • p.1.1 : Finset ℂ).card ≤ p.1.1.card := by
        rw [Finset.smul_finset_def]
        exact Finset.card_image_le
      have h2 : p.1.1.card < 3 := by
        have hsub := p.1.2.1
        have hne := p.1.2.2.2
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        rw [triVerts_card] at this
        exact this
      omega
  · apply Subset.antisymm
    · exact iUnion₂_subset fun s hs => hs.2
    · intro z hz
      have hb : ∃ b : Bool, triGauge z = levelC b := by
        rcases hz with h | h
        · exact ⟨false, by simp [levelC, h]⟩
        · exact ⟨true, by simp [levelC, h]⟩
      obtain ⟨b, hzb⟩ := hb
      have hcpos := levelC_pos b
      have hin : (levelC b)⁻¹ • z ∈ triBoundary.space := by
        rw [triBoundary_space_eq, mem_ofPred_eq, triGauge_smul (inv_nonneg.mpr hcpos.le),
          hzb, inv_mul_cancel₀ hcpos.ne']
      obtain ⟨σ, hσ, hzσ⟩ := triBoundary.mem_space_iff.mp hin
      have hzf : z ∈ famC (Sum.inr (⟨σ, hσ⟩, b)) :=
        ⟨_, hzσ, by simp only; rw [smul_inv_smul₀ hcpos.ne']⟩
      have hzf' := hzf
      rw [hcover (Sum.inr (⟨σ, hσ⟩, b)), mem_iUnion₂] at hzf'
      obtain ⟨s, ⟨hs, hsub⟩, hzs⟩ := hzf'
      refine mem_iUnion₂.mpr ⟨s, ⟨hs, hsub.trans fun x hx => ?_⟩, hzs⟩
      have := famC_inr_subset ⟨σ, hσ⟩ b hx
      rw [mem_ofPred_eq] at this
      change triGauge x = 1 / 2 ∨ triGauge x = 3 / 4
      cases b
      · left; simpa [levelC] using this
      · right; simpa [levelC] using this
  · intro b
    have hV1 : ({tri} : Finset ℂ) ∈ triBoundary.faces := by
      refine ⟨?_, Finset.singleton_nonempty _, ?_⟩
      · intro v hv
        rw [Finset.mem_singleton] at hv
        simp [triVerts, hv]
      · intro h
        have := congrArg Finset.card h
        rw [triVerts_card] at this
        simp at this
    have hmem : levelC b • tri ∈ famC (Sum.inr (⟨{tri}, hV1⟩, b)) := by
      simp only [famC, Finset.coe_singleton, convexHull_singleton]
      exact ⟨tri, rfl, rfl⟩
    have hmem' := hmem
    rw [hcover (Sum.inr (⟨{tri}, hV1⟩, b)), mem_iUnion₂] at hmem'
    obtain ⟨s, ⟨hs, hsub⟩, hxs⟩ := hmem'
    have hss : (s : Set ℂ) ⊆ {levelC b • tri} := by
      refine (subset_convexHull ℝ _).trans (hsub.trans ?_)
      simp only [famC, Finset.coe_singleton, convexHull_singleton]
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_singleton_iff.mp hy]
      rfl
    have hsne : s.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h] at hxs
      simp at hxs
    have hseq : s = {levelC b • tri} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      obtain ⟨y, hy⟩ := hsne
      have hy' := hss (Finset.mem_coe.mpr hy)
      rw [mem_singleton_iff] at hy'
      refine ⟨hy' ▸ hy, fun x hx => ?_⟩
      have := hss (Finset.mem_coe.mpr hx)
      rwa [mem_singleton_iff] at this
    rw [_root_.Geometry.SimplicialComplex.mem_vertices, ← hseq]
    exact hs

theorem zero_mem_of_mem_hull {s t : Finset ℂ} {ℓ : ℂ →L[ℝ] ℝ}
    (hle : ∀ z, ℓ z ≤ triGauge z) (hv : ∀ v ∈ t, triGauge v = ℓ v)
    (hsub : convexHull ℝ (s : Set ℂ) ⊆ convexHull ℝ (t : Set ℂ))
    (h0 : (0 : ℂ) ∈ convexHull ℝ (s : Set ℂ)) : (0 : ℂ) ∈ s := by
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp h0
  have hℓ : ∀ y ∈ s, ℓ y = triGauge y := fun y hy =>
    (triGauge_eq_on_hull hle hv y (hsub (subset_convexHull ℝ _ hy))).symm
  have hsum : ∑ y ∈ s, w y * ℓ y = 0 := by
    have := congrArg ℓ hwx
    rw [map_sum, map_zero] at this
    simpa only [map_smul, smul_eq_mul] using this
  have hnn : ∀ y ∈ s, 0 ≤ w y * ℓ y := fun y hy =>
    mul_nonneg (hw0 y hy) (by rw [hℓ y hy]; exact triGauge_nonneg y)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  by_contra h0s
  have : ∑ y ∈ s, w y = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    have hy0 : y ≠ 0 := fun h => h0s (h ▸ hy)
    have := hz y hy
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exfalso
      have := triGauge_pos hy0
      rw [← hℓ y hy] at this
      linarith
  rw [hw1] at this
  exact one_ne_zero this

theorem uniqueDiffOn_hull_R {R : _root_.Geometry.SimplicialComplex ℝ ℂ} {s : Finset ℂ}
    (hs : s ∈ R.faces) (hc : s.card = 3) : UniqueDiffOn ℝ (convexHull ℝ (s : Set ℂ)) := by
  refine uniqueDiffOn_convex (convex_convexHull ℝ _) ?_
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have h := (R.indep hs).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by rw [Fintype.card_coe, hc, Complex.finrank_real_complex])
  simpa using h

theorem subdiv_smooth {R : _root_.Geometry.SimplicialComplex ℝ ℂ}
    (hRs : ∀ s ∈ R.faces, s.card = 3 → ∃ t ∈ triComplex.faces, t.card = 3 ∧
      convexHull ℝ (s : Set ℂ) ⊆ convexHull ℝ (t : Set ℂ)) :
    ∀ s ∈ R.faces, s.card = 3 →
      ContDiffOn ℝ ∞ radialGrid (convexHull ℝ (s : Set ℂ) \ (s : Set ℂ)) := by
  intro s hs hc
  obtain ⟨t, ht, htc, hsub⟩ := hRs s hs hc
  obtain ⟨-, ℓ, hle, hv⟩ := face_sector_data ht htc
  refine ((contDiffOn_sectorMap ℓ).mono ?_).congr ?_
  · rintro z ⟨hzc, hzs⟩ hz0
    rw [hz0] at hzc hzs
    exact hzs (Finset.mem_coe.mpr (zero_mem_of_mem_hull hle hv hsub hzc))
  · intro z hz
    exact radialGrid_eqOn_sector hle hv (hsub hz.1)

theorem subdiv_rank {R : _root_.Geometry.SimplicialComplex ℝ ℂ}
    (hRs : ∀ s ∈ R.faces, s.card = 3 → ∃ t ∈ triComplex.faces, t.card = 3 ∧
      convexHull ℝ (s : Set ℂ) ⊆ convexHull ℝ (t : Set ℂ)) :
    ∀ s ∈ R.faces, s.card = 3 → ∀ z ∈ convexHull ℝ (s : Set ℂ) \ (s : Set ℂ),
      Function.Injective (fderivWithin ℝ radialGrid (convexHull ℝ (s : Set ℂ)) z) := by
  intro s hs hc z hz
  obtain ⟨t, ht, htc, hsub⟩ := hRs s hs hc
  obtain ⟨-, ℓ, hle, hv⟩ := face_sector_data ht htc
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz.2 (Finset.mem_coe.mpr (zero_mem_of_mem_hull hle hv hsub hz.1))
  have hℓz : 0 < ℓ z := (triGauge_eq_on_hull hle hv z (hsub hz.1)) ▸ triGauge_pos hz0
  have heq : EqOn radialGrid (sectorMap ℓ) (convexHull ℝ (s : Set ℂ)) :=
    fun x hx => radialGrid_eqOn_sector hle hv (hsub hx)
  rw [fderivWithin_congr heq (heq hz.1),
    DifferentiableAt.fderivWithin ((contDiffAt_sectorMap ℓ hz0).differentiableAt (by simp))
      (uniqueDiffOn_hull_R hs hc z hz.1)]
  exact injective_fderiv_sectorMap ℓ hℓz

theorem subdiv_dim_le (R : _root_.Geometry.SimplicialComplex ℝ ℂ) :
    ∀ s ∈ R.faces, s.card ≤ 3 := by
  intro s hs
  have h := (R.indep hs).card_le_finrank_succ
  have h2 := (Submodule.finrank_le (vectorSpan ℝ (range ((↑) : s → ℂ)))).trans_eq
    Complex.finrank_real_complex
  rw [Fintype.card_coe] at h
  omega

end DifferentialGeometry.Geometry
