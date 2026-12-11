/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.IsomorphicSubdivision
public import DifferentialGeometry.Topology.PiecewiseLinear.Join
public import DifferentialGeometry.Topology.PiecewiseLinear.StellarSphere

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [DecidableEq E] [DecidableEq F] {σ : Finset E}
  (hσ : AffineIndependent ℝ ((↑) : σ → E)) {τ : Finset F}
  (hτ : AffineIndependent ℝ ((↑) : τ → F))

include hσ hτ in
theorem affineIndependent_image_joinFst_union_image_joinSnd :
    AffineIndependent ℝ
      ((↑) : (σ.image (joinFst E F) ∪ τ.image (joinSnd E F) : Finset (E × F × ℝ)) →
        E × F × ℝ) := by
  rcases τ.eq_empty_or_nonempty with hτe | hτne
  · rcases σ.eq_empty_or_nonempty with hσe | hσne
    · rw [hσe, hτe, Finset.image_empty, Finset.image_empty, Finset.union_empty]
      have : IsEmpty {x // x ∈ (∅ : Finset (E × F × ℝ))} := Finset.isEmpty_coe_sort.mpr rfl
      exact affineIndependent_of_subsingleton ℝ _
    · exact joinFaces_indep (simplexComplex σ hσ) (simplexComplex τ hτ)
        ⟨σ, τ, Or.inr ⟨hσne, subset_rfl⟩, Or.inl hτe, Or.inl hσne, rfl⟩
  · rcases σ.eq_empty_or_nonempty with hσe | hσne
    · exact joinFaces_indep (simplexComplex σ hσ) (simplexComplex τ hτ)
        ⟨σ, τ, Or.inl hσe, Or.inr ⟨hτne, subset_rfl⟩, Or.inr hτne, rfl⟩
    · exact joinFaces_indep (simplexComplex σ hσ) (simplexComplex τ hτ)
        ⟨σ, τ, Or.inr ⟨hσne, subset_rfl⟩, Or.inr ⟨hτne, subset_rfl⟩, Or.inl hσne, rfl⟩

theorem image_joinFst_subset_of_subset_union {σ₁ σ₂ : Finset E} {t : Finset (E × F × ℝ)}
    {τ' : Finset F} (h : σ₁.image (joinFst E F) ⊆ t) (ht : t ⊆ σ₂.image (joinFst E F) ∪
      τ'.image (joinSnd E F)) : σ₁ ⊆ σ₂ := by
  intro v hv
  have hmem := ht (h (Finset.mem_image_of_mem _ hv))
  rcases Finset.mem_union.mp hmem with h' | h'
  · obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp h'
    rw [joinFst_injective huv] at hu
    exact hu
  · obtain ⟨w, -, hw⟩ := Finset.mem_image.mp h'
    exact absurd hw (joinFst_ne_joinSnd v w).symm

theorem image_joinSnd_subset_of_subset_union {τ₁ τ₂ : Finset F} {t : Finset (E × F × ℝ)}
    {σ' : Finset E} (h : τ₁.image (joinSnd E F) ⊆ t) (ht : t ⊆ σ'.image (joinFst E F) ∪
      τ₂.image (joinSnd E F)) : τ₁ ⊆ τ₂ := by
  intro w hw
  have hmem := ht (h (Finset.mem_image_of_mem _ hw))
  rcases Finset.mem_union.mp hmem with h' | h'
  · obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h'
    exact absurd hv (joinFst_ne_joinSnd v w)
  · obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp h'
    rw [joinSnd_injective huw] at hu
    exact hu

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem eq_image_filter_union_image_filter {t : Finset (E × F × ℝ)}
    (ht : t ⊆ σ.image (joinFst E F) ∪ τ.image (joinSnd E F)) :
    t = (σ.filter fun v => joinFst E F v ∈ t).image (joinFst E F) ∪
      (τ.filter fun w => joinSnd E F w ∈ t).image (joinSnd E F) := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_union.mp (ht hz) with h | h
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv, hz⟩))
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw, hz⟩))
  · intro hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hv).2
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hw).2

include hσ hτ in
theorem joinComplex_simplexBoundary_simplexBoundary (hσne : σ.Nonempty) (hτne : τ.Nonempty) :
    joinComplex (simplexBoundary σ hσ) (simplexBoundary τ hτ) =
      simplexAvoiding (σ.image (joinFst E F) ∪ τ.image (joinSnd E F))
        (affineIndependent_image_joinFst_union_image_joinSnd hσ hτ)
        {σ.image (joinFst E F), τ.image (joinSnd E F)} := by
  ext t
  rw [mem_joinComplex_faces_iff, mem_simplexAvoiding_faces_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨σ', τ', hσ', hτ', hne, rfl⟩
    have hσ'σ : σ' ⊆ σ := by
      rcases hσ' with rfl | h
      · exact Finset.empty_subset σ
      · exact h.1
    have hτ'τ : τ' ⊆ τ := by
      rcases hτ' with rfl | h
      · exact Finset.empty_subset τ
      · exact h.1
    refine ⟨?_, Finset.union_subset_union (Finset.image_subset_image hσ'σ)
      (Finset.image_subset_image hτ'τ), ?_, ?_⟩
    · rcases hne with h | h
      · exact (h.image _).mono Finset.subset_union_left
      · exact (h.image _).mono Finset.subset_union_right
    · intro h
      have hσσ' : σ ⊆ σ' := image_joinFst_subset_of_subset_union h subset_rfl
      rcases hσ' with rfl | h'
      · exact hσne.ne_empty (Finset.subset_empty.mp hσσ')
      · exact h'.2.2 (Finset.Subset.antisymm h'.1 hσσ')
    · intro h
      have hττ' : τ ⊆ τ' := image_joinSnd_subset_of_subset_union h subset_rfl
      rcases hτ' with rfl | h'
      · exact hτne.ne_empty (Finset.subset_empty.mp hττ')
      · exact h'.2.2 (Finset.Subset.antisymm h'.1 hττ')
  · rintro ⟨htne, ht, hσt, hτt⟩
    refine ⟨σ.filter fun v => joinFst E F v ∈ t, τ.filter fun w => joinSnd E F w ∈ t, ?_, ?_, ?_,
      eq_image_filter_union_image_filter ht⟩
    · rcases (σ.filter fun v => joinFst E F v ∈ t).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Finset.filter_subset _ _, h, fun heq => hσt ?_⟩
        intro z hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
        have hv' : v ∈ σ.filter fun v => joinFst E F v ∈ t := by
          rw [heq]
          exact hv
        exact (Finset.mem_filter.mp hv').2
    · rcases (τ.filter fun w => joinSnd E F w ∈ t).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Finset.filter_subset _ _, h, fun heq => hτt ?_⟩
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        have hw' : w ∈ τ.filter fun w => joinSnd E F w ∈ t := by
          rw [heq]
          exact hw
        exact (Finset.mem_filter.mp hw').2
    · obtain ⟨z, hz⟩ := htne
      rcases Finset.mem_union.mp (ht hz) with h | h
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact Or.inl ⟨v, Finset.mem_filter.mpr ⟨hv, hz⟩⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨hw, hz⟩⟩

include hσ hτ in
theorem joinComplex_simplexBoundary_simplexComplex (hσne : σ.Nonempty) :
    joinComplex (simplexBoundary σ hσ) (simplexComplex τ hτ) =
      simplexAvoiding (σ.image (joinFst E F) ∪ τ.image (joinSnd E F))
        (affineIndependent_image_joinFst_union_image_joinSnd hσ hτ) {σ.image (joinFst E F)} := by
  ext t
  rw [mem_joinComplex_faces_iff, mem_simplexAvoiding_faces_iff]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨σ', τ', hσ', hτ', hne, rfl⟩
    have hσ'σ : σ' ⊆ σ := by
      rcases hσ' with rfl | h
      · exact Finset.empty_subset σ
      · exact h.1
    have hτ'τ : τ' ⊆ τ := by
      rcases hτ' with rfl | h
      · exact Finset.empty_subset τ
      · exact h.2
    refine ⟨?_, Finset.union_subset_union (Finset.image_subset_image hσ'σ)
      (Finset.image_subset_image hτ'τ), ?_⟩
    · rcases hne with h | h
      · exact (h.image _).mono Finset.subset_union_left
      · exact (h.image _).mono Finset.subset_union_right
    · intro h
      have hσσ' : σ ⊆ σ' := image_joinFst_subset_of_subset_union h subset_rfl
      rcases hσ' with rfl | h'
      · exact hσne.ne_empty (Finset.subset_empty.mp hσσ')
      · exact h'.2.2 (Finset.Subset.antisymm h'.1 hσσ')
  · rintro ⟨htne, ht, hσt⟩
    refine ⟨σ.filter fun v => joinFst E F v ∈ t, τ.filter fun w => joinSnd E F w ∈ t, ?_, ?_, ?_,
      eq_image_filter_union_image_filter ht⟩
    · rcases (σ.filter fun v => joinFst E F v ∈ t).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Finset.filter_subset _ _, h, fun heq => hσt ?_⟩
        intro z hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
        have hv' : v ∈ σ.filter fun v => joinFst E F v ∈ t := by
          rw [heq]
          exact hv
        exact (Finset.mem_filter.mp hv').2
    · rcases (τ.filter fun w => joinSnd E F w ∈ t).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, Finset.filter_subset _ _⟩
    · obtain ⟨z, hz⟩ := htne
      rcases Finset.mem_union.mp (ht hz) with h | h
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact Or.inl ⟨v, Finset.mem_filter.mpr ⟨hv, hz⟩⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨hw, hz⟩⟩

theorem card_image_joinFst_union_image_joinSnd (σ : Finset E) (τ : Finset F) :
    (σ.image (joinFst E F) ∪ τ.image (joinSnd E F)).card = σ.card + τ.card := by
  rw [Finset.card_union_of_disjoint (disjoint_image_joinFst_joinSnd σ τ),
    Finset.card_image_of_injective _ joinFst_injective,
    Finset.card_image_of_injective _ joinSnd_injective]

theorem union_sdiff_image_joinFst (σ : Finset E) (τ : Finset F) :
    (σ.image (joinFst E F) ∪ τ.image (joinSnd E F)) \ σ.image (joinFst E F) =
      τ.image (joinSnd E F) :=
  Finset.union_sdiff_cancel_left (disjoint_image_joinFst_joinSnd σ τ)

include hσ hτ in
theorem isPLSphere_joinComplex_simplexBoundary_simplexBoundary [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {a b : ℕ} (hσcard : σ.card = a + 2) (hτcard : τ.card = b + 2) :
    IsPLSphere (a + b + 1) (joinComplex (simplexBoundary σ hσ) (simplexBoundary τ hτ)).space := by
  have hσne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
  rw [joinComplex_simplexBoundary_simplexBoundary hσ hτ hσne hτne]
  have hcard : (σ.image (joinFst E F) ∪ τ.image (joinSnd E F)).card = a + b + 1 + 3 := by
    rw [card_image_joinFst_union_image_joinSnd]
    omega
  have hne : σ.image (joinFst E F) ≠ σ.image (joinFst E F) ∪ τ.image (joinSnd E F) := by
    intro h
    obtain ⟨w, hw⟩ := hτne
    have hmem : joinSnd E F w ∈ σ.image (joinFst E F) ∪ τ.image (joinSnd E F) :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
    rw [← h] at hmem
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
    exact joinFst_ne_joinSnd v w hv
  have h := isPLSphere_simplexAvoiding_pair (affineIndependent_image_joinFst_union_image_joinSnd hσ
      hτ)
    hcard Finset.subset_union_left (hσne.image _) hne
  rwa [union_sdiff_image_joinFst] at h

include hσ hτ in
theorem isPLBall_joinComplex_simplexBoundary_simplexComplex [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {a b : ℕ} (hσcard : σ.card = a + 2) (hτcard : τ.card = b + 1) :
    IsPLBall (a + b + 1) (joinComplex (simplexBoundary σ hσ) (simplexComplex τ hτ)).space := by
  have hσne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
  rw [joinComplex_simplexBoundary_simplexComplex hσ hτ hσne]
  refine isPLBall_simplexAvoiding_singleton _ ?_ Finset.subset_union_left (hσne.image _) ?_
  · rw [card_image_joinFst_union_image_joinSnd]
    omega
  · intro h
    obtain ⟨w, hw⟩ := hτne
    have hmem : joinSnd E F w ∈ σ.image (joinFst E F) ∪ τ.image (joinSnd E F) :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
    rw [← h] at hmem
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
    exact joinFst_ne_joinSnd v w hv

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

noncomputable def joinVertexMap (φ : E → E') (ψ : F → F') (z : E × F × ℝ) : E' × F' × ℝ :=
  if glueHeight E F z = 0 then joinFst E' F' (φ (glueFst E F z))
  else joinSnd E' F' (ψ (glueSnd E F z))

omit [NormedSpace ℝ E'] [NormedSpace ℝ F'] in
theorem joinVertexMap_joinFst (φ : E → E') (ψ : F → F') (v : E) :
    joinVertexMap φ ψ (joinFst E F v) = joinFst E' F' (φ v) := by
  rw [joinVertexMap, ite_eq_left (glueHeight_joinFst v), glueFst_joinFst]

omit [NormedSpace ℝ E'] [NormedSpace ℝ F'] in
theorem joinVertexMap_joinSnd (φ : E → E') (ψ : F → F') (w : F) :
    joinVertexMap φ ψ (joinSnd E F w) = joinSnd E' F' (ψ w) := by
  rw [joinVertexMap, ite_eq_right (by rw [glueHeight_joinSnd]; exact one_ne_zero), glueSnd_joinSnd]

omit [NormedSpace ℝ E'] [NormedSpace ℝ F'] in
theorem image_joinVertexMap [DecidableEq E] [DecidableEq E'] [DecidableEq F] [DecidableEq F']
    (φ : E → E') (ψ : F → F') (σ : Finset E) (τ : Finset F) :
    (σ.image (joinFst E F) ∪ τ.image (joinSnd E F)).image (joinVertexMap φ ψ) =
      (σ.image φ).image (joinFst E' F') ∪ (τ.image ψ).image (joinSnd E' F') := by
  have hfst : (σ.image (joinFst E F)).image (joinVertexMap φ ψ) =
      (σ.image φ).image (joinFst E' F') := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v _ => joinVertexMap_joinFst φ ψ v
  have hsnd : (τ.image (joinSnd E F)).image (joinVertexMap φ ψ) =
      (τ.image ψ).image (joinSnd E' F') := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun w _ => joinVertexMap_joinSnd φ ψ w
  rw [Finset.image_union, hfst, hsnd]

theorem image_joinVertexMap_mem_joinComplex [DecidableEq E] [DecidableEq E'] [DecidableEq F]
    [DecidableEq F'] {K₁ : Geometry.SimplicialComplex ℝ E} {K₂ : Geometry.SimplicialComplex ℝ E'}
    {L₁ : Geometry.SimplicialComplex ℝ F} {L₂ : Geometry.SimplicialComplex ℝ F'} {φ : E → E'}
    {ψ : F → F'} (hφ : ∀ s ∈ K₁.faces, s.image φ ∈ K₂.faces)
    (hψ : ∀ t ∈ L₁.faces, t.image ψ ∈ L₂.faces) {s : Finset (E × F × ℝ)}
    (hs : s ∈ (joinComplex K₁ L₁).faces) :
    s.image (joinVertexMap φ ψ) ∈ (joinComplex K₂ L₂).faces := by
  obtain ⟨σ, τ, hσ, hτ, hne, rfl⟩ := hs
  rw [image_joinVertexMap]
  refine union_image_mem_joinComplex K₂ L₂ ?_ ?_ ?_
  · rcases hσ with rfl | hσ
    · exact Or.inl (Finset.image_empty φ)
    · exact Or.inr (hφ σ hσ)
  · rcases hτ with rfl | hτ
    · exact Or.inl (Finset.image_empty ψ)
    · exact Or.inr (hψ τ hτ)
  · rcases hne with hne | hne
    · exact Or.inl (hne.image φ)
    · exact Or.inr (hne.image ψ)

theorem joinVertexMap_joinVertexMap [DecidableEq E] [DecidableEq F]
    {K₁ : Geometry.SimplicialComplex ℝ E} {L₁ : Geometry.SimplicialComplex ℝ F} {φ : E → E'}
    {φ' : E' → E} {ψ : F → F'} {ψ' : F' → F} (hφ : ∀ s ∈ K₁.faces, ∀ v ∈ s, φ' (φ v) = v)
    (hψ : ∀ t ∈ L₁.faces, ∀ w ∈ t, ψ' (ψ w) = w) {s : Finset (E × F × ℝ)}
    (hs : s ∈ (joinComplex K₁ L₁).faces) {z : E × F × ℝ} (hz : z ∈ s) :
    joinVertexMap φ' ψ' (joinVertexMap φ ψ z) = z := by
  obtain ⟨σ, τ, hσ, hτ, -, rfl⟩ := hs
  rcases Finset.mem_union.mp hz with h | h
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
    have hσK : σ ∈ K₁.faces := by
      rcases hσ with rfl | hσ
      · exact absurd hv (Finset.notMem_empty v)
      · exact hσ
    rw [joinVertexMap_joinFst, joinVertexMap_joinFst, hφ σ hσK v hv]
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    have hτL : τ ∈ L₁.faces := by
      rcases hτ with rfl | hτ
      · exact absurd hw (Finset.notMem_empty w)
      · exact hτ
    rw [joinVertexMap_joinSnd, joinVertexMap_joinSnd, hψ τ hτL w hw]

theorem IsGlueIso.joinComplex [DecidableEq E] [DecidableEq E'] [DecidableEq F] [DecidableEq F']
    {K₁ : Geometry.SimplicialComplex ℝ E} {K₂ : Geometry.SimplicialComplex ℝ E'}
    {L₁ : Geometry.SimplicialComplex ℝ F} {L₂ : Geometry.SimplicialComplex ℝ F'} {φ : E → E'}
    {φ' : E' → E} {ψ : F → F'} {ψ' : F' → F} (h₁ : IsGlueIso K₁ K₂ φ φ')
    (h₂ : IsGlueIso L₁ L₂ ψ ψ') :
    IsGlueIso (PiecewiseLinear.joinComplex K₁ L₁) (PiecewiseLinear.joinComplex K₂ L₂) (joinVertexMap φ ψ)
      (joinVertexMap φ' ψ') where
  image₁ _ hs := image_joinVertexMap_mem_joinComplex h₁.image₁ h₂.image₁ hs
  image₂ _ ht := image_joinVertexMap_mem_joinComplex h₁.image₂ h₂.image₂ ht
  left _ hs _ hz := joinVertexMap_joinVertexMap h₁.left h₂.left hs hz
  right _ ht _ hu := joinVertexMap_joinVertexMap h₁.right h₂.right ht hu

theorem isGlueIso_id [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) :
    IsGlueIso K K id id where
  image₁ _ hs := by rwa [Finset.image_id]
  image₂ _ hs := by rwa [Finset.image_id]
  left _ _ _ _ := rfl
  right _ _ _ _ := rfl

theorem IsSubdivision.joinComplex_right [DecidableEq E] [DecidableEq F]
    {K : Geometry.SimplicialComplex ℝ E} {L' L : Geometry.SimplicialComplex ℝ F}
    (h : IsSubdivision L' L) : IsSubdivision (PiecewiseLinear.joinComplex K L') (PiecewiseLinear.joinComplex K L) := by
  refine ⟨by rw [joinComplex_space, joinComplex_space, h.space_eq], ?_⟩
  rintro t ⟨σ, τ', hσ, hτ', hne, rfl⟩
  rcases hτ' with rfl | hτ'
  · exact ⟨_, union_image_mem_joinComplex K L hσ (Or.inl rfl) hne, subset_rfl⟩
  obtain ⟨τ, hτ, hsub⟩ := h.exists_face_subset hτ'
  refine ⟨σ.image (joinFst E F) ∪ τ.image (joinSnd E F),
    union_image_mem_joinComplex K L hσ (Or.inr hτ) (Or.inr (L.nonempty_of_mem_faces hτ)), ?_⟩
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro u hu
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h' | h'
  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ h'))
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h'
    exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right)
      (joinSnd_mem_convexHull_image (hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))))

theorem IsSubdivision.joinComplex [DecidableEq E] [DecidableEq F]
    {K' K : Geometry.SimplicialComplex ℝ E} {L' L : Geometry.SimplicialComplex ℝ F}
    (hK : IsSubdivision K' K) (hL : IsSubdivision L' L) :
    IsSubdivision (PiecewiseLinear.joinComplex K' L') (PiecewiseLinear.joinComplex K L) :=
  (IsSubdivision.joinComplex_left K L' hK).trans (IsSubdivision.joinComplex_right hL)

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

theorem exists_isPLHomeomorphOn_joinComplex [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] [DecidableEq E] [DecidableEq E']
    [DecidableEq F] [DecidableEq F'] {K₁ : Geometry.SimplicialComplex ℝ E} [Finite K₁.faces]
    {K₂ : Geometry.SimplicialComplex ℝ E'} [Finite K₂.faces]
    {L₁ : Geometry.SimplicialComplex ℝ F} [Finite L₁.faces]
    {L₂ : Geometry.SimplicialComplex ℝ F'} [Finite L₂.faces] {f : E → E'}
    (hf : IsPLHomeomorphOn f K₁.space K₂.space) {g : F → F'}
    (hg : IsPLHomeomorphOn g L₁.space L₂.space) :
    ∃ h : E × F × ℝ → E' × F' × ℝ,
      IsPLHomeomorphOn h (joinComplex K₁ L₁).space (joinComplex K₂ L₂).space := by
  obtain ⟨K₁', K₂', _, hKsub₁, hKfin₁, hKsub₂, hKfin₂, hKiso, -⟩ :=
    exists_isGlueIso_of_isPLHomeomorphOn K₁ K₂ hf
  obtain ⟨L₁', L₂', _, hLsub₁, hLfin₁, hLsub₂, hLfin₂, hLiso, -⟩ :=
    exists_isGlueIso_of_isPLHomeomorphOn L₁ L₂ hg
  have hK₁' : Finite K₁'.faces := hKfin₁.to_subtype
  have hK₂' : Finite K₂'.faces := hKfin₂.to_subtype
  have hL₁' : Finite L₁'.faces := hLfin₁.to_subtype
  have hL₂' : Finite L₂'.faces := hLfin₂.to_subtype
  have hJ₁ : Finite (joinComplex K₁' L₁').faces := (joinComplex_faces_finite K₁' L₁').to_subtype
  have hJ₂ : Finite (joinComplex K₂' L₂').faces := (joinComplex_faces_finite K₂' L₂').to_subtype
  refine ⟨simplicialMap (joinComplex K₁' L₁') (joinVertexMap f g), ?_⟩
  rw [← (hKsub₁.joinComplex hLsub₁).space_eq, ← (hKsub₂.joinComplex hLsub₂).space_eq]
  exact (hKiso.joinComplex hLiso).isPLHomeomorphOn

theorem exists_simplexComplex_isPLBall (b : ℕ) :
    ∃ (T : Finset (Fin (b + 2) → ℝ)) (hT : AffineIndependent ℝ ((↑) : T → (Fin (b + 2) → ℝ))),
      T.card = b + 1 ∧ IsPLBall b (simplexComplex T hT).space := by
  obtain ⟨v, hv⟩ : (stdVertices b).Nonempty :=
    Finset.card_pos.mp (by rw [card_stdVertices]; omega)
  have hcard : ((stdVertices b).erase v).card = b + 1 := by
    rw [Finset.card_erase_of_mem hv, card_stdVertices]
    omega
  have hne : ((stdVertices b).erase v).Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have hindep : AffineIndependent ℝ ((↑) : ((stdVertices b).erase v) → (Fin (b + 2) → ℝ)) :=
    affineIndependent_of_subset (stdVertices_affineIndependent b) (Finset.erase_subset v _)
  refine ⟨(stdVertices b).erase v, hindep, hcard, ?_⟩
  rw [simplexComplex_space _ _ hne]
  exact isPLBall_convexHull_of_affineIndependent _ hindep hcard

theorem exists_isPLHomeomorphOn_simplexBoundary_stdVertices [FiniteDimensional ℝ E] {n : ℕ}
    {P : Set E} (h : IsPLSphere n P) :
    ∃ f : (Fin (n + 2) → ℝ) → E, IsPLHomeomorphOn f
      (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).space P := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := isPLSphere_simplexBoundary_std n
  exact ⟨f ∘ Function.invFunOn g (stdSimplexBoundary (n + 1)), hg.symm.trans hf⟩

theorem exists_isPLHomeomorphOn_simplexComplex [FiniteDimensional ℝ E] {n : ℕ} {P : Set E}
    (h : IsPLBall n P) :
    ∃ (T : Finset (Fin (n + 2) → ℝ)) (hT : AffineIndependent ℝ ((↑) : T → (Fin (n + 2) → ℝ)))
      (f : (Fin (n + 2) → ℝ) → E), T.card = n + 1 ∧
        IsPLHomeomorphOn f (simplexComplex T hT).space P := by
  obtain ⟨T, hT, hcard, hball⟩ := exists_simplexComplex_isPLBall n
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := hball
  exact ⟨T, hT, f ∘ Function.invFunOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))), hcard, hg.symm.trans hf⟩

theorem isPLSphere_joinComplex_of_isPLSphere [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] [DecidableEq F] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    {L : Geometry.SimplicialComplex ℝ F} [Finite L.faces] {a b : ℕ} (hK : IsPLSphere a K.space)
    (hL : IsPLSphere b L.space) : IsPLSphere (a + b + 1) (joinComplex K L).space := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_simplexBoundary_stdVertices hK
  obtain ⟨g, hg⟩ := exists_isPLHomeomorphOn_simplexBoundary_stdVertices hL
  have hfinA : Finite (simplexBoundary (stdVertices a) (stdVertices_affineIndependent a)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have hfinB : Finite (simplexBoundary (stdVertices b) (stdVertices_affineIndependent b)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  obtain ⟨h, hh⟩ := exists_isPLHomeomorphOn_joinComplex hf hg
  exact (isPLSphere_joinComplex_simplexBoundary_simplexBoundary
    (stdVertices_affineIndependent a) (stdVertices_affineIndependent b) (card_stdVertices a)
    (card_stdVertices b)).of_isPLHomeomorphOn hh

theorem isPLBall_joinComplex_of_isPLSphere_of_isPLBall [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    {L : Geometry.SimplicialComplex ℝ F} [Finite L.faces] {a b : ℕ} (hK : IsPLSphere a K.space)
    (hL : IsPLBall b L.space) : IsPLBall (a + b + 1) (joinComplex K L).space := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_simplexBoundary_stdVertices hK
  obtain ⟨T, hT, g, hTcard, hg⟩ := exists_isPLHomeomorphOn_simplexComplex hL
  have hfinA : Finite (simplexBoundary (stdVertices a) (stdVertices_affineIndependent a)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have hfinB : Finite (simplexComplex T hT).faces := (simplexComplex_faces_finite T hT).to_subtype
  obtain ⟨h, hh⟩ := exists_isPLHomeomorphOn_joinComplex hf hg
  exact (isPLBall_joinComplex_simplexBoundary_simplexComplex
    (stdVertices_affineIndependent a) hT (card_stdVertices a) hTcard).of_isPLHomeomorphOn hh

end DifferentialGeometry.Topology.PiecewiseLinear
