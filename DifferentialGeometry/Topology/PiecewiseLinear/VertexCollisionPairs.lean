/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
@[expose] noncomputable def vertexCollisionPairs (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (f : E → F) : Finset (Finset E) :=
  ((simplicialComplexVertices K).powersetCard 2).filter
    (fun s => ¬ InjOn f (s : Set E))

@[simp]
theorem mem_vertexCollisionPairs (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (f : E → F) (s : Finset E) :
    s ∈ vertexCollisionPairs K f ↔
      (s : Set E) ⊆ K.vertices ∧ s.card = 2 ∧ ¬ InjOn f (s : Set E) := by
  classical
  rw [vertexCollisionPairs, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hinj⟩
    exact ⟨fun v hv => mem_simplicialComplexVertices K |>.mp (hsub hv), hcard, hinj⟩
  · rintro ⟨hsub, hcard, hinj⟩
    exact ⟨⟨fun v hv => mem_simplicialComplexVertices K |>.mpr (hsub hv), hcard⟩, hinj⟩

open Classical in
@[expose] noncomputable def simplicialComplexity (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (f : E → F) : ℕ :=
  (vertexCollisionPairs K f).card

open Classical in
theorem vertexCollisionPairs_image_subset_of_vertex_injection
    {E' F' X : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (K : Geometry.SimplicialComplex ℝ E') [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F') [Finite L.faces]
    (f : E' → X) (g : F' → X) (r : F' → E')
    (hr : MapsTo r L.vertices K.vertices) (hinj : InjOn r L.vertices)
    (hfactor : ∀ v ∈ L.vertices, f (r v) = g v) :
    (vertexCollisionPairs L g).image (fun s => s.image r) ⊆
      vertexCollisionPairs K f := by
  intro s hs
  rw [Finset.mem_image] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [mem_vertexCollisionPairs] at ht ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact hr (ht.1 hv)
  · calc
      (t.image r).card = t.card := Finset.card_image_of_injOn (hinj.mono ht.1)
      _ = 2 := ht.2.1
  · intro hfinj
    apply ht.2.2
    intro v hv w hw hgw
    apply hinj (ht.1 hv) (ht.1 hw)
    apply hfinj
      (by exact Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      (by exact Finset.mem_image.mpr ⟨w, hw, rfl⟩)
    calc
      f (r v) = g v := hfactor v (ht.1 hv)
      _ = g w := hgw
      _ = f (r w) := (hfactor w (ht.1 hw)).symm

open Classical in
theorem simplicialComplexity_lt_of_vertex_injection
    {E' F' X : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (K : Geometry.SimplicialComplex ℝ E') [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F') [Finite L.faces]
    (f : E' → X) (g : F' → X) (r : F' → E')
    (hr : MapsTo r L.vertices K.vertices) (hinj : InjOn r L.vertices)
    (hfactor : ∀ v ∈ L.vertices, f (r v) = g v)
    (hmissing : ∃ s ∈ vertexCollisionPairs K f,
      s ∉ (vertexCollisionPairs L g).image (fun t => t.image r)) :
    simplicialComplexity L g < simplicialComplexity K f := by
  have hsubset := vertexCollisionPairs_image_subset_of_vertex_injection
    K L f g r hr hinj hfactor
  have himageInj : InjOn (fun s : Finset F' => s.image r)
      (vertexCollisionPairs L g : Set (Finset F')) := by
    intro a ha b hb hab
    have haVertices := (mem_vertexCollisionPairs L g a).mp ha |>.1
    have hbVertices := (mem_vertexCollisionPairs L g b).mp hb |>.1
    have habInj : InjOn r ((a ∪ b : Finset F') : Set F') :=
      hinj.mono fun x hx => by
        rcases Finset.mem_union.mp hx with hxa | hxb
        · exact haVertices hxa
        · exact hbVertices hxb
    exact (Finset.image_eq_image_iff_of_injOn habInj
      Finset.subset_union_left Finset.subset_union_right).mp hab
  obtain ⟨s, hs, hsMissing⟩ := hmissing
  unfold simplicialComplexity
  calc
    (vertexCollisionPairs L g).card =
        ((vertexCollisionPairs L g).image (fun t => t.image r)).card :=
      (Finset.card_image_of_injOn himageInj).symm
    _ < (vertexCollisionPairs K f).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hsubset, ?_⟩
      intro heq
      exact hsMissing (by simpa only [heq] using hs)

open Classical in
theorem simplicialComplexity_lt_of_vertex_injection_of_missing_collision
    {E' F' X : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (K : Geometry.SimplicialComplex ℝ E') [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F') [Finite L.faces]
    (f : E' → X) (g : F' → X) (r : F' → E')
    (hr : MapsTo r L.vertices K.vertices) (hinj : InjOn r L.vertices)
    (hfactor : ∀ v ∈ L.vertices, f (r v) = g v)
    (hmissing : ∃ v ∈ K.vertices, ∃ w ∈ K.vertices,
      v ≠ w ∧ f v = f w ∧ w ∉ r '' L.vertices) :
    simplicialComplexity L g < simplicialComplexity K f := by
  apply simplicialComplexity_lt_of_vertex_injection K L f g r hr hinj hfactor
  obtain ⟨v, hv, w, hw, hvw, hfvw, hwRange⟩ := hmissing
  let s : Finset E' := {v, w}
  refine ⟨s, ?_, ?_⟩
  · rw [mem_vertexCollisionPairs]
    refine ⟨?_, by simp [s, hvw], ?_⟩
    · intro x hx
      simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv
      · exact hw
    · intro hfinj
      exact hvw (hfinj (by simp [s]) (by simp [s]) hfvw)
  · intro hs
    rw [Finset.mem_image] at hs
    obtain ⟨t, ht, hts⟩ := hs
    have hwImage : w ∈ t.image r := by
      rw [hts]
      simp [s]
    obtain ⟨z, hzt, hrz⟩ := Finset.mem_image.mp hwImage
    apply hwRange
    exact ⟨z, (mem_vertexCollisionPairs L g t).mp ht |>.1 hzt, hrz⟩

open Classical in
theorem simplicialComplexity_eq_zero_iff_injOn_vertices
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (f : E → F) :
    simplicialComplexity K f = 0 ↔ InjOn f K.vertices := by
  constructor
  · intro h v hv w hw hvw
    by_contra hvw'
    have hp : ({v, w} : Finset E) ∈ vertexCollisionPairs K f := by
      rw [mem_vertexCollisionPairs]
      refine ⟨?_, by simp [hvw'], ?_⟩
      · intro z hz
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hv
        · exact hw
      · intro hinj
        exact hvw' (hinj (by simp) (by simp) hvw)
    have hempty : vertexCollisionPairs K f = ∅ := Finset.card_eq_zero.mp h
    rw [hempty] at hp
    simp at hp
  · intro hinj
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hdata := (mem_vertexCollisionPairs K f s).mp hs
    exact hdata.2.2 (hinj.mono hdata.1)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem injOn_simplicialMap_of_injOn_vertices
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (φ : E → F) (hφ : InjOn φ K.vertices)
    (hfaces : ∀ s ∈ K.faces, s.image φ ∈ L.faces) :
    InjOn (simplicialMap K φ) K.space := by
  let ψ : F → E := Function.invFunOn φ K.vertices
  have hψφ : ∀ s ∈ K.faces, ∀ v ∈ s, ψ (φ v) = v := by
    intro s hs v hv
    apply hφ.leftInvOn_invFunOn
    exact K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
  have hleft : ∀ x ∈ K.space, simplicialMap L ψ (simplicialMap K φ x) = x :=
    fun x hx => simplicialMap_simplicialMap K L φ ψ hfaces hψφ hx
  intro x hx y hy hxy
  rw [← hleft x hx, ← hleft y hy, hxy]

theorem injOn_vertices_of_injOn_simplicialMap
    (K : Geometry.SimplicialComplex ℝ E) (φ : E → F)
    (hφ : InjOn (simplicialMap K φ) K.space) : InjOn φ K.vertices := by
  intro v hv w hw hvw
  apply hφ (K.vertices_subset_space hv) (K.vertices_subset_space hw)
  rw [simplicialMap_vertex K φ hv, simplicialMap_vertex K φ hw, hvw]

open Classical in
theorem simplicialComplexity_eq_zero_iff_injOn_simplicialMap
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F) (φ : E → F)
    (hfaces : ∀ s ∈ K.faces, s.image φ ∈ L.faces) :
    simplicialComplexity K φ = 0 ↔ InjOn (simplicialMap K φ) K.space := by
  rw [simplicialComplexity_eq_zero_iff_injOn_vertices]
  exact ⟨fun h => injOn_simplicialMap_of_injOn_vertices K L φ h hfaces,
    injOn_vertices_of_injOn_simplicialMap K φ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
