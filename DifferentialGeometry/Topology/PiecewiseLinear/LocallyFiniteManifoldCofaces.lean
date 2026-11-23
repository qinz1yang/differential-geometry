/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CofaceSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFiniteSplittingDisks

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X}

open Classical in
theorem LocallyFinitePLPieceIn.exists_tetrahedron_superset
    (K : LocallyFinitePLPieceIn E 3 X U)
    (hK : IsCombinatorialManifold 3 K.complex)
    {s : Finset E} (hs : s ∈ K.complex.faces) :
    ∃ t ∈ K.complex.faces, s ⊆ t ∧ t.card = 4 := by
  classical
  obtain ⟨v, hv⟩ := K.complex.nonempty_of_mem_faces hs
  have hvK : ({v} : Finset E) ∈ K.complex.faces :=
    K.complex.down_closed hs (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
  let L := SimplicialComplex.geometricLink K.complex {v}
  have _ : Finite L.faces := (K.geometricLink_faces_finite hvK).to_subtype
  have hL : IsPLSphere 2 L.space := hK v hvK
  obtain ⟨t, ht, hst, hcard⟩ :
      ∃ t ∈ L.faces, s.erase v ⊆ t ∧ t.card = 3 := by
    by_cases hne : (s.erase v).Nonempty
    · have hsL : s.erase v ∈ L.faces := by
        apply (SimplicialComplex.mem_geometricLink_singleton K.complex v (s.erase v)).mpr
        refine ⟨hne, Finset.notMem_erase v s, ?_⟩
        rwa [Finset.insert_erase hv]
      exact exists_face_superset_card_eq_of_isPLSphere L hL hsL
    · obtain ⟨x, hx⟩ := hL.nonempty
      obtain ⟨r, hr, _⟩ := L.mem_space_iff.mp hx
      obtain ⟨t, ht, _, hcard⟩ :=
        exists_face_superset_card_eq_of_isPLSphere L hL hr
      refine ⟨t, ht, ?_, hcard⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact Finset.empty_subset t
  have htL := (SimplicialComplex.mem_geometricLink_singleton K.complex v t).mp ht
  refine ⟨insert v t, htL.2.2, ?_, ?_⟩
  · intro w hw
    by_cases hwv : w = v
    · exact Finset.mem_insert.mpr (Or.inl hwv)
    · exact Finset.mem_insert_of_mem (hst (Finset.mem_erase.mpr ⟨hwv, hw⟩))
  · rw [Finset.card_insert_of_notMem htL.2.1, hcard]

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem affineMap_mul_neg_of_distinct_cofaces_of_affineOn_faces [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) {f : E → F}
    (hAff : ∀ t ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (t : Set E)))
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = Module.finrank ℝ F)
    {a b : E} (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
    (haK : insert a s ∈ K.faces) (hbK : insert b s ∈ K.faces)
    (ℓ : F →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0) (hzero : EqOn (ℓ ∘ f) (fun _ => 0) (s : Set E)) :
    ℓ (f a) * ℓ (f b) < 0 := by
  have hsm := simplicialMap_eq_of_forall_affineOn K f hAff
  have hind : ∀ t ∈ K.faces, AffineIndependent ℝ ((↑) : {u // u ∈ t.image f} → F) := by
    intro t ht
    obtain ⟨A, hA⟩ := hAff t ht
    have himg : t.image f = t.image A :=
      Finset.image_congr fun v hv => hA (subset_convexHull ℝ _ hv)
    rw [himg]
    exact affineIndependent_image_of_injOn_convexHull A (K.indep ht) fun x hx y hy hxy =>
      hinj (K.convexHull_subset_space ht hx) (K.convexHull_subset_space ht hy)
        (by rw [hA hx, hA hy, hxy])
  have hsmInj : InjOn (simplicialMap K f) K.space := fun x hx y hy hxy =>
    hinj hx hy (by rwa [hsm hx, hsm hy] at hxy)
  let L := simplicialImage K f hind hsmInj
  have hsL : s.image f ∈ L.faces := ⟨s, hs, rfl⟩
  have hsSpace : (s : Set E) ⊆ K.space :=
    (subset_convexHull ℝ _).trans (K.convexHull_subset_space hs)
  have haSpace : a ∈ K.space :=
    K.convexHull_subset_space haK (subset_convexHull ℝ _ (Finset.mem_insert_self a s))
  have hbSpace : b ∈ K.space :=
    K.convexHull_subset_space hbK (subset_convexHull ℝ _ (Finset.mem_insert_self b s))
  have haImage : f a ∉ s.image f := fun h => by
    obtain ⟨v, hv, hfa⟩ := Finset.mem_image.mp h
    exact ha ((hinj (hsSpace hv) haSpace hfa) ▸ hv)
  have hbImage : f b ∉ s.image f := fun h => by
    obtain ⟨v, hv, hfb⟩ := Finset.mem_image.mp h
    exact hb ((hinj (hsSpace hv) hbSpace hfb) ▸ hv)
  have habImage : f a ≠ f b := fun h => hab (hinj haSpace hbSpace h)
  have haL : insert (f a) (s.image f) ∈ L.faces :=
    ⟨insert a s, haK, by rw [Finset.image_insert]⟩
  have hbL : insert (f b) (s.image f) ∈ L.faces :=
    ⟨insert b s, hbK, by rw [Finset.image_insert]⟩
  have hc : (s.image f).card = Module.finrank ℝ F :=
    (Finset.card_image_of_injOn (hinj.mono hsSpace)).trans hcard
  exact affineMap_mul_neg_of_distinct_cofaces_of_card_eq_finrank L hsL hc
    haImage hbImage habImage haL hbL ℓ hℓ fun y hy => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hzero hv

universe u

open Classical in
theorem PLPieceIn.affineMap_mul_neg_of_distinct_cofaces_in_chart
    {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {P : Set X} (T : PLPieceIn E n X P)
    (K : Geometry.SimplicialComplex ℝ E) (hspace : K.space ⊆ T.complex.space)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (hchart : MapsTo T.map K.space e.source)
    (hAff : ∀ t ∈ K.faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      EqOn (e ∘ T.map) A (convexHull ℝ (t : Set E)))
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = n)
    {a b : E} (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
    (haK : insert a s ∈ K.faces) (hbK : insert b s ∈ K.faces)
    (ℓ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0)
    (hzero : EqOn (ℓ ∘ e ∘ T.map) (fun _ => 0) (s : Set E)) :
    ℓ (e (T.map a)) * ℓ (e (T.map b)) < 0 := by
  exact affineMap_mul_neg_of_distinct_cofaces_of_affineOn_faces (F := EuclideanSpace ℝ (Fin n)) K hAff
    (e.injOn.comp (T.bijOn.injOn.mono hspace) hchart) hs
    (hcard.trans finrank_euclideanSpace_fin.symm) ha hb hab haK hbK ℓ hℓ hzero

end DifferentialGeometry.Topology.PiecewiseLinear

end
