/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryFacets
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightPerturbation
public import DifferentialGeometry.Topology.PiecewiseLinear.TriangleEdgeLink

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem height_section_subsingleton_of_unique_high_boundary_vertex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 1 L) {a : E}
    (ha : {a} ∈ (boundaryComplex 1 L).faces) (f : E →ₗ[ℝ] ℝ) (r : ℝ)
    (hfa : r < f a) (hother : ∀ v ∈ L.vertices, v ≠ a → f v < r) :
    (L.space ∩ {x | f x = r}).Subsingleton := by
  obtain ⟨b, hneighbors⟩ :=
    (hL.mem_boundaryComplex_iff_unique_coface L (s := ({a} : Finset E)) (by simp)).mp ha
  have hbN : b ∈ {w | w ∉ ({a} : Finset E) ∧ insert w {a} ∈ L.faces} := by
    rw [hneighbors]
    exact Set.mem_singleton b
  have hba : b ≠ a := Finset.notMem_singleton.mp hbN.1
  have hbL : {b} ∈ L.faces :=
    L.down_closed hbN.2 (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self b {a}))
      (Finset.singleton_nonempty b)
  have hfb : f b < r := hother b hbL hba
  have hfab : f a ≠ f b := by linarith
  have hpaircard : ({a, b} : Finset E).card = 2 := by simp [hba.symm]
  have hfinj : InjOn f ((({a, b} : Finset E) : Set E)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with (rfl | rfl) <;> rcases hy with (rfl | rfl)
    · rfl
    · exact (hfab hxy).elim
    · exact (hfab hxy.symm).elim
    · rfl
  have hsegment := injOn_linearMap_convexHull_of_card_eq_two
    ({a, b} : Finset E) hpaircard f hfinj
  have hmem (x : E) (hx : x ∈ L.space) (hfx : f x = r) :
      x ∈ convexHull ℝ ((({a, b} : Finset E) : Set E)) := by
    obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hx
    have has : a ∈ s := by
      by_contra has
      have hsub : (s : Set E) ⊆ {z | f z < r} := by
        intro v hv
        apply hother v
        · change {v} ∈ L.faces
          exact L.down_closed hs (Finset.singleton_subset_iff.mpr hv)
            (Finset.singleton_nonempty v)
        · intro hva
          exact has (hva ▸ hv)
      have hxlt := convexHull_min hsub (convex_halfSpace_lt f.isLinear r) hxs
      change f x < r at hxlt
      exact (ne_of_lt hxlt) hfx
    apply convexHull_mono (Finset.coe_subset.mpr ?_) hxs
    intro v hv
    by_cases hva : v = a
    · subst v
      exact Finset.mem_insert_self a {b}
    · have hav : ({a, v} : Finset E) ∈ L.faces := by
        apply L.down_closed hs _ (Finset.insert_nonempty a {v})
        intro z hz
        rcases Finset.mem_insert.mp hz with hza | hzv
        · exact hza ▸ has
        · exact Finset.mem_singleton.mp hzv ▸ hv
      have hvN : v ∈ {w | w ∉ ({a} : Finset E) ∧ insert w {a} ∈ L.faces} := by
        refine ⟨Finset.notMem_singleton.mpr hva, ?_⟩
        simpa only [Finset.pair_comm] using hav
      have hvb : v = b := by
        rw [hneighbors] at hvN
        exact Set.mem_singleton_iff.mp hvN
      rw [hvb]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  rintro x ⟨hx, hfx⟩ y ⟨hy, hfy⟩
  change f x = r at hfx
  change f y = r at hfy
  exact hsegment (hmem x hx hfx) (hmem y hy hfy) (hfx.trans hfy.symm)

theorem height_section_subsingleton_of_unique_low_boundary_vertex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 1 L) {a : E}
    (ha : {a} ∈ (boundaryComplex 1 L).faces) (f : E →ₗ[ℝ] ℝ) (r : ℝ)
    (hfa : f a < r) (hother : ∀ v ∈ L.vertices, v ≠ a → r < f v) :
    (L.space ∩ {x | f x = r}).Subsingleton := by
  have h := height_section_subsingleton_of_unique_high_boundary_vertex
    L hL ha (-f) (-r) (by simpa only [LinearMap.neg_apply, neg_lt_neg_iff] using hfa)
    (fun v hv hva => by
      simpa only [LinearMap.neg_apply, neg_lt_neg_iff] using hother v hv hva)
  simpa only [LinearMap.neg_apply, neg_inj] using h

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem eventually_height_section_subsingleton_of_boundary_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 1 L) (ℓ : E →L[ℝ] ℝ)
    {q a b : E} (ha : {a} ∈ (boundaryComplex 1 L).faces)
    (hb : {b} ∈ (boundaryComplex 1 L).faces) (hab : a ≠ b)
    (hq : q ∈ openSegment ℝ a b)
    (hside : ∀ v ∈ L.vertices, v ≠ a → v ≠ b → ℓ v < ℓ q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, InjOn f (insert q L.vertices) →
      (L.space ∩ {x | f x = f q}).Subsingleton := by
  have hvertices : L.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite L.faces)
  have hfinite : (insert q L.vertices).Finite := hvertices.insert q
  have horder := eventually_preserves_strict_order hfinite ℓ
  have haV : a ∈ L.vertices := boundaryComplex_faces_subset 1 L ha
  have hbV : b ∈ L.vertices := boundaryComplex_faces_subset 1 L hb
  filter_upwards [horder] with f hforder
  intro hfinj
  have hfab : f a ≠ f b := by
    intro h
    apply hab
    apply hfinj
    · exact Set.mem_insert_iff.mpr (Or.inr haV)
    · exact Set.mem_insert_iff.mpr (Or.inr hbV)
    · exact h
  have hfq : f q ∈ openSegment ℝ (f a) (f b) := by
    have hfq' := Set.mem_image_of_mem f.toLinearMap.toAffineMap hq
    rw [image_openSegment] at hfq'
    exact hfq'
  rcases lt_or_gt_of_ne hfab with hfablt | hfbalt
  · rw [openSegment_eq_Ioo hfablt] at hfq
    apply height_section_subsingleton_of_unique_high_boundary_vertex
      L hL hb f.toLinearMap (f q) hfq.2
    intro v hv hvb
    by_cases hva : v = a
    · exact hva ▸ hfq.1
    · exact hforder v (Set.mem_insert_iff.mpr (Or.inr hv)) q
        (Set.mem_insert_iff.mpr (Or.inl rfl)) (hside v hv hva hvb)
  · have hfq' : f q ∈ openSegment ℝ (f b) (f a) := by
      rwa [openSegment_symm]
    rw [openSegment_eq_Ioo hfbalt] at hfq'
    apply height_section_subsingleton_of_unique_high_boundary_vertex
      L hL ha f.toLinearMap (f q) hfq'.2
    intro v hv hva
    by_cases hvb : v = b
    · exact hvb ▸ hfq'.1
    · exact hforder v (Set.mem_insert_iff.mpr (Or.inr hv)) q
        (Set.mem_insert_iff.mpr (Or.inl rfl)) (hside v hv hva hvb)

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem eventually_geometricLink_section_subsingleton_of_boundary_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hM : IsPLBall 2 M.space) (ℓ : E →L[ℝ] ℝ) {q a b : E}
    (hqB : {q} ∈ (boundaryComplex 2 M).faces)
    (ha : {a} ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).faces)
    (hb : {b} ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).faces)
    (hab : a ≠ b) (hq : q ∈ openSegment ℝ a b)
    (hside : ∀ v ∈ (SimplicialComplex.geometricLink M {q}).vertices,
      v ≠ a → v ≠ b → ℓ v < ℓ q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      InjOn f (insert q (SimplicialComplex.geometricLink M {q}).vertices) →
        ((SimplicialComplex.geometricLink M {q}).space ∩
          {x | f x = f q}).Subsingleton := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hman : IsCombinatorialManifoldWithBoundary 2 M :=
    hM.isCombinatorialManifoldWithBoundary
  have hlinkBall : IsPLBall 1 (SimplicialComplex.geometricLink M {q}).space := by
    have h := ((hman.mem_boundaryComplex_faces_iff M).mp hqB).2.2
    simpa only [Finset.card_singleton, Nat.reduceSub] using h
  have hlink : IsCombinatorialManifoldWithBoundary 1
      (SimplicialComplex.geometricLink M {q}) :=
    hlinkBall.isCombinatorialManifoldWithBoundary
  have haB : {a} ∈
      (boundaryComplex 1 (SimplicialComplex.geometricLink M {q})).faces := by
    rw [← geometricLink_boundaryComplex (n := 1) M q]
    exact ha
  have hbB : {b} ∈
      (boundaryComplex 1 (SimplicialComplex.geometricLink M {q})).faces := by
    rw [← geometricLink_boundaryComplex (n := 1) M q]
    exact hb
  exact eventually_height_section_subsingleton_of_boundary_segment
    (SimplicialComplex.geometricLink M {q}) hlink ℓ haB hbB hab hq hside

end DifferentialGeometry.Topology.PiecewiseLinear
