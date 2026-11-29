/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryFacets
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryLinkGerm
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceLink
public import DifferentialGeometry.Topology.PiecewiseLinear.PointedConvexification
public import DifferentialGeometry.Topology.PiecewiseLinear.TriangleEdgeLink
public import DifferentialGeometry.Topology.PiecewiseLinear.VertexSectionSubdivision
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Separation.Connected

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section
open Set Topology Filter

theorem exists_geometricLink_pair_openSegment_of_opposite_rays
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hG : IsCombinatorialManifold 1 G) {q d : E} (hq : {q} ∈ G.faces) (hd : d ≠ 0)
    (hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → q + t • d ∈ G.space)
    (hneg : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → q + t • (-d) ∈ G.space) :
    ∃ a b : E, a ≠ b ∧
      {a} ∈ (SimplicialComplex.geometricLink G {q}).faces ∧
      {b} ∈ (SimplicialComplex.geometricLink G {q}).faces ∧
      q ∈ openSegment ℝ a b := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  obtain ⟨c, hc, haL⟩ :=
    exists_ray_mem_geometricLink_space_of_eventually G hq hd hpos
  obtain ⟨e, he, hbL⟩ := exists_ray_mem_geometricLink_space_of_eventually G hq
    (neg_ne_zero.mpr hd) hneg
  let a := q + c • d
  let b := q + e • (-d)
  have hcard : ∀ s ∈ G.faces, s.card ≤ 2 := by
    intro s hs
    simpa only [Nat.reduceAdd] using hG.card_le G hs
  have haN : a ≠ q ∧ {q, a} ∈ G.faces := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard q] at haL
    exact haL
  have hbN : b ≠ q ∧ {q, b} ∈ G.faces := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard q] at hbL
    exact hbL
  have haF : {a} ∈ (SimplicialComplex.geometricLink G {q}).faces := by
    apply (SimplicialComplex.mem_geometricLink_singleton G q {a}).mpr
    exact ⟨Finset.singleton_nonempty a, by simpa using haN.1.symm, haN.2⟩
  have hbF : {b} ∈ (SimplicialComplex.geometricLink G {q}).faces := by
    apply (SimplicialComplex.mem_geometricLink_singleton G q {b}).mpr
    exact ⟨Finset.singleton_nonempty b, by simpa using hbN.1.symm, hbN.2⟩
  have hab : a ≠ b := by
    intro hab'
    have hvec : c • d = e • (-d) := by
      change q + c • d = q + e • (-d) at hab'
      exact add_left_cancel hab'
    have hzero : (c + e) • d = 0 := by
      rw [add_smul, hvec, smul_neg, neg_add_cancel]
    exact (ne_of_gt (add_pos hc he)) ((smul_eq_zero.mp hzero).resolve_right hd)
  let t := c / (c + e)
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos hc (add_pos hc he)
    · rw [div_lt_one (add_pos hc he)]
      linarith
  have hcoeff : c - t * (e + c) = 0 := by
    dsimp only [t]
    rw [add_comm e c, div_mul_cancel₀ c (ne_of_gt (add_pos hc he)), sub_self]
  have hline : AffineMap.lineMap a b t = q := by
    rw [AffineMap.lineMap_apply_module']
    calc
      t • (b - a) + a = q + (c - t * (e + c)) • d := by
        dsimp only [a, b]
        module
      _ = q := by rw [hcoeff, zero_smul, add_zero]
  refine ⟨a, b, hab, haF, hbF, ?_⟩
  rw [← hline]
  exact lineMap_mem_openSegment ℝ a b ht

theorem exists_geometricLink_pair_openSegment_of_openSimplex_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hG : IsCombinatorialManifold 1 G) {q : E} (hq : {q} ∈ G.faces)
    {s : Finset E} (hscard : s.card = 2) (hqs : q ∈ Analysis.Convex.openSimplex s)
    (hsG : convexHull ℝ (s : Set E) ⊆ G.space) :
    ∃ a b : E, a ≠ b ∧
      {a} ∈ (SimplicialComplex.geometricLink G {q}).faces ∧
      {b} ∈ (SimplicialComplex.geometricLink G {q}).faces ∧
      q ∈ openSegment ℝ a b := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hscard
  let d := u - v
  have hd : d ≠ 0 := sub_ne_zero.mpr huv
  have hdspan : d ∈ vectorSpan ℝ (({u, v} : Finset E) : Set E) := by
    exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → q + t • d ∈ G.space := by
    filter_upwards [eventually_mem_openSimplex_of_mem_vectorSpan hqs hdspan] with t ht
    intro _
    exact hsG (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ ht)
  have hneg : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → q + t • (-d) ∈ G.space := by
    filter_upwards [eventually_mem_openSimplex_of_mem_vectorSpan hqs
      (Submodule.neg_mem _ hdspan)] with t ht
    intro _
    exact hsG (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ ht)
  exact exists_geometricLink_pair_openSegment_of_opposite_rays G hG hq hd hpos hneg

end

section
open Set Topology

theorem eventually_geometricLink_section_subsingleton_of_boundary_openSimplex_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hM : IsPLBall 2 M.space) (ℓ : E →L[ℝ] ℝ) {q : E}
    (hqB : {q} ∈ (boundaryComplex 2 M).faces) {s : Finset E}
    (hscard : s.card = 2) (hqs : q ∈ Analysis.Convex.openSimplex s)
    (hsB : convexHull ℝ (s : Set E) ⊆ (boundaryComplex 2 M).space)
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q)
    (hboundary : ∀ᶠ x in 𝓝 q,
      x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      InjOn f (insert q (SimplicialComplex.geometricLink M {q}).vertices) →
        ((SimplicialComplex.geometricLink M {q}).space ∩
          {x | f x = f q}).Subsingleton := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let _ : Finite (boundaryComplex 2 M).faces :=
    ((Set.toFinite M.faces).subset (boundaryComplex_faces_subset 2 M)).to_subtype
  have hBM : IsCombinatorialManifold 1 (boundaryComplex 2 M) :=
    isCombinatorialManifold_boundaryComplex M hM.isCombinatorialManifoldWithBoundary
  obtain ⟨a, b, hab, ha, hb, hq⟩ :=
    exists_geometricLink_pair_openSegment_of_openSimplex_two
      (boundaryComplex 2 M) hBM hqB hscard hqs hsB
  exact eventually_geometricLink_section_subsingleton_of_halfSpace_boundary_germ
    M hM ℓ hqB ha hb hab hq hhalf hboundary

end

section
open Set Topology

theorem eventually_geometricLink_section_encard_le_two_of_triangle_facet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E]
    (R M N : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hMR : M.faces ⊆ R.faces)
    (hcover : ∀ s ∈ R.faces, s ∈ M.faces ∨ s ∈ N.faces)
    (hM : IsPLBall 2 M.space) (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    {a q : E} (ha : a ∈ T) (hq : q ∈ Analysis.Convex.openSimplex (T.erase a))
    (hNspace : N.space = convexHull ℝ (T : Set E))
    (hqM : {q} ∈ (boundaryComplex 2 M).faces)
    (hfacet : convexHull ℝ ((T.erase a : Finset E) : Set E) ⊆
      (boundaryComplex 2 M).space)
    (ℓ : E →L[ℝ] ℝ)
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q)
    (hboundary : ∀ᶠ x in 𝓝 q,
      x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      InjOn f (insert q R.vertices ∪ (T : Set E)) →
        ((SimplicialComplex.geometricLink R {q}).space ∩
          {x | f x = f q}).encard ≤ 2 := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hFcard : (T.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha, hcard]
  have hret :=
    eventually_geometricLink_section_subsingleton_of_boundary_openSimplex_two
      M hM ℓ hqM hFcard hq hfacet hhalf hboundary
  have hlinkV : (SimplicialComplex.geometricLink M {q}).vertices ⊆ R.vertices := by
    intro v hv
    exact hMR (SimplicialComplex.geometricLink_le M {q} hv)
  filter_upwards [hret] with f hf
  intro hfinj
  have hfinjR : InjOn f (insert q R.vertices) := hfinj.mono subset_union_left
  have hfinjM : InjOn f
      (insert q (SimplicialComplex.geometricLink M {q}).vertices) :=
    hfinjR.mono (insert_subset_insert hlinkV)
  have hfinjT : InjOn f (T : Set E) := hfinj.mono subset_union_right
  have hcap := geometricLink_section_subsingleton_of_simplex_facet
    T hT hcard ha (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ hq) N hNspace f hfinjT
  exact geometricLink_section_encard_le_two_of_faces_cover R M N hcover f
    (hf hfinjM) hcap

end

section
open Set Topology

theorem eventually_notMem_heightSingularPoints_of_triangle_facet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    (R M N : Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite M.faces]
    (hR : IsPLSphere 2 R.space) (hMR : M.faces ⊆ R.faces)
    (hcover : ∀ s ∈ R.faces, s ∈ M.faces ∨ s ∈ N.faces)
    (hM : IsPLBall 2 M.space) (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    {a q : E} (ha : a ∈ T) (hq : q ∈ Analysis.Convex.openSimplex (T.erase a))
    (hNspace : N.space = convexHull ℝ (T : Set E))
    (hqM : {q} ∈ (boundaryComplex 2 M).faces)
    (hfacet : convexHull ℝ ((T.erase a : Finset E) : Set E) ⊆
      (boundaryComplex 2 M).space)
    (ℓ : E →L[ℝ] ℝ)
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q)
    (hboundary : ∀ᶠ x in 𝓝 q,
      x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      InjOn f (insert q R.vertices ∪ (T : Set E)) →
        q ∉ heightSingularPoints R.space f := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hqR : {q} ∈ R.faces := hMR (boundaryComplex_faces_subset 2 M hqM)
  have hsection := eventually_geometricLink_section_encard_le_two_of_triangle_facet
    R M N hMR hcover hM T hT hcard ha hq hNspace hqM hfacet ℓ hhalf hboundary
  filter_upwards [hsection] with f hf
  intro hfinj
  have hfinjR : InjOn f (insert q R.vertices) := hfinj.mono subset_union_left
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Finset.one_lt_card.mp (show 1 < T.card by omega)
  have hfne : f ≠ 0 := by
    intro hfzero
    apply huv
    apply hfinj
      (show u ∈ insert q R.vertices ∪ (T : Set E) from Or.inr hu)
      (show v ∈ insert q R.vertices ∪ (T : Set E) from Or.inr hv)
    simp only [hfzero, zero_apply]
  exact notMem_heightSingularPoints_of_geometricLink_section_encard_le_two_of_injOn
    hdimE R hR hqR f hfne hfinjR (hf hfinj)

end

section
open Set

theorem linearMap_level_section_convexHull_pair_subsingleton_of_apply_ne
    {E : Type*} [AddCommGroup E] [Module ℝ E] {a b : E} (hab : a ≠ b)
    (f : E →ₗ[ℝ] ℝ) (r : ℝ) (ha : f a ≠ r) :
    (convexHull ℝ ({a, b} : Set E) ∩ {x | f x = r}).Subsingleton := by
  classical
  by_cases hfab : f a = f b
  · rintro x ⟨hx, hfx⟩
    rw [convexHull_pair, segment_eq_image_lineMap] at hx
    obtain ⟨t, -, rfl⟩ := hx
    change f (t • (b - a) + a) = r at hfx
    apply (ha ?_).elim
    calc
      f a = f (t • (b - a) + a) := by
        simp only [map_add, map_smul, map_sub, smul_eq_mul, hfab, sub_self, mul_zero,
          zero_add]
      _ = r := hfx
  · have hcard : ({a, b} : Finset E).card = 2 := by simp [hab]
    have hfinj : InjOn f ((({a, b} : Finset E) : Set E)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with (rfl | rfl) <;> rcases hy with (rfl | rfl)
      · rfl
      · exact (hfab hxy).elim
      · exact (hfab hxy.symm).elim
      · rfl
    have hsegment := injOn_linearMap_convexHull_of_card_eq_two
      ({a, b} : Finset E) hcard f hfinj
    rintro x ⟨hx, hfx⟩ y ⟨hy, hfy⟩
    apply hsegment
    · simpa only [Finset.coe_pair] using hx
    · simpa only [Finset.coe_pair] using hy
    · exact hfx.trans hfy.symm

theorem height_section_encard_le_two_of_boundary_vertices
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 1 L) {a b : E}
    (ha : {a} ∈ (boundaryComplex 1 L).faces)
    (hb : {b} ∈ (boundaryComplex 1 L).faces)
    (f : E →ₗ[ℝ] ℝ) (r : ℝ) (hfa : f a ≠ r) (hfb : f b ≠ r)
    (hother : ∀ v ∈ L.vertices, v ≠ a → v ≠ b → f v < r) :
    (L.space ∩ {x | f x = r}).encard ≤ 2 := by
  obtain ⟨a', haneighbors⟩ :=
    (hL.mem_boundaryComplex_iff_unique_coface L (s := ({a} : Finset E)) (by simp)).mp ha
  obtain ⟨b', hbneighbors⟩ :=
    (hL.mem_boundaryComplex_iff_unique_coface L (s := ({b} : Finset E)) (by simp)).mp hb
  have ha'N : a' ∈ {w | w ∉ ({a} : Finset E) ∧ insert w {a} ∈ L.faces} := by
    rw [haneighbors]
    exact Set.mem_singleton a'
  have hb'N : b' ∈ {w | w ∉ ({b} : Finset E) ∧ insert w {b} ∈ L.faces} := by
    rw [hbneighbors]
    exact Set.mem_singleton b'
  have haa' : a ≠ a' := (Finset.notMem_singleton.mp ha'N.1).symm
  have hbb' : b ≠ b' := (Finset.notMem_singleton.mp hb'N.1).symm
  let A := convexHull ℝ ((({a, a'} : Finset E) : Set E)) ∩ {x | f x = r}
  let B := convexHull ℝ ((({b, b'} : Finset E) : Set E)) ∩ {x | f x = r}
  have hA : A.Subsingleton := by
    simpa only [A, Finset.coe_pair] using
      linearMap_level_section_convexHull_pair_subsingleton_of_apply_ne haa' f r hfa
  have hB : B.Subsingleton := by
    simpa only [B, Finset.coe_pair] using
      linearMap_level_section_convexHull_pair_subsingleton_of_apply_ne hbb' f r hfb
  have hsub : L.space ∩ {x | f x = r} ⊆ A ∪ B := by
    rintro x ⟨hxL, hfx⟩
    obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hxL
    by_cases has : a ∈ s
    · apply Or.inl
      refine ⟨convexHull_mono (Finset.coe_subset.mpr ?_) hxs, hfx⟩
      intro v hv
      by_cases hva : v = a
      · exact hva ▸ Finset.mem_insert_self a {a'}
      · have hav : ({a, v} : Finset E) ∈ L.faces := by
          apply L.down_closed hs _ (Finset.insert_nonempty a {v})
          intro z hz
          rcases Finset.mem_insert.mp hz with hza | hzv
          · exact hza ▸ has
          · exact Finset.mem_singleton.mp hzv ▸ hv
        have hvN : v ∈ {w | w ∉ ({a} : Finset E) ∧ insert w {a} ∈ L.faces} := by
          refine ⟨Finset.notMem_singleton.mpr hva, ?_⟩
          simpa only [Finset.pair_comm] using hav
        have hva' : v = a' := by
          rw [haneighbors] at hvN
          exact Set.mem_singleton_iff.mp hvN
        subst v
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a')
    · by_cases hbs : b ∈ s
      · apply Or.inr
        refine ⟨convexHull_mono (Finset.coe_subset.mpr ?_) hxs, hfx⟩
        intro v hv
        by_cases hvb : v = b
        · exact hvb ▸ Finset.mem_insert_self b {b'}
        · have hbv : ({b, v} : Finset E) ∈ L.faces := by
            apply L.down_closed hs _ (Finset.insert_nonempty b {v})
            intro z hz
            rcases Finset.mem_insert.mp hz with hzb | hzv
            · exact hzb ▸ hbs
            · exact Finset.mem_singleton.mp hzv ▸ hv
          have hvN : v ∈ {w | w ∉ ({b} : Finset E) ∧ insert w {b} ∈ L.faces} := by
            refine ⟨Finset.notMem_singleton.mpr hvb, ?_⟩
            simpa only [Finset.pair_comm] using hbv
          have hvb' : v = b' := by
            rw [hbneighbors] at hvN
            exact Set.mem_singleton_iff.mp hvN
          subst v
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b')
      · have hslt : (s : Set E) ⊆ {z | f z < r} := by
          intro v hv
          apply hother v
          · change {v} ∈ L.faces
            exact L.down_closed hs (Finset.singleton_subset_iff.mpr hv)
              (Finset.singleton_nonempty v)
          · intro hva
            exact has (hva ▸ hv)
          · intro hvb
            exact hbs (hvb ▸ hv)
        have hxlt := convexHull_min hslt (convex_halfSpace_lt f.isLinear r) hxs
        exact ((ne_of_lt hxlt) hfx).elim
  calc
    (L.space ∩ {x | f x = r}).encard ≤ (A ∪ B).encard := encard_mono hsub
    _ ≤ A.encard + B.encard := encard_union_le A B
    _ ≤ 1 + 1 := add_le_add
      (encard_le_one_iff_subsingleton.mpr hA)
      (encard_le_one_iff_subsingleton.mpr hB)
    _ = 2 := by norm_num

end

section
open Set

theorem singleton_mem_faces_of_mem_space_of_card_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (hcard : ∀ s ∈ K.faces, s.card ≤ 1)
    {x : E} (hx : x ∈ K.space) : {x} ∈ K.faces := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  have hsne := K.nonempty_of_mem_faces hs
  have hscard : s.card = 1 := by
    exact le_antisymm (hcard s hs) (Finset.card_pos.mpr hsne)
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hscard
  have hxv : x = v := by
    simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using hxs
  rwa [hxv]

theorem boundaryComplex_space_eq_simplexBoundary_of_space_eq_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    (hspace : N.space = convexHull ℝ (T : Set E)) :
    (boundaryComplex 2 N).space = (simplexBoundary T hT).space := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let S := simplexComplex T hT
  let _ : Finite S.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hSspace : S.space = convexHull ℝ (T : Set E) := by
    apply simplexComplex_space T hT
    apply Finset.card_pos.mp
    rw [hcard]
    norm_num
  have hball : IsPLBall 2 N.space := by
    rw [hspace]
    exact isPLBall_convexHull_of_affineIndependent T hT hcard
  have hid : IsPLHomeomorphOn (id : E → E) N.space S.space := by
    rw [hspace, hSspace]
    exact (isPolyhedron_convexHull_of_affineIndependent T hT).isPLHomeomorphOn_id
  have hboundary := boundaryComplex_space_of_isPLHomeomorphOn
    N S hball.isCombinatorialManifoldWithBoundary hid
  change (boundaryComplex 2 (simplexComplex T hT)).space =
    id '' (boundaryComplex 2 N).space at hboundary
  rw [boundaryComplex_simplexComplex hT hcard] at hboundary
  simpa only [Set.image_id] using hboundary.symm

theorem singleton_mem_boundaryComplex_of_mem_triangle_vertex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    (hspace : N.space = convexHull ℝ (T : Set E)) {q : E} (hq : q ∈ T) :
    {q} ∈ (boundaryComplex 2 N).faces := by
  have hqface : ({q} : Finset E) ∈ (simplexBoundary T hT).faces := by
    refine ⟨Finset.singleton_subset_iff.mpr hq, Finset.singleton_nonempty q, ?_⟩
    intro heq
    have : ({q} : Finset E).card = 3 := heq ▸ hcard
    simp only [Finset.card_singleton] at this
    omega
  have hqspace : q ∈ (boundaryComplex 2 N).space := by
    rw [boundaryComplex_space_eq_simplexBoundary_of_space_eq_convexHull N T hT hcard hspace]
    exact (simplexBoundary T hT).convexHull_subset_space hqface
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self q)))
  obtain ⟨s, hs, hqs⟩ := (boundaryComplex 2 N).mem_space_iff.mp hqspace
  obtain ⟨m, -, hm⟩ :=
    exists_linearMap_lt_on_convexHull_sdiff_singleton T hT (by omega) hq
  have hqs' : q ∈ s := by
    by_contra hqnot
    have hslt : (s : Set E) ⊆ {x | m q < m x} := by
      intro v hv
      have hvspace : v ∈ (boundaryComplex 2 N).space :=
        (boundaryComplex 2 N).convexHull_subset_space hs
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
      have hvT : v ∈ convexHull ℝ (T : Set E) :=
        hspace ▸ boundaryComplex_space_subset 2 N hvspace
      apply hm v
      exact ⟨hvT, fun hvq => hqnot (hvq ▸ hv)⟩
    have hlt := convexHull_min hslt (convex_halfSpace_gt m.isLinear (m q)) hqs
    exact (lt_irrefl (m q) hlt).elim
  exact (boundaryComplex 2 N).down_closed hs
    (Finset.singleton_subset_iff.mpr hqs') (Finset.singleton_nonempty q)

theorem segment_subset_boundaryComplex_of_space_eq_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    (hspace : N.space = convexHull ℝ (T : Set E)) {p q : E}
    (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q) :
    segment ℝ p q ⊆ (boundaryComplex 2 N).space := by
  rw [boundaryComplex_space_eq_simplexBoundary_of_space_eq_convexHull N T hT hcard hspace,
    ← convexHull_pair]
  have hpair : ({p, q} : Finset E) ∈ (simplexBoundary T hT).faces := by
    refine ⟨?_, Finset.insert_nonempty p {q}, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxp | hxq
      · exact hxp ▸ hp
      · exact Finset.mem_singleton.mp hxq ▸ hq
    · intro heq
      have hpaircard : ({p, q} : Finset E).card = 2 := by simp [hpq]
      rw [heq, hcard] at hpaircard
      omega
  simpa only [Finset.coe_pair] using
    (simplexBoundary T hT).convexHull_subset_space hpair

theorem exists_geometricLink_boundary_pair_of_isPLBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hM : IsPLBall 2 M.space) {q : E} (hqB : {q} ∈ (boundaryComplex 2 M).faces) :
    ∃ a b, a ≠ b ∧
      {a} ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).faces ∧
      {b} ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).faces ∧
      (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).space = {a, b} := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let G := SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}
  let _ : Finite (boundaryComplex 2 M).faces :=
    (boundaryComplex_faces_finite 2 M).to_subtype
  let _ : Finite G.faces :=
    (Set.toFinite G.faces).to_subtype
  have hlinkBall : IsPLBall 1 (SimplicialComplex.geometricLink M {q}).space := by
    obtain ⟨f, hf⟩ := hM
    have hqM : {q} ∈ M.faces := boundaryComplex_faces_subset 2 M hqB
    have hqImage : q ∈ f '' (simplexBoundary (stdVertices 1)
        (stdVertices_affineIndependent 1)).space := by
      rw [← boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex (n := 1) M hf]
      exact (boundaryComplex 2 M).convexHull_subset_space hqB
        (subset_convexHull ℝ _ (Finset.mem_singleton_self q))
    exact (isPLBall_geometricLink_iff_of_isPLHomeomorphOn_stdSimplex (n := 1) M
      (f := f) hf hqM).mpr hqImage
  have hsphere : IsPLSphere 0 G.space := by
    rw [show G = SimplicialComplex.geometricLink (boundaryComplex 2 M) {q} from rfl,
      geometricLink_boundaryComplex (n := 1) M q]
    exact isPLSphere_boundaryComplex_space_of_isPLBall
      (SimplicialComplex.geometricLink M {q}) hlinkBall
  obtain ⟨a, b, hab, hspace⟩ := isPLSphere_zero_iff.mp hsphere
  have haS : a ∈ G.space := hspace.symm.subset (Set.mem_insert a {b})
  have hbS : b ∈ G.space := hspace.symm.subset (Set.mem_insert_iff.mpr (Or.inr rfl))
  have hcardG : ∀ s ∈ G.faces, s.card ≤ 1 := fun s hs => by
    simpa only [Nat.zero_add] using card_le_of_isPLSphere G hsphere hs
  exact ⟨a, b, hab,
    singleton_mem_faces_of_mem_space_of_card_le_one G hcardG haS,
    singleton_mem_faces_of_mem_space_of_card_le_one G hcardG hbS, hspace⟩

end

section
open Set Topology

theorem height_section_subsingleton_of_boundary_vertices_of_one_low
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 1 L) {a b : E}
    (hb : {b} ∈ (boundaryComplex 1 L).faces)
    (f : E →ₗ[ℝ] ℝ) (r : ℝ) (hfa : f a < r) (hfb : f b ≠ r)
    (hother : ∀ v ∈ L.vertices, v ≠ a → v ≠ b → f v < r) :
    (L.space ∩ {x | f x = r}).Subsingleton := by
  rcases lt_or_gt_of_ne hfb with hfblt | hfbgt
  · rintro x ⟨hxL, hfx⟩
    obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hxL
    have hslt : (s : Set E) ⊆ {z | f z < r} := by
      intro v hv
      have hvL : v ∈ L.vertices := by
        change {v} ∈ L.faces
        exact L.down_closed hs (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v)
      by_cases hva : v = a
      · exact hva ▸ hfa
      · by_cases hvb : v = b
        · exact hvb ▸ hfblt
        · exact hother v hvL hva hvb
    have hxlt := convexHull_min hslt (convex_halfSpace_lt f.isLinear r) hxs
    exact ((ne_of_lt hxlt) hfx).elim
  · apply height_section_subsingleton_of_unique_high_boundary_vertex L hL hb f r hfbgt
    intro v hv hvb
    by_cases hva : v = a
    · exact hva ▸ hfa
    · exact hother v hv hva hvb

theorem singleton_mem_boundaryComplex_of_common_triangle_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (M N : Geometry.SimplicialComplex ℝ E)
    [Finite N.faces]
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    (hNspace : N.space = convexHull ℝ (T : Set E))
    (hboundary : (boundaryComplex 2 M).space = (boundaryComplex 2 N).space)
    {q : E} (hq : q ∈ T) : {q} ∈ (boundaryComplex 2 M).faces := by
  have hqN := singleton_mem_boundaryComplex_of_mem_triangle_vertex N T hT hcard hNspace hq
  have hqMspace : q ∈ (boundaryComplex 2 M).space := by
    rw [hboundary]
    exact (boundaryComplex 2 N).convexHull_subset_space hqN
      (subset_convexHull ℝ _ (by simp))
  obtain ⟨s, hs, hqs⟩ := (boundaryComplex 2 M).mem_space_iff.mp hqMspace
  obtain ⟨m, -, hm⟩ :=
    exists_linearMap_lt_on_convexHull_sdiff_singleton T hT (by omega) hq
  have hqs' : q ∈ s := by
    by_contra hqnot
    have hslt : (s : Set E) ⊆ {x | m q < m x} := by
      intro v hv
      have hvM : v ∈ (boundaryComplex 2 M).space :=
        (boundaryComplex 2 M).convexHull_subset_space hs
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
      have hvN : v ∈ N.space :=
        boundaryComplex_space_subset 2 N (hboundary ▸ hvM)
      apply hm v
      exact ⟨hNspace ▸ hvN, fun hvq => hqnot (hvq ▸ hv)⟩
    have hlt := convexHull_min hslt (convex_halfSpace_gt m.isLinear (m q)) hqs
    exact (lt_irrefl (m q) hlt).elim
  exact (boundaryComplex 2 M).down_closed hs
    (Finset.singleton_subset_iff.mpr hqs') (Finset.singleton_nonempty q)

theorem eventually_notMem_heightSingularPoints_of_triangle_vertex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    (R M N : Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite M.faces]
    [Finite N.faces] (hR : IsPLSphere 2 R.space) (hMR : M.faces ⊆ R.faces)
    (hcover : ∀ s ∈ R.faces, s ∈ M.faces ∨ s ∈ N.faces)
    (hM : IsPLBall 2 M.space) (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    {p q : E} (hp : p ∈ T) (hq : q ∈ T)
    (hNspace : N.space = convexHull ℝ (T : Set E))
    (hboundaryMN : (boundaryComplex 2 M).space = (boundaryComplex 2 N).space)
    (ℓ : E →L[ℝ] ℝ)
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q)
    (hboundary : ∀ᶠ x in 𝓝 q,
      x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      InjOn f (insert q R.vertices ∪ (T : Set E)) →
      (∀ x ∈ convexHull ℝ (T : Set E) \ {p}, f p < f x) →
        q ∉ heightSingularPoints R.space f := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let L := SimplicialComplex.geometricLink M {q}
  let _ : Finite L.faces :=
    ((Set.toFinite M.faces).subset (SimplicialComplex.geometricLink_le M {q})).to_subtype
  let _ : Finite (boundaryComplex 2 M).faces :=
    (boundaryComplex_faces_finite 2 M).to_subtype
  have hqM : {q} ∈ (boundaryComplex 2 M).faces :=
    singleton_mem_boundaryComplex_of_common_triangle_boundary M N T hT hcard hNspace
      hboundaryMN hq
  have hqR : {q} ∈ R.faces := hMR (boundaryComplex_faces_subset 2 M hqM)
  obtain ⟨a, b, hab, ha, hb, hpair⟩ :=
    exists_geometricLink_boundary_pair_of_isPLBall M hM hqM
  have hman : IsCombinatorialManifoldWithBoundary 2 M :=
    hM.isCombinatorialManifoldWithBoundary
  have hlinkBall : IsPLBall 1 L.space := by
    have h := ((hman.mem_boundaryComplex_faces_iff M).mp hqM).2.2
    simpa only [L, Finset.card_singleton, Nat.reduceSub] using h
  have hlink : IsCombinatorialManifoldWithBoundary 1 L :=
    hlinkBall.isCombinatorialManifoldWithBoundary
  have haB : {a} ∈ (boundaryComplex 1 L).faces := by
    change {a} ∈ (boundaryComplex 1 (SimplicialComplex.geometricLink M {q})).faces
    rw [← geometricLink_boundaryComplex (n := 1) M q]
    exact ha
  have hbB : {b} ∈ (boundaryComplex 1 L).faces := by
    change {b} ∈ (boundaryComplex 1 (SimplicialComplex.geometricLink M {q})).faces
    rw [← geometricLink_boundaryComplex (n := 1) M q]
    exact hb
  have hside := geometricLink_vertices_lt_of_halfSpace_boundary_germ
    M hM ℓ hqM ha hb hab hhalf hboundary
  have hvertices : (insert q L.vertices).Finite := by
    apply Set.Finite.insert
    exact Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite L.faces)
  have horder := eventually_preserves_strict_order hvertices ℓ
  have haBM : {a} ∈ (boundaryComplex 2 M).faces :=
    SimplicialComplex.geometricLink_le (boundaryComplex 2 M) {q} ha
  have hbBM : {b} ∈ (boundaryComplex 2 M).faces :=
    SimplicialComplex.geometricLink_le (boundaryComplex 2 M) {q} hb
  have haR : a ∈ R.vertices :=
    hMR (boundaryComplex_faces_subset 2 M haBM)
  have hbR : b ∈ R.vertices :=
    hMR (boundaryComplex_faces_subset 2 M hbBM)
  have haq : a ≠ q := ne_of_mem_of_not_mem
    ((SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).vertices_subset_space ha)
    (notMem_geometricLink_space (boundaryComplex 2 M))
  have hbq : b ≠ q := ne_of_mem_of_not_mem
    ((SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).vertices_subset_space hb)
    (notMem_geometricLink_space (boundaryComplex 2 M))
  filter_upwards [horder] with f hforder
  intro hfinj hstrict
  have hfinjR : InjOn f (insert q R.vertices) := hfinj.mono subset_union_left
  have hfinjT : InjOn f (T : Set E) := hfinj.mono subset_union_right
  have hfa : f a ≠ f q := fun heq => haq (hfinjR (by simp [haR]) (by simp) heq)
  have hfb : f b ≠ f q := fun heq => hbq (hfinjR (by simp [hbR]) (by simp) heq)
  have hother : ∀ v ∈ L.vertices, v ≠ a → v ≠ b → f v < f q := by
    intro v hv hva hvb
    exact hforder v (by simp [hv]) q (by simp) (hside v hv hva hvb)
  have hcap := geometricLink_section_subsingleton_of_simplex_vertex
    T hT hcard hq N hNspace f hfinjT
  have hfne : f ≠ 0 := by
    obtain ⟨u, hu, v, hv, huv⟩ :=
      Finset.one_lt_card.mp (show 1 < T.card by omega)
    intro hfzero
    apply huv
    apply hfinjT hu hv
    simp only [hfzero, zero_apply]
  have hfull : ((SimplicialComplex.geometricLink R {q}).space ∩
      {x | f x = f q}).encard ≤ 2 := by
    by_cases hqp : q = p
    · subst q
      have hcapEmpty : (SimplicialComplex.geometricLink N {p}).space ∩
          {x | f x = f p} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨hxN, hfx⟩
        have hxT : x ∈ convexHull ℝ (T : Set E) :=
          hNspace ▸ space_mono_of_faces_subset
            (SimplicialComplex.geometricLink_le N {p}) hxN
        have hxp : x ≠ p :=
          ne_of_mem_of_not_mem hxN (notMem_geometricLink_space N)
        exact (ne_of_lt (hstrict x ⟨hxT, hxp⟩)) hfx.symm
      have hret : (L.space ∩ {x | f x = f p}).encard ≤ 2 := by
        simpa only [ContinuousLinearMap.coe_coe] using
          height_section_encard_le_two_of_boundary_vertices L hlink haB hbB
            f.toLinearMap (f p) hfa hfb hother
      have hsub : (SimplicialComplex.geometricLink R {p}).space ∩
          {x | f x = f p} ⊆ L.space ∩ {x | f x = f p} := by
        rintro x ⟨hxR, hfx⟩
        rcases geometricLink_space_subset_union_of_faces_cover R M N hcover hxR with hxM | hxN
        · exact ⟨hxM, hfx⟩
        · have : x ∈ (SimplicialComplex.geometricLink N {p}).space ∩
              {x | f x = f p} := ⟨hxN, hfx⟩
          rw [hcapEmpty] at this
          exact this.elim
      exact (encard_mono hsub).trans hret
    · have hsegN : segment ℝ q p ⊆ (boundaryComplex 2 N).space :=
        segment_subset_boundaryComplex_of_space_eq_convexHull N T hT hcard hNspace
          hq hp hqp
      have hray : ∀ t : ℝ, 0 < t → t ≤ 1 →
          q + t • (p - q) ∈ (boundaryComplex 2 M).space := by
        intro t ht ht1
        rw [hboundaryMN]
        apply hsegN
        simpa only [AffineMap.lineMap_apply_module', add_comm] using
          lineMap_mem_segment ℝ q p ⟨ht.le, ht1⟩
      obtain ⟨c, hc, hz⟩ := exists_ray_mem_geometricLink_space
        (boundaryComplex 2 M) hqM hray (Ne.symm hqp)
      have hzpair : q + c • (p - q) = a ∨ q + c • (p - q) = b := by
        rw [hpair] at hz
        exact hz
      have hfpq : f p < f q :=
        hstrict q ⟨subset_convexHull ℝ (T : Set E) hq, by simpa only [mem_singleton_iff]⟩
      have hzlt : f (q + c • (p - q)) < f q := by
        have hmul : c * (f p - f q) < 0 :=
          mul_neg_of_pos_of_neg hc (sub_neg.mpr hfpq)
        simp only [map_add, map_smul, map_sub, smul_eq_mul]
        linarith
      have hret : (L.space ∩ {x | f x = f q}).Subsingleton := by
        rcases hzpair with hza | hzb
        · have hfalt : f a < f q := by rwa [hza] at hzlt
          simpa only [ContinuousLinearMap.coe_coe] using
            height_section_subsingleton_of_boundary_vertices_of_one_low
              L hlink hbB f.toLinearMap (f q) hfalt hfb hother
        · have hfblt : f b < f q := by rwa [hzb] at hzlt
          simpa only [ContinuousLinearMap.coe_coe] using
            height_section_subsingleton_of_boundary_vertices_of_one_low
              L hlink haB f.toLinearMap (f q) hfblt hfa
                (fun v hv hvb hva => hother v hv hva hvb)
      exact geometricLink_section_encard_le_two_of_faces_cover R M N hcover f hret hcap
  exact notMem_heightSingularPoints_of_geometricLink_section_encard_le_two_of_injOn
    hdimE R hR hqR f hfne hfinjR hfull

end

theorem mem_or_exists_mem_openSimplex_erase_of_mem_simplexBoundary_space
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    {q : E} (hq : q ∈ (simplexBoundary T hT).space) :
    q ∈ T ∨ ∃ a ∈ T, q ∈ Analysis.Convex.openSimplex (T.erase a) := by
  obtain ⟨s, hs, hqs⟩ := exists_face_mem_openSimplex (simplexBoundary T hT) hq
  have hscard_pos : 0 < s.card := Finset.card_pos.mpr hs.2.1
  have hscard_le : s.card ≤ 2 := by
    have hproper : s ⊂ T :=
      ⟨hs.1, fun hTs => hs.2.2 (Finset.Subset.antisymm hs.1 hTs)⟩
    have hlt := Finset.card_lt_card hproper
    omega
  by_cases hscard : s.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hscard
    have hqa : q = a := by
      have hqconv := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull ({a} : Finset E) hqs
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hqconv
    left
    exact hqa ▸ hs.1 (Finset.mem_singleton_self a)
  · have hscard_two : s.card = 2 := by omega
    obtain ⟨a, haT, has⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega : s.card < T.card)
    have hserase : s = T.erase a := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        exact Finset.mem_erase.mpr ⟨fun hva => has (hva ▸ hv), hs.1 hv⟩
      · rw [Finset.card_erase_of_mem haT, hcard, hscard_two]
    exact Or.inr ⟨a, haT, hserase ▸ hqs⟩

theorem eventually_notMem_heightSingularPoints_on_triangle_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    (R M N : Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite M.faces]
    [Finite N.faces] (hR : IsPLSphere 2 R.space) (hMR : M.faces ⊆ R.faces)
    (hcover : ∀ s ∈ R.faces, s ∈ M.faces ∨ s ∈ N.faces)
    (hM : IsPLBall 2 M.space) (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    (hNspace : N.space = convexHull ℝ (T : Set E))
    (hboundaryMN : (boundaryComplex 2 M).space = (boundaryComplex 2 N).space)
    (z : E) (ℓ : E →L[ℝ] ℝ)
    (hhalf : ∀ q ∈ (boundaryComplex 2 M).space \ {z},
      ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q)
    (hboundary : ∀ q ∈ (boundaryComplex 2 M).space \ {z},
      ∀ᶠ x in 𝓝 q,
        x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∀ p ∈ T,
      InjOn f (R.vertices ∪ (T : Set E)) →
      (∀ x ∈ convexHull ℝ (T : Set E) \ {p}, f p < f x) →
      ∀ q ∈ (boundaryComplex 2 M).vertices \ {z},
        q ∉ heightSingularPoints R.space f := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let _ : Finite (boundaryComplex 2 M).faces :=
    (boundaryComplex_faces_finite 2 M).to_subtype
  have hboundaryN : (boundaryComplex 2 N).space = (simplexBoundary T hT).space :=
    boundaryComplex_space_eq_simplexBoundary_of_space_eq_convexHull N T hT hcard hNspace
  have hV : ((boundaryComplex 2 M).vertices \ {z}).Finite :=
    (Set.Finite.preimage Finset.singleton_injective.injOn
      (Set.toFinite (boundaryComplex 2 M).faces)).subset sdiff_subset
  have hall : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      ∀ q ∈ (boundaryComplex 2 M).vertices \ {z}, ∀ p ∈ (T : Set E),
        InjOn f (R.vertices ∪ (T : Set E)) →
        (∀ x ∈ convexHull ℝ (T : Set E) \ {p}, f p < f x) →
          q ∉ heightSingularPoints R.space f := by
    rw [hV.eventually_all]
    intro q hq
    rw [T.finite_toSet.eventually_all]
    intro p hp
    have hqMspace : q ∈ (boundaryComplex 2 M).space :=
      (boundaryComplex 2 M).vertices_subset_space hq.1
    have hqz : q ≠ z := by simpa only [mem_singleton_iff] using hq.2
    have hqNspace : q ∈ (boundaryComplex 2 N).space := hboundaryMN ▸ hqMspace
    have hqsimplex : q ∈ (simplexBoundary T hT).space := hboundaryN ▸ hqNspace
    have hqR : q ∈ R.vertices := by
      exact hMR (boundaryComplex_faces_subset 2 M hq.1)
    rcases mem_or_exists_mem_openSimplex_erase_of_mem_simplexBoundary_space
      T hT hcard hqsimplex with hqT | ⟨a, ha, hqopen⟩
    · have hcorner := eventually_notMem_heightSingularPoints_of_triangle_vertex
        hdimE R M N hR hMR hcover hM T hT hcard hp hqT hNspace hboundaryMN ℓ
        (hhalf q ⟨hqMspace, hqz⟩) (hboundary q ⟨hqMspace, hqz⟩)
      filter_upwards [hcorner] with f hf
      intro hfinj hstrict
      apply hf
      · simpa only [insert_eq_of_mem hqR] using hfinj
      · exact hstrict
    · have hfacet : convexHull ℝ ((T.erase a : Finset E) : Set E) ⊆
          (boundaryComplex 2 M).space := by
        rw [hboundaryMN, hboundaryN]
        exact (simplexBoundary T hT).convexHull_subset_space
          (erase_mem_simplexBoundary_faces hT (by omega) ha)
      have hseam := eventually_notMem_heightSingularPoints_of_triangle_facet
        hdimE R M N hR hMR hcover hM T hT hcard ha hqopen hNspace hq.1 hfacet ℓ
        (hhalf q ⟨hqMspace, hqz⟩) (hboundary q ⟨hqMspace, hqz⟩)
      filter_upwards [hseam] with f hf
      intro hfinj _
      apply hf
      simpa only [insert_eq_of_mem hqR] using hfinj
  filter_upwards [hall] with f hf
  intro p hp hfinj hstrict q hq
  exact hf q hq p hp hfinj hstrict

end DifferentialGeometry.Topology.PiecewiseLinear
