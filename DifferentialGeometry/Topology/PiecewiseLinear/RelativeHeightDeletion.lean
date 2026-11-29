/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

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
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Sort
public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Topology.PiecewiseLinear.Barycentric
public import DifferentialGeometry.Topology.PiecewiseLinear.CapLevelPolygons
public import DifferentialGeometry.Topology.PiecewiseLinear.FiniteGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightChart
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularLevelPolygons
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHeightTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightTriangleStability
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldConnectivity
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplexTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.TriangleEdgeLink

@[expose] public section

section FaceLevelPolygons

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_openSimplex_of_forall_mem_convexHull_iff
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    {x y : E} (hx : x ∈ Analysis.Convex.openSimplex s) (hy : y ∈ K.space)
    (hfaces : ∀ t ∈ K.faces,
      y ∈ convexHull ℝ (t : Set E) ↔ x ∈ convexHull ℝ (t : Set E)) :
    y ∈ Analysis.Convex.openSimplex s := by
  have ht := carrierFace_mem hy
  have hyt := mem_openSimplex_carrierFace hy
  have hys : y ∈ convexHull ℝ (s : Set E) :=
    (hfaces s hs).mpr (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull s hx)
  have hxt : x ∈ convexHull ℝ (carrierFace K y : Set E) :=
    (hfaces _ ht).mp (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ hyt)
  have heq : s = carrierFace K y := Finset.Subset.antisymm
    (face_subset_of_mem_openSimplex_of_mem_convexHull K hs ht hx hxt)
    (face_subset_of_mem_openSimplex_of_mem_convexHull K ht hs hyt hys)
  rwa [heq]

theorem openSimplex_inter_fiber_subset_of_mem_levelPolygon [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    {J : Set E} (hJ : J ∈ levelPolygons K.space ℓ (ℓ p))
    {s : Finset E} (hs : s ∈ K.faces) {q : E} (hqs : q ∈ Analysis.Convex.openSimplex s)
    (hqJ : q ∈ J) (hqp : q ≠ p) :
    Analysis.Convex.openSimplex s ∩ {x | ℓ x = ℓ p} ⊆ J := by
  have hpnot : p ∉ Analysis.Convex.openSimplex s := by
    intro hps
    have hs_eq := face_eq_of_mem_openSimplex K hs hp hps (mem_openSimplex_singleton p)
    have hqp' : q = p := by
      simpa only [hs_eq, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull s hqs
    exact hqp hqp'
  let U := Analysis.Convex.openSimplex s ∩ {x | ℓ x = ℓ p}
  have hU : IsPreconnected U :=
    ((convex_openSimplex s).inter ((convex_singleton (ℓ p)).linear_preimage ℓ)).isPreconnected
  have hUK : U ⊆ K.space ∩ {x | ℓ x = ℓ p} := fun _ hx =>
    ⟨K.convexHull_subset_space hs (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull s hx.1), hx.2⟩
  let _ : PreconnectedSpace U := Subtype.preconnectedSpace hU
  have hclosed : IsClosed (Subtype.val ⁻¹' J : Set U) :=
    hJ.1.isPolyhedron.isClosed.preimage continuous_subtype_val
  have hopen : IsOpen (Subtype.val ⁻¹' J : Set U) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hlocal := eventually_mem_fiber_iff_mem_levelPolygon_of_ne_vertex K hK hdimE ℓ hℓ
      hinj hp hJ hy (fun heq => hpnot (heq ▸ y.property.1))
    have hn : J ∈ 𝓝[U] (y : E) := by
      apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      refine ⟨{z | z ∈ K.space ∩ {w | ℓ w = ℓ p} → z ∈ J}, ?_, ?_⟩
      · exact hlocal.mono fun _ hz => hz.mp
      · rintro z ⟨hz, hzU⟩
        exact hz (hUK hzU)
    rwa [nhdsWithin_eq_map_subtype_coe] at hn
  have hfull : (Subtype.val ⁻¹' J : Set U) = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨q, hqs, (hJ.2 hqJ).2⟩, hqJ⟩
  intro x hx
  exact (show (⟨x, hx⟩ : U) ∈ (Subtype.val ⁻¹' J : Set U) by rw [hfull]; trivial)

end DifferentialGeometry.Topology.PiecewiseLinear

end FaceLevelPolygons

section HeightFaceStability

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem exists_height_ordered_triangle_vertices {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hcard : s.card = 3)
    (ℓ : E →L[ℝ] ℝ) (hinj : InjOn ℓ (s : Set E)) :
    ∃ v : Fin 3 → E, range v = (s : Set E) ∧ AffineIndependent ℝ v ∧
      StrictMono (ℓ ∘ v) := by
  classical
  let : LinearOrder s := LinearOrder.lift' (fun x : s => ℓ x)
    (fun x y h => Subtype.ext (hinj x.property y.property h))
  let e : Fin 3 ≃o s := Fintype.orderIsoFinOfCardEq s (by simpa using hcard)
  refine ⟨fun i => e i, ?_, hs.comp_embedding e.toEquiv.toEmbedding, ?_⟩
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  · exact e.strictMono

theorem eventually_exists_isPLHomeomorphOn_face_fiber_preserving_subfaces
    {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) (hcard : s.card = 3)
    (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ) (ℓ : E →L[ℝ] ℝ)
    (hheight : ∀ x, ℓ (H x) = ℓ x) (hinj : InjOn ℓ (s : Set E)) {p : E}
    (hunique : ∀ v ∈ s, ℓ v = ℓ p → v = p) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ g : E → E,
      IsPLHomeomorphOn g (convexHull ℝ (s : Set E) ∩ {x | f (H x) = f (H p)})
        (convexHull ℝ (s : Set E) ∩ {x | ℓ x = ℓ p}) ∧
      ∀ t ⊆ s, ∀ x ∈ convexHull ℝ (s : Set E) ∩ {x | f (H x) = f (H p)},
        g x ∈ convexHull ℝ (t : Set E) ↔ x ∈ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨v, hv, hvind, hvmono⟩ := exists_height_ordered_triangle_vertices hs hcard ℓ hinj
  let T : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}
  let A := triangleAffineMap v
  have hT : IsHPolytope T := isHPolytope_coordinate_triangle
  have hAimage : A '' T = convexHull ℝ (s : Set E) := by
    rw [← hv]
    exact triangleAffineMap_image v
  have hApl := isPiecewiseAffineOn_of_affine_of_isHPolytope A hT
  have hA : IsPLHomeomorphOn A T (convexHull ℝ (s : Set E)) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hT.isPolyhedron hApl
      ⟨fun _ hz => hAimage.subset ⟨_, hz, rfl⟩,
        (triangleAffineMap_injective hvind).injOn, fun _ hx => hAimage.symm.subset hx⟩
  have hG : IsPiecewiseAffineOn (H ∘ A) T := by
    simpa only [preimage_univ, inter_univ] using hH.isPiecewiseAffineOn.comp hApl
  have hlin : ∀ z : ℝ × ℝ, ℓ (H (A z)) =
      (ℓ (v 2) - ℓ (v 0)) * z.1 + (ℓ (v 1) - ℓ (v 0)) * z.2 + ℓ (v 0) := by
    intro z
    rw [hheight]
    dsimp only [A]
    rw [triangleAffineMap_apply, map_add, map_add, map_smul, map_smul, map_sub, map_sub]
    simp only [smul_eq_mul]
    ring
  have hv0 : ℓ (v 0) < ℓ (v 1) := hvmono (by decide : (0 : Fin 3) < 1)
  have hv1 : ℓ (v 1) < ℓ (v 2) := hvmono (by decide : (1 : Fin 3) < 2)
  have hverts : ∀ z ∈ ({(0, 0), (0, 1), (1, 0)} : Set (ℝ × ℝ)), A z ∈ s := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · simpa [A, triangleAffineMap_apply] using hv.subset (mem_range_self (0 : Fin 3))
    · simpa [A, triangleAffineMap_apply] using hv.subset (mem_range_self (1 : Fin 3))
    · simpa [A, triangleAffineMap_apply] using hv.subset (mem_range_self (2 : Fin 3))
  have hlocal := eventually_exists_isPLHomeomorphOn_triangle_fiber_preserving_edges hG ℓ
    (by linarith : 0 < ℓ (v 1) - ℓ (v 0))
    (by linarith : ℓ (v 1) - ℓ (v 0) < ℓ (v 2) - ℓ (v 0))
    (fun z _ _ _ => hlin z) (p := H p) (by
      intro z hz heq
      apply congrArg H
      apply hunique _ (hverts z hz)
      simpa only [Function.comp_apply, hheight] using heq)
  filter_upwards [hlocal] with f hf
  obtain ⟨g, hg, hedges⟩ := hf
  let P : (E →L[ℝ] ℝ) → Set (ℝ × ℝ) := fun k =>
    {z | z ∈ T ∧ k (H (A z)) = k (H p)}
  let Q : (E →L[ℝ] ℝ) → Set E := fun k =>
    convexHull ℝ (s : Set E) ∩ {x | k (H x) = k (H p)}
  have hg' : IsPLHomeomorphOn g (P f) (P ℓ) := hg
  have hPold : IsPolyhedron (P ℓ) := by
    have hpoly := hT.inter_preimage (isHPolytope_singleton (ℓ p))
      (ℓ.toLinearMap.toAffineMap.comp A)
    convert hpoly.isPolyhedron using 1
    ext z
    simp [P, hheight]
  have hPnew : IsPolyhedron (P f) := by
    have hpoly := hg'.isPolyhedron_preimage hPold (Subset.refl _)
    have heq : P f ∩ g ⁻¹' P ℓ = P f := inter_eq_left.mpr hg'.bijOn.mapsTo
    rwa [heq] at hpoly
  have hPQ : ∀ k, A '' P k = Q k := by
    intro k
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hA.bijOn.mapsTo hz.1, hz.2⟩
    · rintro ⟨hx, hlevel⟩
      obtain ⟨z, hz, rfl⟩ := hA.bijOn.surjOn hx
      exact ⟨z, ⟨hz, hlevel⟩, rfl⟩
  have hAnew : IsPLHomeomorphOn A (P f) (Q f) := by
    simpa only [hPQ] using hA.restrict hPnew (fun _ hx => hx.1)
  have hAold : IsPLHomeomorphOn A (P ℓ) (Q ℓ) := by
    simpa only [hPQ] using hA.restrict hPold (fun _ hx => hx.1)
  let g' : E → E := A ∘ g ∘ Function.invFunOn A (P f)
  refine ⟨g', ?_, ?_⟩
  · have h := (hAnew.symm.trans hg').trans hAold
    simpa only [g', Q, hheight, Function.comp_assoc] using h
  · intro t ht x hx
    let z := Function.invFunOn A (P f) x
    have hz : z ∈ P f := hAnew.symm.bijOn.mapsTo hx
    have hAz : A z = x := hAnew.bijOn.invOn_invFunOn.2 hx
    have hgz := hg'.bijOn.mapsTo hz
    obtain ⟨hl, hb, hr⟩ := hedges z hz.1 hz.2
    have himage : v '' {i | v i ∈ t} = (t : Set E) := by
      apply Subset.antisymm
      · rintro _ ⟨i, hi, rfl⟩
        exact hi
      · intro y hy
        obtain ⟨i, rfl⟩ := hv.symm.subset (ht hy)
        exact ⟨i, hy, rfl⟩
    have hsub := triangleAffineMap_mem_convexHull_image_iff_of_preserving_edges hvind
      {i | v i ∈ t} hgz.1 hz.1 hl hb hr
    rw [himage] at hsub
    change A (g z) ∈ convexHull ℝ (t : Set E) ↔ x ∈ convexHull ℝ (t : Set E)
    rwa [← hAz]

end DifferentialGeometry.Topology.PiecewiseLinear

end HeightFaceStability

section HeightFiberGluing

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem subsingleton_convexHull_inter_fiber_of_card_le_two
    {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset E) (hs : s.card ≤ 2)
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ (s : Set E)) (r : ℝ) :
    (convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}).Subsingleton := by
  classical
  by_cases htwo : s.card = 2
  · intro x hx y hy
    exact injOn_linearMap_convexHull_of_card_eq_two s htwo ℓ hinj hx.1 hy.1
      (hx.2.trans hy.2.symm)
  · have hone : s.card ≤ 1 := by omega
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · have heq : s = {v} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hv, fun w hw => (Finset.card_le_one.mp hone) w hw v hv⟩
      rw [heq, Finset.coe_singleton, convexHull_singleton]
      rintro x ⟨hx, -⟩ y ⟨hy, -⟩
      exact hx.trans hy.symm

theorem subsingleton_inter_face_height_fibers
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hsdim : s.card ≤ 3) (htdim : t.card ≤ 3)
    (hne : s ≠ t) (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) (r : ℝ) :
    ((convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) ∩
      (convexHull ℝ (t : Set E) ∩ {x | ℓ x = r})).Subsingleton := by
  classical
  have hcard : (s ∩ t).card ≤ 2 := by
    by_contra! hbig
    have hsEq : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have htEq : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (hsEq.symm.trans htEq)
  have hverts : ((s ∩ t : Finset E) : Set E) ⊆ K.vertices := by
    intro v hv
    exact K.down_closed hs
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).1) (Finset.singleton_nonempty v)
  have hthin := subsingleton_convexHull_inter_fiber_of_card_le_two (s ∩ t) hcard ℓ
    (hinj.mono hverts) r
  intro x hx y hy
  apply hthin
  · refine ⟨?_, hx.1.2⟩
    simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs ht ⟨hx.1.1, hx.2.1⟩
  · refine ⟨?_, hy.1.2⟩
    simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs ht ⟨hy.1.1, hy.2.1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_height_fiber_of_face_maps
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : ∀ s ∈ K.faces, s.card ≤ 3) (ℓ : E →ₗ[ℝ] ℝ)
    (hinj : InjOn ℓ K.vertices) (r : ℝ) {S : Set E} {f : K.faces → E → E}
    (hf : ∀ s, IsPLHomeomorphOn (f s) (convexHull ℝ (s.val : Set E) ∩ S)
      (convexHull ℝ (s.val : Set E) ∩ {x | ℓ x = r}))
    (hcarrier : ∀ s t : K.faces, ∀ x ∈ convexHull ℝ (s.val : Set E) ∩ S,
      f s x ∈ convexHull ℝ (t.val : Set E) ↔ x ∈ convexHull ℝ (t.val : Set E)) :
    ∃ g : E → E, IsPLHomeomorphOn g (K.space ∩ S) (K.space ∩ {x | ℓ x = r}) ∧
      ∀ s, EqOn g (f s) (convexHull ℝ (s.val : Set E) ∩ S) := by
  have hQ : ∀ s : K.faces, IsPolyhedron (convexHull ℝ (s.val : Set E) ∩ {x | ℓ x = r}) := by
    intro s
    exact ((isHPolytope_convexHull_of_affineIndependent s.val (K.indep s.property)).inter_preimage
        (isHPolytope_singleton r) ℓ.toAffineMap).isPolyhedron
  have hP : ∀ s : K.faces, IsPolyhedron (convexHull ℝ (s.val : Set E) ∩ S) := by
    intro s
    have h := (hf s).isPolyhedron_preimage (hQ s) (Subset.refl _)
    have heq : (convexHull ℝ (s.val : Set E) ∩ S) ∩
        f s ⁻¹' (convexHull ℝ (s.val : Set E) ∩ {x | ℓ x = r}) =
        convexHull ℝ (s.val : Set E) ∩ S :=
      inter_eq_left.mpr (fun _ hx => (hf s).bijOn.mapsTo hx)
    rwa [heq] at h
  have hpair : Pairwise fun s t : K.faces =>
      ((convexHull ℝ (s.val : Set E) ∩ {x | ℓ x = r}) ∩
        (convexHull ℝ (t.val : Set E) ∩ {x | ℓ x = r})).Subsingleton := by
    intro s t hst
    exact subsingleton_inter_face_height_fibers K s.property t.property
      (hdim s.val s.property) (hdim t.val t.property) (fun h => hst (Subtype.ext h)) ℓ hinj r
  obtain ⟨g, hg, hgf⟩ := exists_isPLHomeomorphOn_iUnion_of_subsingleton_inter hP hf hpair (by
    intro s t x hx
    constructor
    · intro hfx
      exact ⟨(hcarrier s t x hx).mp hfx.1, hx.2⟩
    · intro hxt
      exact ⟨(hcarrier s t x hx).mpr hxt.1, ((hf s).bijOn.mapsTo hx).2⟩)
  have hcover : ∀ T : Set E,
      (⋃ s : K.faces, convexHull ℝ (s.val : Set E) ∩ T) = K.space ∩ T := by
    intro T
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hxs, hxT⟩ := mem_iUnion.mp hx
      exact ⟨K.convexHull_subset_space s.property hxs, hxT⟩
    · rintro x ⟨hxK, hxT⟩
      obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hxK
      exact mem_iUnion.mpr ⟨⟨s, hs⟩, hxs, hxT⟩
  rw [hcover, hcover] at hg
  exact ⟨g, hg, hgf⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end HeightFiberGluing

section HeightComplexStability

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem eventually_exists_isPLHomeomorphOn_height_fiber_preserving_faces
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ) (ℓ : E →L[ℝ] ℝ)
    (hheight : ∀ x, ℓ (H x) = ℓ x) (hinj : InjOn ℓ K.vertices) {p : E}
    (hunique : ∀ v ∈ K.vertices, ℓ v = ℓ p → v = p) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ g : E → E,
      IsPLHomeomorphOn g (K.space ∩ {x | f (H x) = f (H p)})
        (K.space ∩ {x | ℓ x = ℓ p}) ∧
      ∀ s ∈ K.faces, ∀ x ∈ K.space ∩ {x | f (H x) = f (H p)},
        g x ∈ convexHull ℝ (s : Set E) ↔ x ∈ convexHull ℝ (s : Set E) := by
  classical
  let ι := {s : K.faces // s.val.card = 3}
  have hvertices : ∀ s ∈ K.faces, (s : Set E) ⊆ K.vertices := by
    intro s hs v hv
    exact K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hlocal : ∀ s : ι, ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ g : E → E,
      IsPLHomeomorphOn g
        (convexHull ℝ (s.val.val : Set E) ∩ {x | f (H x) = f (H p)})
        (convexHull ℝ (s.val.val : Set E) ∩ {x | ℓ x = ℓ p}) ∧
      ∀ t ⊆ s.val.val,
        ∀ x ∈ convexHull ℝ (s.val.val : Set E) ∩ {x | f (H x) = f (H p)},
          g x ∈ convexHull ℝ (t : Set E) ↔ x ∈ convexHull ℝ (t : Set E) := by
    intro s
    exact eventually_exists_isPLHomeomorphOn_face_fiber_preserving_subfaces
      (K.indep s.val.property) s.property H hH ℓ hheight
      (hinj.mono (hvertices _ s.val.property))
      (fun v hv => hunique v (hvertices _ s.val.property hv))
  filter_upwards [Filter.eventually_all.mpr hlocal] with f hf
  choose g hg hsub using hf
  let P : ι → Set E := fun s =>
    convexHull ℝ (s.val.val : Set E) ∩ {x | f (H x) = f (H p)}
  let Q : ι → Set E := fun s =>
    convexHull ℝ (s.val.val : Set E) ∩ {x | ℓ x = ℓ p}
  have hcarrier : ∀ s : ι, ∀ t ∈ K.faces, ∀ x ∈ P s,
      g s x ∈ convexHull ℝ (t : Set E) ↔ x ∈ convexHull ℝ (t : Set E) := by
    intro s t ht x hx
    have hgx := (hg s).bijOn.mapsTo hx
    have hsub' := hsub s (s.val.val ∩ t) Finset.inter_subset_left x hx
    constructor
    · intro hgt
      have hgi : g s x ∈ convexHull ℝ ((s.val.val ∩ t : Finset E) : Set E) := by
        simpa only [Finset.coe_inter] using
          K.inter_subset_convexHull s.val.property ht ⟨hgx.1, hgt⟩
      exact convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right) (hsub'.mp hgi)
    · intro hxt
      have hxi : x ∈ convexHull ℝ ((s.val.val ∩ t : Finset E) : Set E) := by
        simpa only [Finset.coe_inter] using
          K.inter_subset_convexHull s.val.property ht ⟨hx.1, hxt⟩
      exact convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right) (hsub'.mpr hxi)
  have hP : ∀ s, IsPolyhedron (P s) := by
    intro s
    have hQ : IsPolyhedron (Q s) :=
      ((isHPolytope_convexHull_of_affineIndependent s.val.val (K.indep
          s.val.property)).inter_preimage
        (isHPolytope_singleton (ℓ p)) ℓ.toLinearMap.toAffineMap).isPolyhedron
    have hpoly := (hg s).isPolyhedron_preimage hQ (Subset.refl _)
    have heq : P s ∩ g s ⁻¹' Q s = P s := inter_eq_left.mpr (hg s).bijOn.mapsTo
    rwa [heq] at hpoly
  have hpair : Pairwise fun s t : ι => (Q s ∩ Q t).Subsingleton := by
    intro s t hne
    apply subsingleton_inter_face_height_fibers K s.val.property t.val.property
      (by omega) (by omega) ?_ ℓ.toLinearMap hinj (ℓ p)
    intro hst
    exact hne (Subtype.ext (Subtype.ext hst))
  obtain ⟨g', hg', hgg⟩ := exists_isPLHomeomorphOn_iUnion_of_subsingleton_inter hP hg hpair (by
    intro s t x hx
    constructor
    · intro hxt
      exact ⟨(hcarrier s t.val.val t.val.property x hx).mp hxt.1, hx.2⟩
    · intro hxt
      exact ⟨(hcarrier s t.val.val t.val.property x hx).mpr hxt.1,
        ((hg s).bijOn.mapsTo hx).2⟩)
  have hcover : ∀ S : Set E,
      (⋃ s : ι, convexHull ℝ (s.val.val : Set E) ∩ S) = K.space ∩ S := by
    intro S
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hxs, hxS⟩ := mem_iUnion.mp hx
      exact ⟨K.convexHull_subset_space s.val.property hxs, hxS⟩
    · rintro x ⟨hxK, hxS⟩
      obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hxK
      obtain ⟨t, ht, hst, hcard⟩ := hpure s hs
      exact mem_iUnion.mpr ⟨⟨⟨t, ht⟩, hcard⟩,
        convexHull_mono (Finset.coe_subset.mpr hst) hxs, hxS⟩
  refine ⟨g', ?_, ?_⟩
  · simpa only [P, Q, hcover] using hg'
  · intro t ht x hx
    obtain ⟨s, hxs⟩ := mem_iUnion.mp ((hcover {x | f (H x) = f (H p)}).symm.subset hx)
    rw [hgg s hxs]
    exact hcarrier s t ht x hxs

theorem IsCombinatorialManifoldWithBoundary.eventually_exists_isPLHomeomorphOn_height_fiber
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ) (ℓ : E →L[ℝ] ℝ)
    (hheight : ∀ x, ℓ (H x) = ℓ x) (hinj : InjOn ℓ K.vertices) {p : E}
    (hunique : ∀ v ∈ K.vertices, ℓ v = ℓ p → v = p) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ g : E → E,
      IsPLHomeomorphOn g (K.space ∩ {x | f (H x) = f (H p)})
        (K.space ∩ {x | ℓ x = ℓ p}) ∧
      ∀ s ∈ K.faces, ∀ x ∈ K.space ∩ {x | f (H x) = f (H p)},
        g x ∈ convexHull ℝ (s : Set E) ↔ x ∈ convexHull ℝ (s : Set E) :=
  eventually_exists_isPLHomeomorphOn_height_fiber_preserving_faces K
    (fun _ hs => hK.exists_face_superset_card_eq hs) H hH ℓ hheight hinj hunique

end DifferentialGeometry.Topology.PiecewiseLinear

end HeightComplexStability

section HeightFiberWitness

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_pos_ray_interval_subset {x d : E} {U : Set E}
    (hU : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (-ε) ε, x + t • d ∈ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ / 2, by positivity, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  simp only [sub_zero]
  exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem eventually_exists_eq_image_height_of_mem_ray_nhds
    {H : E → E} (hH : Continuous H) (ℓ : E →L[ℝ] ℝ)
    (hheight : ∀ y, ℓ (H y) = ℓ y) {x p d : E}
    (hlevel : ℓ x = ℓ p) (hd : 0 < ℓ d) {U : Set E}
    (hU : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ U) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ y ∈ U, f (H y) = f (H p) := by
  obtain ⟨ε, hε, hinterval⟩ := exists_pos_ray_interval_subset hU
  have hleft : ℓ (H (x + (-ε) • d)) < ℓ (H p) := by
    rw [hheight, hheight, map_add, map_smul, smul_eq_mul, hlevel]
    nlinarith
  have hright : ℓ (H p) < ℓ (H (x + ε • d)) := by
    rw [hheight, hheight, map_add, map_smul, smul_eq_mul, hlevel]
    nlinarith
  have hleft' := (ContinuousLinearMap.apply ℝ ℝ (H (x + (-ε) •
      d))).continuous.continuousAt.eventually_lt
    (ContinuousLinearMap.apply ℝ ℝ (H p)).continuous.continuousAt hleft
  have hright' := (ContinuousLinearMap.apply ℝ ℝ (H p)).continuous.continuousAt.eventually_lt
    (ContinuousLinearMap.apply ℝ ℝ (H (x + ε • d))).continuous.continuousAt hright
  filter_upwards [hleft', hright'] with f hfleft hfright
  have hcont : Continuous (fun t : ℝ => f (H (x + t • d))) :=
    f.continuous.comp (hH.comp (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨t, ht, hft⟩ := isPreconnected_Icc.intermediate_value
    (show -ε ∈ Icc (-ε) ε from ⟨le_rfl, by linarith⟩)
    (show ε ∈ Icc (-ε) ε from ⟨by linarith, le_rfl⟩)
    hcont.continuousOn ⟨hfleft.le, hfright.le⟩
  exact ⟨x + t • d, hinterval t ht, hft⟩

theorem eventually_exists_lt_height_eq_image_height_of_mem_ray_nhds
    {H : E → E} (hH : Continuous H) (ℓ : E →L[ℝ] ℝ)
    (hheight : ∀ y, ℓ (H y) = ℓ y) {x p d : E}
    (hlevel : ℓ x = ℓ p) (hd : 0 < ℓ d) {U : Set E}
    (hU : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ U) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, f (H p) < f (H x) →
      ∃ y ∈ U, ℓ y < ℓ p ∧ f (H y) = f (H p) := by
  obtain ⟨ε, hε, hinterval⟩ := exists_pos_ray_interval_subset hU
  have hleft : ℓ (H (x + (-ε) • d)) < ℓ (H p) := by
    rw [hheight, hheight, map_add, map_smul, smul_eq_mul, hlevel]
    nlinarith
  have hleft' := (ContinuousLinearMap.apply ℝ ℝ (H (x + (-ε) •
      d))).continuous.continuousAt.eventually_lt
    (ContinuousLinearMap.apply ℝ ℝ (H p)).continuous.continuousAt hleft
  filter_upwards [hleft'] with f hfleft
  intro hfright
  have hcont : Continuous (fun t : ℝ => f (H (x + t • d))) :=
    f.continuous.comp (hH.comp (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨t, ht, hft⟩ := isPreconnected_Icc.intermediate_value
    (show -ε ∈ Icc (-ε) 0 from ⟨le_rfl, by linarith⟩)
    (show (0 : ℝ) ∈ Icc (-ε) 0 from ⟨by linarith, le_rfl⟩)
    hcont.continuousOn (show f (H p) ∈ Icc (f (H (x + (-ε) • d))) (f (H (x + 0 • d))) by
      refine ⟨hfleft.le, ?_⟩
      simpa only [zero_smul, add_zero] using hfright.le)
  have htneg : t < 0 := lt_of_le_of_ne ht.2 (by
    intro heq
    have hfx : f (H x) = f (H p) := by simpa only [heq, zero_smul, add_zero] using hft
    exact hfright.ne' hfx)
  refine ⟨x + t • d, hinterval t ⟨ht.1, ht.2.trans hε.le⟩, ?_, hft⟩
  rw [map_add, map_smul, smul_eq_mul, hlevel]
  nlinarith

theorem exists_pos_height_direction_of_mem_openSimplex
    (K : Geometry.SimplicialComplex ℝ E) (ℓ : E →L[ℝ] ℝ) {s : Finset E}
    (hs : s ∈ K.faces) {x p : E} (hx : x ∈ Analysis.Convex.openSimplex s) (hxp : x ≠ p)
    (hlevel : ℓ x = ℓ p) (hunique : ∀ v ∈ K.vertices, ℓ v = ℓ p → v = p) :
    ∃ d ∈ vectorSpan ℝ (s : Set E), 0 < ℓ d := by
  have hex : ∃ v ∈ s, ℓ v ≠ ℓ p := by
    by_contra! hz
    have hsub : (s : Set E) ⊆ {p} := by
      intro v hv
      exact hunique v (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)) (hz v hv)
    exact hxp (convexHull_min hsub (convex_singleton p) (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ hx))
  obtain ⟨v, hv, hvheight⟩ := hex
  have hdir : v - x ∈ vectorSpan ℝ (s : Set E) := by
    simpa only [direction_affineSpan, vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hv)
        (convexHull_subset_affineSpan _ (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ hx))
  have hnonzero : ℓ (v - x) ≠ 0 := by
    rw [map_sub, hlevel]
    exact sub_ne_zero.mpr hvheight
  refine ⟨(ℓ (v - x))⁻¹ • (v - x), (vectorSpan ℝ (s : Set E)).smul_mem _ hdir, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hnonzero]
  exact zero_lt_one

end DifferentialGeometry.Topology.PiecewiseLinear

end HeightFiberWitness

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem eventually_exists_face_fiber_witness_outside_closed
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    {H : E → E} (hH : Continuous H) (hheight : ∀ x, ℓ (H x) = ℓ x)
    {Q D : Set E} (hQ : IsClosed Q) (hD : D ∈ levelPolygons K.space ℓ (ℓ p))
    (hDQ : ¬ D ⊆ Q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ s ∈ K.faces, ∃ x ∈ Analysis.Convex.openSimplex s,
      x ∉ Q ∧ f (H x) = f (H p) ∧ Analysis.Convex.openSimplex s ∩ {y | ℓ y = ℓ p} ⊆ D := by
  have hex : ∃ q ∈ D, q ≠ p ∧ q ∉ Q := by
    by_contra! h
    have hsub : D \ {p} ⊆ Q := fun q hq => h q hq.1 hq.2
    exact hDQ ((hD.1.closure_sdiff_singleton_one p).symm.subset.trans (closure_minimal hsub hQ))
  obtain ⟨q, hqD, hqp, hqQ⟩ := hex
  obtain ⟨s, hs, hqs⟩ := exists_face_mem_openSimplex K (hD.2 hqD).1
  obtain ⟨d, hds, hd⟩ := exists_pos_height_direction_of_mem_openSimplex K ℓ hs hqs hqp
    (hD.2 hqD).2 (fun _ hv h => hinj hv hp h)
  have hpath : Filter.Tendsto (fun t : ℝ => q + t • d) (𝓝 0) (𝓝 q) := by
    have hcont : Continuous (fun t : ℝ => q + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hlocal := (eventually_mem_openSimplex_of_mem_vectorSpan hqs hds).and
    (hpath (hQ.isOpen_compl.mem_nhds hqQ))
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  have hsD := openSimplex_inter_fiber_subset_of_mem_levelPolygon K hK hdimE ℓ.toLinearMap
    hlinear hinj hp hD hs hqs hqD hqp
  filter_upwards [eventually_exists_eq_image_height_of_mem_ray_nhds hH ℓ hheight
    (hD.2 hqD).2 hd (U := Analysis.Convex.openSimplex s ∩ Qᶜ) hlocal] with f hf
  obtain ⟨x, hx, hfx⟩ := hf
  exact ⟨s, hs, x, hx.1, hx.2, hfx, hsD⟩

private theorem eventually_exists_face_fiber_witness_below_upper_side
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    {H : E → E} (hH : Continuous H) (hheight : ∀ x, ℓ (H x) = ℓ x)
    {Q J : Set E} (hJ : J ∈ levelPolygons K.space ℓ (ℓ p))
    (hside : ∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ p ≤ ℓ x) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, (∀ q ∈ J \ {p}, f (H p) < f (H q)) →
      ∃ s ∈ K.faces, ∃ x ∈ Analysis.Convex.openSimplex s,
        x ∉ Q ∧ f (H x) = f (H p) ∧ Analysis.Convex.openSimplex s ∩ {y | ℓ y = ℓ p} ⊆ J := by
  obtain ⟨q, hqJ, hqp⟩ := (hJ.1.isConnected_sdiff_singleton_one p).nonempty
  obtain ⟨s, hs, hqs⟩ := exists_face_mem_openSimplex K (hJ.2 hqJ).1
  obtain ⟨d, hds, hd⟩ := exists_pos_height_direction_of_mem_openSimplex K ℓ hs hqs hqp
    (hJ.2 hqJ).2 (fun _ hv h => hinj hv hp h)
  have hpath : Filter.Tendsto (fun t : ℝ => q + t • d) (𝓝 0) (𝓝 q) := by
    have hcont : Continuous (fun t : ℝ => q + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hlocal := (eventually_mem_openSimplex_of_mem_vectorSpan hqs hds).and
    (hpath (hside q ⟨hqJ, hqp⟩))
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  have hsJ := openSimplex_inter_fiber_subset_of_mem_levelPolygon K hK hdimE ℓ.toLinearMap
    hlinear hinj hp hJ hs hqs hqJ hqp
  filter_upwards [eventually_exists_lt_height_eq_image_height_of_mem_ray_nhds hH ℓ hheight
    (hJ.2 hqJ).2 hd (U := Analysis.Convex.openSimplex s ∩ {x | x ∈ Q → ℓ p ≤ ℓ x}) hlocal] with f hf
  intro hpush
  obtain ⟨x, hx, hxlow, hfx⟩ := hf (hpush q ⟨hqJ, hqp⟩)
  exact ⟨s, hs, x, hx.1, fun hxQ => (not_le.mpr hxlow) (hx.2 hxQ), hfx, hsJ⟩

theorem eventually_exists_isPLHomeomorphOn_fiber_deleting_levelPolygon_of_upper_side
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ) (hheight : ∀ x, ℓ (H x) = ℓ x)
    {Q J : Set E} (hQ : IsClosed Q) (hQK : Q ⊆ K.space)
    (hJ : J ∈ levelPolygons Q ℓ (ℓ p))
    (hside : ∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ p ≤ ℓ x) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, (∀ q ∈ J \ {p}, f (H p) < f (H q)) →
      ∃ g : E → E, IsPLHomeomorphOn g (K.space ∩ {x | f (H x) = f (H p)})
        (K.space ∩ {x | ℓ x = ℓ p}) ∧
        ∀ C ∈ levelPolygons Q (fun x => f (H x)) (f (H p)),
          g '' C ∈ levelPolygons Q ℓ (ℓ p) \ {J} := by
  classical
  let C₀ := levelPolygons K.space ℓ (ℓ p)
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  have hfinite : C₀.Finite := finite_levelPolygons K (fun s hs => hK.card_le K hs)
    hdimE ℓ.toLinearMap hlinear hinj (ℓ p)
  let _ : Finite C₀ := hfinite.to_subtype
  let W : (E →L[ℝ] ℝ) → Set E → Prop := fun f D =>
    ∃ s ∈ K.faces, ∃ x ∈ Analysis.Convex.openSimplex s,
      x ∉ Q ∧ f (H x) = f (H p) ∧ Analysis.Convex.openSimplex s ∩ {y | ℓ y = ℓ p} ⊆ D
  have hbad : ∀ D : C₀, ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, (¬ D.val ⊆ Q) → W f D.val := by
    intro D
    by_cases hDQ : D.val ⊆ Q
    · exact Filter.Eventually.of_forall fun _ h => (h hDQ).elim
    · exact (eventually_exists_face_fiber_witness_outside_closed K hK hdimE ℓ hℓ hinj hp
        H.continuous hheight hQ D.property hDQ).mono fun _ h _ => h
  have hJK : J ∈ C₀ := ⟨hJ.1, fun x hx => ⟨hQK (hJ.2 hx).1, (hJ.2 hx).2⟩⟩
  filter_upwards
      [hK.isCombinatorialManifoldWithBoundary.eventually_exists_isPLHomeomorphOn_height_fiber
      H hH ℓ hheight hinj (fun _ hv h => hinj hv hp h), Filter.eventually_all.mpr hbad,
    eventually_exists_face_fiber_witness_below_upper_side K hK hdimE ℓ hℓ hinj hp
      H.continuous hheight hJK hside] with f hf hbadf hJf
  intro hpush
  obtain ⟨g, hg, hfaces⟩ := hf
  have hsource : ∀ C ∈ levelPolygons Q (fun x => f (H x)) (f (H p)),
      C ⊆ K.space ∩ {x | f (H x) = f (H p)} :=
    fun C hC x hx => ⟨hQK (hC.2 hx).1, (hC.2 hx).2⟩
  have hmiss : ∀ D, W f D → ∀ C ∈ levelPolygons Q (fun x => f (H x)) (f (H p)),
      g '' C ≠ D := by
    rintro D ⟨s, hs, x, hxs, hxQ, hfx, hsD⟩ C hC heq
    have hxsource : x ∈ K.space ∩ {x | f (H x) = f (H p)} :=
      ⟨K.convexHull_subset_space hs (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull s hxs), hfx⟩
    have hgx := hg.bijOn.mapsTo hxsource
    have hgxs := mem_openSimplex_of_forall_mem_convexHull_iff K hs hxs hgx.1
      (fun t ht => hfaces t ht x hxsource)
    have hgxD : g x ∈ D := hsD ⟨hgxs, hgx.2⟩
    obtain ⟨y, hyC, hgy⟩ := heq.symm.subset hgxD
    have hxy : x = y := hg.bijOn.injOn hxsource (hsource C hC hyC) hgy.symm
    apply hxQ
    rw [hxy]
    exact (hC.2 hyC).1
  refine ⟨g, hg, ?_⟩
  intro C hC
  have hD : g '' C ∈ C₀ := by
    refine ⟨hC.1.of_isPLHomeomorphOn (hg.restrict hC.1.isPolyhedron (hsource C hC)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hg.bijOn.mapsTo (hsource C hC hx)
  have hDQ : g '' C ⊆ Q := by
    by_contra hnot
    exact hmiss (g '' C) (hbadf ⟨g '' C, hD⟩ hnot) C hC rfl
  refine ⟨⟨hD.1, fun x hx => ⟨hDQ hx, (hD.2 hx).2⟩⟩, ?_⟩
  exact hmiss J (hJf hpush) C hC

theorem eventually_encard_levelPolygons_add_one_le_of_upper_side
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ) (hheight : ∀ x, ℓ (H x) = ℓ x)
    {Q J : Set E} (hQ : IsClosed Q) (hQK : Q ⊆ K.space)
    (hJ : J ∈ levelPolygons Q ℓ (ℓ p))
    (hside : ∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ p ≤ ℓ x) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, (∀ q ∈ J \ {p}, f (H p) < f (H q)) →
      (levelPolygons Q (fun x => f (H x)) (f (H p))).encard + 1 ≤
        (levelPolygons Q ℓ (ℓ p)).encard := by
  filter_upwards [eventually_exists_isPLHomeomorphOn_fiber_deleting_levelPolygon_of_upper_side
    K hK hdimE ℓ hℓ hinj hp H hH hheight hQ hQK hJ hside] with f hf
  intro hpush
  obtain ⟨g, hg, hmaps⟩ := hf hpush
  have hsource : ∀ C ∈ levelPolygons Q (fun x => f (H x)) (f (H p)),
      C ⊆ K.space ∩ {x | f (H x) = f (H p)} :=
    fun C hC x hx => ⟨hQK (hC.2 hx).1, (hC.2 hx).2⟩
  have hinjC : InjOn (fun C => g '' C) (levelPolygons Q (fun x => f (H x)) (f (H p))) := by
    intro C hC D hD heq
    exact (hg.bijOn.injOn.image_eq_image_iff (hsource C hC) (hsource D hD)).mp heq
  have hle : (levelPolygons Q (fun x => f (H x)) (f (H p))).encard ≤
      (levelPolygons Q ℓ (ℓ p) \ {J}).encard := by
    rw [← hinjC.encard_image]
    exact Set.encard_le_encard (by rintro _ ⟨C, hC, rfl⟩; exact hmaps C hC)
  calc
    (levelPolygons Q (fun x => f (H x)) (f (H p))).encard + 1 ≤
        (levelPolygons Q ℓ (ℓ p) \ {J}).encard + 1 := add_le_add hle le_rfl
    _ = (levelPolygons Q ℓ (ℓ p)).encard := Set.encard_sdiff_singleton_add_one hJ

theorem eventually_encard_levelPolygons_cap_add_one_le_of_upper_side
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ) (hheight : ∀ x, ℓ (H x) = ℓ x)
    {Q D J : Set E} (hQ : IsClosed Q) (hQK : Q ⊆ K.space)
    (hJ : J ∈ levelPolygons Q ℓ (ℓ p)) (hJD : J ⊆ D)
    (hside : ∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ p ≤ ℓ x) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, (∀ x ∈ H '' D \ {H p}, f (H p) < f x) →
      (levelPolygons (H '' (Q ∪ D)) f (f (H p))).encard + 1 ≤
        (levelPolygons Q ℓ (ℓ p)).encard := by
  filter_upwards [eventually_encard_levelPolygons_add_one_le_of_upper_side
    K hK hdimE ℓ hℓ hinj hp H hH hheight hQ hQK hJ hside] with f hf
  intro hpush
  have hcap : (H '' D) ∩ {x | f x = f (H p)} ⊆ {H p} := by
    intro x hx
    by_contra hxp
    exact (hpush x ⟨hx.1, hxp⟩).ne' hx.2
  have hJpush : ∀ q ∈ J \ {p}, f (H p) < f (H q) := by
    intro q hq
    exact hpush (H q) ⟨⟨q, hJD hq.1, rfl⟩, fun h => hq.2 (H.injective h)⟩
  have hcount : (levelPolygons (H '' Q) f (f (H p))).encard =
      (levelPolygons Q (fun x => f (H x)) (f (H p))).encard :=
    encard_levelPolygons_image H hH (fun _ _ => rfl) (f (H p))
  rw [image_union, levelPolygons_union_cap_of_fiber_subset_singleton (H.isClosedMap Q hQ)
    f (f (H p)) (H p) hcap, hcount]
  exact hf hJpush

theorem eventually_encard_levelPolygons_cap_add_one_le_of_lower_side
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ) (hheight : ∀ x, ℓ (H x) = ℓ x)
    {Q D J : Set E} (hQ : IsClosed Q) (hQK : Q ⊆ K.space)
    (hJ : J ∈ levelPolygons Q ℓ (ℓ p)) (hJD : J ⊆ D)
    (hside : ∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ x ≤ ℓ p) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, (∀ x ∈ H '' D \ {H p}, f x < f (H p)) →
      (levelPolygons (H '' (Q ∪ D)) f (f (H p))).encard + 1 ≤
        (levelPolygons Q ℓ (ℓ p)).encard := by
  have hinjneg : InjOn (-ℓ) K.vertices := by
    intro x hx y hy hxy
    apply hinj hx hy
    simpa only [neg_apply, neg_inj] using hxy
  have hJneg : J ∈ levelPolygons Q (-ℓ) ((-ℓ) p) := by
    exact ⟨hJ.1, fun x hx => ⟨(hJ.2 hx).1, congrArg Neg.neg (hJ.2 hx).2⟩⟩
  have hsideNeg : ∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → (-ℓ) p ≤ (-ℓ) x := by
    intro q hq
    filter_upwards [hside q hq] with x hx
    exact fun hxQ => neg_le_neg (hx hxQ)
  have hresult := eventually_encard_levelPolygons_cap_add_one_le_of_upper_side K hK hdimE
    (-ℓ) (neg_ne_zero.mpr hℓ) hinjneg hp H hH
    (fun x => by simp only [neg_apply, hheight]) hQ hQK hJneg hJD hsideNeg
  have hneg : Filter.Tendsto (fun f : E →L[ℝ] ℝ => -f) (𝓝 ℓ) (𝓝 (-ℓ)) :=
    continuous_neg.continuousAt.tendsto
  filter_upwards [hneg hresult] with f hf
  intro hpush
  have h := hf (fun x hx => neg_lt_neg (hpush x hx))
  simpa only [levelPolygons, neg_apply, neg_inj] using h
end DifferentialGeometry.Topology.PiecewiseLinear
