/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallIntersectionBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.NeighborhoodCycle
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexMesh
public import DifferentialGeometry.Topology.PiecewiseLinear.ExhaustionGeneral
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.RectangleArcPair
public import DifferentialGeometry.Topology.PiecewiseLinear.MobiusEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.LateralBandReversal

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_cylindricalDiagram_of_disk_pair {a b : ℝ} (hab : a < b)
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsPLBall 2 K.space) (hL : IsPLBall 2 L.space)
    {D₀ D₁ : Set E} (hD₁ : IsPLBall 1 D₁) (hdis : Disjoint D₀ D₁)
    (hD₀K : D₀ ⊆ (boundaryComplex 2 K).space) (hD₁K : D₁ ⊆ (boundaryComplex 2 K).space)
    (hD₀L : D₀ ⊆ (boundaryComplex 2 L).space) (hD₁L : D₁ ⊆ (boundaryComplex 2 L).space)
    (hinter : K.space ∩ L.space = D₀ ∪ D₁)
    {g₀ : ℝ → E} (hg₀ : IsPLHomeomorphOn g₀ (Icc a b) D₀) :
    ∃ φ : ℝ × ℝ → E, IsCylindricalDiagram φ (Icc a b) (K.space ∪ L.space) ∧
      ∀ x ∈ Icc a b, φ (x, 0) = g₀ x := by
  let _ : DecidableEq E := Classical.decEq _
  have hP := isPLBall_Icc hab
  obtain ⟨f, hf, hf₀, hfm⟩ := exists_isPLHomeomorphOn_rectangle_map_ends hab
    (by norm_num : (0 : ℝ) < 1 / 2) K hK hD₀K hD₁ hD₁K hdis hg₀
  have hmidpoly : IsPolyhedron (Icc a b ×ˢ {(1 / 2 : ℝ)}) :=
    (hP.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const (1 / 2))).isPolyhedron
  have hfmid : IsPLHomeomorphOn f (Icc a b ×ˢ {1 / 2}) D₁ := by
    have h := hf.restrict hmidpoly (fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨by norm_num, le_rfl⟩⟩)
    rwa [hfm] at h
  let g₁ : ℝ → E := fun x => f (x, 1 / 2)
  have hg₁ : IsPLHomeomorphOn g₁ (Icc a b) D₁ :=
    (hP.isPolyhedron.isPLHomeomorphOn_prod_const (1 / 2)).trans hfmid
  obtain ⟨g, hg, hgm, hg₁⟩ := exists_isPLHomeomorphOn_rectangle_map_ends hab
    (by norm_num : (1 / 2 : ℝ) < 1) L hL hD₁L (hP.of_isPLHomeomorphOn hg₀) hD₀L hdis.symm hg₁
  have hfzero : f '' (Icc a b ×ˢ {0}) = D₀ := by
    have heq : EqOn (f ∘ fun x : ℝ => (x, (0 : ℝ))) g₀ (Icc a b) := hf₀
    rw [← (hP.isPolyhedron.isPLHomeomorphOn_prod_const 0).image_eq, image_image]
    exact heq.image_eq.trans hg₀.image_eq
  have hfg : EqOn f g (Icc a b ×ˢ {1 / 2}) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change t = 1 / 2 at ht
    subst t
    exact (hgm x hx).symm
  refine ⟨_,
    isCylindricalDiagram_piecewise hP.isPolyhedron hf hg hfzero hg₁ hfm hfg hinter, ?_⟩
  intro x hx
  simp only [Set.piecewise,
    ite_eq_left (show (x, (0 : ℝ)) ∈ Icc a b ×ˢ Icc 0 (1 / 2) from ⟨hx, by norm_num⟩)]
  exact hf₀ x hx

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isCylindricalDiagram_stdTriangleLoop :
    IsCylindricalDiagram (fun z : ℝ × ℝ => (stdTriangleLoop z.2, z.1)) (Icc 0 1)
      (stdSimplexBoundary 2 ×ˢ Icc 0 1) := by
  have hend : stdTriangleLoop 0 = stdTriangleLoop 1 := by norm_num [stdTriangleLoop]
  have hloop {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
      (hst : stdTriangleLoop s = stdTriangleLoop t) :
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    by_cases hs1 : s = 1
    · by_cases ht1 : t = 1
      · exact Or.inl (hs1.trans ht1.symm)
      · have ht0 : t = 0 := injOn_stdTriangleLoop ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
          ⟨le_rfl, zero_lt_one⟩ (hst.symm.trans (hs1 ▸ hend.symm))
        exact Or.inr (Or.inr ⟨hs1, ht0⟩)
    · by_cases ht1 : t = 1
      · have hs0 : s = 0 := injOn_stdTriangleLoop ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
          ⟨le_rfl, zero_lt_one⟩ (hst.trans (ht1 ▸ hend.symm))
        exact Or.inr (Or.inl ⟨hs0, ht1⟩)
      · exact Or.inl (injOn_stdTriangleLoop ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
          ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩ hst)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hswap : IsPiecewiseAffineOn (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        (Icc 0 1 ×ˢ Icc 0 1) :=
      isPiecewiseAffineOn_of_affine_of_isHPolytope
        (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.toAffineMap
        (isHPolytope_Icc.prod isHPolytope_Icc)
    have hid : IsPiecewiseAffineOn (id : ℝ → ℝ) (Icc 0 1) :=
      isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.isPiecewiseAffineOn
    have h := (isPiecewiseAffineOn_stdTriangleLoop.prodMap hid).comp hswap
    have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆
        Prod.swap ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun _ hx => ⟨hx.2, hx.1⟩
    rwa [inter_eq_left.mpr hsub] at h
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨stdTriangleLoop_image.subset ⟨x.2, hx.2, rfl⟩, hx.1⟩
    · rintro ⟨y, s⟩ ⟨hy, hs⟩
      obtain ⟨t, ht, hty⟩ := stdTriangleLoop_image.symm.subset hy
      exact ⟨(s, t), ⟨hs, ht⟩, Prod.ext hty rfl⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      change t = 1 at ht
      subst t
      exact ⟨(s, 0), ⟨hs, rfl⟩, Prod.ext hend rfl⟩
    · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      change t = 0 at ht
      subst t
      exact ⟨(s, 1), ⟨hs, rfl⟩, Prod.ext hend.symm rfl⟩
  · intro x hx y hy hxy
    have hfst := congrArg Prod.snd hxy
    rcases hloop hx.2 hy.2 (congrArg Prod.fst hxy) with htime | hends | hends
    · exact Or.inl (Prod.ext hfst htime)
    · exact Or.inr (Or.inl hends)
    · exact Or.inr (Or.inr hends)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCylindricalDiagram.exists_isPLHomeomorphOn_annulus_of_eq_ends
    {f : ℝ × ℝ → E} {S : Set E} (hf : IsCylindricalDiagram f (Icc 0 1) S)
    (hends : ∀ x ∈ Icc 0 1, f (x, 0) = f (x, 1)) :
    ∃ H : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) S ∧
      ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 1, H (stdTriangleLoop t, x) = f (x, t) := by
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  obtain ⟨H, hH, hHf⟩ := exists_isPLHomeomorphOn_of_eq_endMap isHPolytope_Icc.isPolyhedron
    isCylindricalDiagram_stdTriangleLoop hf hid
    (fun x _ => Prod.ext (by norm_num [stdTriangleLoop]) rfl) hends
  exact ⟨H, hH, fun x hx t ht => hHf (x, t) ⟨hx, ht⟩⟩

theorem IsCylindricalDiagram.exists_isPLHomeomorphOn_annulus_of_isOrientable
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {f : ℝ × ℝ → E} {S : Set E} (hf : IsCylindricalDiagram f (Icc 0 1) S) (hSK : S ⊆ K.space) :
    ∃ H : (Fin 3 → ℝ) × ℝ → E, IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) S := by
  obtain ⟨g, hg, hends⟩ := hf.exists_endMap_id_of_isOrientable_interval K hK hor hSK
  obtain ⟨H, hH, _⟩ := hg.exists_isPLHomeomorphOn_annulus_of_eq_ends hends
  exact ⟨H, hH⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_disk_pair_with_boundary_cover_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) :
    ∃ (A B : Geometry.SimplicialComplex ℝ E) (D₀ D₁ : Set E),
      A.faces.Finite ∧ B.faces.Finite ∧ IsPLBall 2 A.space ∧ IsPLBall 2 B.space ∧
      IsPLBall 1 D₀ ∧ IsPLBall 1 D₁ ∧ Disjoint D₀ D₁ ∧
      A.space ∪ B.space = (derivedNeighborhood K L).space ∧ A.space ∩ B.space = D₀ ∪ D₁ ∧
      D₀ ⊆ (boundaryComplex 2 A).space ∧ D₁ ⊆ (boundaryComplex 2 A).space ∧
      D₀ ⊆ (boundaryComplex 2 B).space ∧ D₁ ⊆ (boundaryComplex 2 B).space := by
  let _ : DecidableEq E := Classical.decEq _
  obtain ⟨A, B, D₀, D₁, hA, hB, hD₀, hD₁, hdis, hcover, hinter, Q, hQfin, hQB, hD₀Q, hD₁Q⟩ :=
    exists_isPLBall_two_pair_cover_derivedNeighborhood_circle_with_boundary K L hK hLK hL hconn
  obtain ⟨R, hRfin, hRA⟩ := hA.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite Q.faces := hQfin.to_subtype
  have hR : IsPLBall 2 R.space := hRA.symm ▸ hA
  have hQ : IsPLBall 2 Q.space := hQB.symm ▸ hB
  have hRK : R.space ⊆ K.space := hRA.subset.trans
    (subset_union_left.trans (hcover.subset.trans (derivedNeighborhood_space_subset K L)))
  have hQK : Q.space ⊆ K.space := hQB.subset.trans
    (subset_union_right.trans (hcover.subset.trans (derivedNeighborhood_space_subset K L)))
  have hmeet : R.space ∩ Q.space = D₀ ∪ D₁ := by rwa [hRA, hQB]
  have hmeetQ : R.space ∩ Q.space ⊆ (boundaryComplex 2 Q).space :=
    hmeet.subset.trans (union_subset hD₀Q hD₁Q)
  have hD₀R := hK.subset_boundaryComplex_of_subset_inter_of_isPLBall R Q hR hQ hRK hQK hmeetQ
    hD₀ (subset_union_left.trans hmeet.symm.subset)
  have hD₁R := hK.subset_boundaryComplex_of_subset_inter_of_isPLBall R Q hR hQ hRK hQK hmeetQ
    hD₁ (subset_union_right.trans hmeet.symm.subset)
  refine ⟨R, Q, D₀, D₁, hRfin, hQfin, hR, hQ, hD₀, hD₁, hdis, ?_, hmeet,
    hD₀R, hD₁R, hD₀Q, hD₁Q⟩
  rwa [hRA, hQB]

open Classical in
theorem exists_cylindricalDiagram_Icc_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) :
    ∃ φ : ℝ × ℝ → E, IsCylindricalDiagram φ (Icc 0 1) (derivedNeighborhood K L).space := by
  classical
  obtain ⟨A, B, D₀, D₁, hAfin, hBfin, hA, hB, hD₀, hD₁, hdis, hcover, hinter,
    hD₀A, hD₁A, hD₀B, hD₁B⟩ :=
    exists_disk_pair_with_boundary_cover_derivedNeighborhood_circle K L hK hLK hL hconn
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  obtain ⟨g₀, hg₀⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hD₀
  obtain ⟨φ, hφ, _⟩ := exists_cylindricalDiagram_of_disk_pair zero_lt_one A B hA hB hD₁ hdis
    hD₀A hD₁A hD₀B hD₁B hinter hg₀
  exact ⟨φ, hcover ▸ hφ⟩

open Classical in
theorem exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) (hor : IsOrientable 2 K) :
    ∃ H : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) (derivedNeighborhood K L).space := by
  obtain ⟨φ, hφ⟩ := exists_cylindricalDiagram_Icc_derivedNeighborhood_circle K L hK hLK hL hconn
  exact hφ.exists_isPLHomeomorphOn_annulus_of_isOrientable K hK hor
    (derivedNeighborhood_space_subset K L)

theorem exists_annular_neighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {S U : Set E} (hS : IsPLSphere 1 S) (hSK : S ⊆ K.space) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 N ∧ N.space ⊆ K.space ∧ N.space ⊆ U ∧
      (∀ x ∈ S, N.space ∈ 𝓝[K.space] x) ∧
      ∃ H : (Fin 3 → ℝ) × ℝ → E, IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) N.space := by
  classical
  obtain ⟨R₀, hR₀, hR₀fin, hS₀⟩ := exists_isSubdivision_restrict_space K hS.isPolyhedron hSK
  let _ : Finite R₀.faces := hR₀fin.to_subtype
  let L₀ := restrict R₀ S
  obtain ⟨δ, hδ, hthick⟩ := hS.isPolyhedron.isCompact.exists_cthickening_subset_open hU hSU
  obtain ⟨R, hR, hRfin, hdiam, hLsub⟩ :=
    exists_isSubdivision_diam_lt_restrict_isSubdivision R₀ L₀ (restrict_faces_subset R₀ S) hδ
  let _ : Finite R.faces := hRfin.to_subtype
  let L := restrict R L₀.space
  let _ : Finite L.faces := (restrict_faces_finite R L₀.space).to_subtype
  have hLspace : L.space = S := hLsub.space_eq.trans hS₀
  have hL : IsPLSphere 1 L.space := hLspace.symm ▸ hS
  have hRK : IsSubdivision R K := hR.trans hR₀
  have hRman := hK.of_isSubdivision hRK
  refine ⟨derivedNeighborhood R L, derivedNeighborhood_faces_finite R L,
    hRman.derivedNeighborhood L,
    (derivedNeighborhood_space_subset R L).trans hRK.space_eq.subset, ?_, ?_,
    exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle R L hRman
      (restrict_faces_subset R L₀.space) hL.isCombinatorialManifold hL.isConnected
      (hor.subdivision hK hRK)⟩
  · apply derivedNeighborhood_space_subset_of_forall_face
    intro s hs t ht hst z hzt
    apply hthick
    apply Metric.mem_cthickening_of_dist_le z (s.centroid ℝ id) δ S
      (hLspace.subset (L.convexHull_subset_space hs
        (s.centroid_mem_convexHull (L.nonempty_of_mem_faces hs))))
    exact ((Metric.dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded
      hzt hst).trans_lt (hdiam t ht)).le
  · intro x hx
    rw [← hRK.space_eq]
    exact derivedNeighborhood_mem_nhdsWithin (restrict_faces_subset R L₀.space)
      (hLspace.symm.subset hx)

end DifferentialGeometry.Topology.PiecewiseLinear
