/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.ComplexUnion
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldDisjointUnion
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereGluing

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isCombinatorialManifold_unionComplex {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (h : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)))
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hL : IsCombinatorialManifoldWithBoundary n L)
    (hboundaryK : K.space ∩ L.space = (boundaryComplex n K).space)
    (hboundaryL : K.space ∩ L.space = (boundaryComplex n L).space) :
    IsCombinatorialManifold n (unionComplex K L h) := by
  classical
  cases n with
  | zero =>
    intro v hv
    rw [eq_empty_iff_forall_notMem]
    intro t ht
    obtain ⟨hne, hdisj, hmem⟩ := (mem_geometricLink_faces_iff _).mp ht
    rcases hmem with hmem | hmem
    · have hvK := K.down_closed hmem Finset.subset_union_left (Finset.singleton_nonempty v)
      have htK : t ∈ (SimplicialComplex.geometricLink K {v}).faces := ⟨hne, hdisj, hmem⟩
      rw [hK v hvK] at htK
      exact htK
    · have hvL := L.down_closed hmem Finset.subset_union_left (Finset.singleton_nonempty v)
      have htL : t ∈ (SimplicialComplex.geometricLink L {v}).faces := ⟨hne, hdisj, hmem⟩
      rw [hL v hvL] at htL
      exact htL
  | succ n =>
    have hBK : intersectionComplex K L = boundaryComplex (n + 1) K :=
      eq_of_faces_subset_of_space_eq _ _ K (fun _ hs => hs.1)
        (boundaryComplex_faces_subset (n + 1) K)
        ((intersectionComplex_space K L h).trans hboundaryK)
    have hBL : intersectionComplex K L = boundaryComplex (n + 1) L :=
      eq_of_faces_subset_of_space_eq _ _ L (fun _ hs => hs.2)
        (boundaryComplex_faces_subset (n + 1) L)
        ((intersectionComplex_space K L h).trans hboundaryL)
    have hempty (M : Geometry.SimplicialComplex ℝ E) {v : E} (hv : {v} ∉ M.faces) :
        (SimplicialComplex.geometricLink M {v}).space = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨s, hs, -⟩ := (SimplicialComplex.geometricLink M {v}).mem_space_iff.mp hx
      exact hv (mem_faces_of_mem_geometricLink M (Finset.singleton_nonempty v) hs)
    intro v hv
    change {v} ∈ K.faces ∪ L.faces at hv
    rw [geometricLink_space_unionComplex]
    by_cases hvK : {v} ∈ K.faces
    · by_cases hvL : {v} ∈ L.faces
      · have hvBK : {v} ∈ (boundaryComplex (n + 1) K).faces := hBK ▸ ⟨hvK, hvL⟩
        have hvBL : {v} ∈ (boundaryComplex (n + 1) L).faces := hBL ▸ ⟨hvK, hvL⟩
        have hballK : IsPLBall n (SimplicialComplex.geometricLink K {v}).space := by
          simpa using ((hK.mem_boundaryComplex_faces_iff K).mp hvBK).2.2
        have hballL : IsPLBall n (SimplicialComplex.geometricLink L {v}).space := by
          simpa using ((hL.mem_boundaryComplex_faces_iff L).mp hvBL).2.2
        have hlinkCompat : ∀ s ∈ (SimplicialComplex.geometricLink K {v}).faces,
            ∀ t ∈ (SimplicialComplex.geometricLink L {v}).faces,
            convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
              convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
          intro s hs t ht
          exact h s (geometricLink_faces_subset K {v} hs)
            t (geometricLink_faces_subset L {v} ht)
        have hinter : (SimplicialComplex.geometricLink K {v}).space ∩
            (SimplicialComplex.geometricLink L {v}).space =
              (SimplicialComplex.geometricLink (intersectionComplex K L) {v}).space := by
          rw [geometricLink_intersectionComplex]
          exact (intersectionComplex_space _ _ hlinkCompat).symm
        apply isPLSphere_union_of_isPLBall _ _ hballK hballL
        · rw [hinter, hBK]
          exact congrArg Geometry.SimplicialComplex.space
            (geometricLink_boundaryComplex n K v)
        · rw [hinter, hBL]
          exact congrArg Geometry.SimplicialComplex.space
            (geometricLink_boundaryComplex n L v)
      · rw [hempty L hvL, union_empty]
        apply hK.isPLSphere_geometricLink_of_not_mem_boundary K hvK
        intro hvB
        exact hvL ((hBK.symm ▸ hvB).2)
    · have hvL : {v} ∈ L.faces := hv.resolve_left hvK
      rw [hempty K hvK, empty_union]
      apply hL.isPLSphere_geometricLink_of_not_mem_boundary L hvL
      intro hvB
      exact hvK ((hBL.symm ▸ hvB).1)

open Classical in
theorem isCombinatorialManifold_of_space_eq_union {n : ℕ}
    (K L R : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite L.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hL : IsCombinatorialManifoldWithBoundary n L)
    (hboundaryK : K.space ∩ L.space = (boundaryComplex n K).space)
    (hboundaryL : K.space ∩ L.space = (boundaryComplex n L).space)
    (hR : R.space = K.space ∪ L.space) : IsCombinatorialManifold n R := by
  classical
  obtain ⟨T, hTfin, -, hTK, hTL⟩ := exists_simplicialComplex_space_union K L
  let _ : Finite T.faces := hTfin.to_subtype
  let A := restrict T K.space
  let B := restrict T L.space
  let _ : Finite A.faces := (restrict_faces_finite T K.space).to_subtype
  let _ : Finite B.faces := (restrict_faces_finite T L.space).to_subtype
  have hA : IsCombinatorialManifoldWithBoundary n A := hK.of_isSubdivision hTK
  have hB : IsCombinatorialManifoldWithBoundary n B := hL.of_isSubdivision hTL
  have hboundary (M N : Geometry.SimplicialComplex ℝ E) [Finite M.faces] [Finite N.faces]
      (hM : IsCombinatorialManifoldWithBoundary n M) (hNM : IsSubdivision N M) :
      (boundaryComplex n N).space = (boundaryComplex n M).space := by
    cases n with
    | zero =>
      have hempty (C : Geometry.SimplicialComplex ℝ E) : (boundaryComplex 0 C).space = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨s, ⟨-, t, ht, -, hcard, -⟩, -⟩ := (boundaryComplex 0 C).mem_space_iff.mp hx
        have hpos := Finset.card_pos.mpr (C.nonempty_of_mem_faces ht)
        omega
      rw [hempty N, hempty M]
    | succ m => exact boundaryComplex_space_of_isSubdivision M N hM hNM
  have hcompat : ∀ s ∈ A.faces, ∀ t ∈ B.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    intro s hs t ht
    exact T.inter_subset_convexHull hs.1 ht.1
  have hAbd : A.space ∩ B.space = (boundaryComplex n A).space := by
    rw [hTK.space_eq, hTL.space_eq, hboundary K A hK hTK]
    exact hboundaryK
  have hBbd : A.space ∩ B.space = (boundaryComplex n B).space := by
    rw [hTK.space_eq, hTL.space_eq, hboundary L B hL hTL]
    exact hboundaryL
  have hU := isCombinatorialManifold_unionComplex A B hcompat hA hB hAbd hBbd
  have hid : IsPLHomeomorphOn (id : E → E) (unionComplex A B hcompat).space R.space := by
    rw [unionComplex_space, hTK.space_eq, hTL.space_eq, ← hR]
    exact (isPolyhedron_space R).isPLHomeomorphOn_id
  exact hU.of_isPLHomeomorphOn hid

open Classical in
theorem exists_isCombinatorialManifold_space_union {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hL : IsCombinatorialManifoldWithBoundary n L)
    (hboundaryK : K.space ∩ L.space = (boundaryComplex n K).space)
    (hboundaryL : K.space ∩ L.space = (boundaryComplex n L).space) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifold n R ∧ R.space = K.space ∪ L.space := by
  obtain ⟨R, hfin, hR⟩ :=
    ((isPolyhedron_space K).union (isPolyhedron_space L)).exists_simplicialComplex
  let _ : Finite R.faces := hfin.to_subtype
  exact ⟨R, hfin,
    isCombinatorialManifold_of_space_eq_union K L R hK hL hboundaryK hboundaryL hR, hR⟩

end DifferentialGeometry.Topology.PiecewiseLinear

section ManifoldCapping

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isCombinatorialManifold_union_ball
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {D : Set E} {r : (Fin (n + 2) → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D)
    (hmeet : K.space ∩ D = r '' stdSimplexBoundary (n + 1))
    (hboundary : (boundaryComplex (n + 1) K).space = r '' stdSimplexBoundary (n + 1)) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifold (n + 1) R ∧ R.space = K.space ∪ D := by
  have hD : IsPLBall (n + 1) D := ⟨r, hr⟩
  obtain ⟨L, hLfin, hLspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall (n + 1) L.space := hLspace.symm ▸ hD
  have hrL : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) L.space := hLspace.symm ▸ hr
  have hLboundary : (boundaryComplex (n + 1) L).space = r '' stdSimplexBoundary (n + 1) := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex L hrL,
      simplexBoundary_stdVertices_space]
  obtain ⟨R, hRfin, hR, hRspace⟩ := exists_isCombinatorialManifold_space_union K L hK
    hL.isCombinatorialManifoldWithBoundary
    (by rw [hLspace, hmeet, hboundary]) (by rw [hLspace, hmeet, hLboundary])
  exact ⟨R, hRfin, hR, hRspace.trans (congrArg (K.space ∪ ·) hLspace)⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isCombinatorialManifold_union_ball_pair
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin (n + 2) → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D₁) (hdis : Disjoint D₀ D₁)
    (hmeet₀ : K.space ∩ D₀ = r₀ '' stdSimplexBoundary (n + 1))
    (hmeet₁ : K.space ∩ D₁ = r₁ '' stdSimplexBoundary (n + 1))
    (hboundary : (boundaryComplex (n + 1) K).space =
      r₀ '' stdSimplexBoundary (n + 1) ∪ r₁ '' stdSimplexBoundary (n + 1)) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifold (n + 1) R ∧ R.space = K.space ∪ D₀ ∪ D₁ := by
  have hball₀ : IsPLBall (n + 1) D₀ := ⟨r₀, hr₀⟩
  have hball₁ : IsPLBall (n + 1) D₁ := ⟨r₁, hr₁⟩
  obtain ⟨A, hAfin, hAspace⟩ := hball₀.isPolyhedron.exists_simplicialComplex
  obtain ⟨B, hBfin, hBspace⟩ := hball₁.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hA : IsPLBall (n + 1) A.space := hAspace.symm ▸ hball₀
  have hB : IsPLBall (n + 1) B.space := hBspace.symm ▸ hball₁
  have hAbd : (boundaryComplex (n + 1) A).space = r₀ '' stdSimplexBoundary (n + 1) := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex A (hAspace.symm ▸ hr₀),
      simplexBoundary_stdVertices_space]
  have hBbd : (boundaryComplex (n + 1) B).space = r₁ '' stdSimplexBoundary (n + 1) := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex B (hBspace.symm ▸ hr₁),
      simplexBoundary_stdVertices_space]
  obtain ⟨L, hLfin, hL, hLspace, hLbd⟩ :=
    hA.isCombinatorialManifoldWithBoundary.exists_space_disjoint_union A B
      hB.isCombinatorialManifoldWithBoundary (by rwa [hAspace, hBspace])
  let _ : Finite L.faces := hLfin.to_subtype
  have hmeet : K.space ∩ L.space =
      r₀ '' stdSimplexBoundary (n + 1) ∪ r₁ '' stdSimplexBoundary (n + 1) := by
    rw [hLspace, hAspace, hBspace, inter_union_distrib_left, hmeet₀, hmeet₁]
  obtain ⟨R, hRfin, hR, hRspace⟩ := exists_isCombinatorialManifold_space_union K L hK hL
    (hmeet.trans hboundary.symm) (by rw [hmeet, hLbd, hAbd, hBbd])
  exact ⟨R, hRfin, hR, by rw [hRspace, hLspace, hAspace, hBspace, union_assoc]⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end ManifoldCapping

section CylindricalSurface

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsCylindricalDiagram.exists_surface_annulus_pair {J : Set E} (hJ : IsPLSphere 1 J)
    {f : E × ℝ → F} {S : Set F} (hf : IsCylindricalDiagram f J S)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ K A R : Geometry.SimplicialComplex ℝ F,
      K.faces.Finite ∧ A.faces.Finite ∧ R.faces.Finite ∧
      IsCombinatorialManifold 2 K ∧ IsConnected K.space ∧ K.space = S ∧
      IsCombinatorialManifoldWithBoundary 2 A ∧ IsConnected A.space ∧
      IsCombinatorialManifoldWithBoundary 2 R ∧ IsConnected R.space ∧
      A.space = f '' (J ×ˢ Icc 0 a) ∧ R.space = f '' (J ×ˢ Icc a 1) ∧
      A.space ∪ R.space = K.space ∧ A.space ∩ R.space = f '' (J ×ˢ {0, a}) ∧
      (boundaryComplex 2 A).space = f '' (J ×ˢ {0, a}) ∧
      (boundaryComplex 2 R).space = f '' (J ×ˢ {0, a}) := by
  have hleft := hf.isPLHomeomorphOn_strip hJ.isPolyhedron le_rfl ha.2.le (Or.inr ha.2)
  have hright := hf.isPLHomeomorphOn_strip hJ.isPolyhedron ha.1.le le_rfl (Or.inl ha.1)
  obtain ⟨A, hAfin, hA, hAc, hAsp, hAbd⟩ := hleft.exists_annulus_complex hJ ha.1
  obtain ⟨R, hRfin, hR, hRc, hRsp, hRbd⟩ := hright.exists_annulus_complex hJ ha.2
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite R.faces := hRfin.to_subtype
  have hpair : f '' (J ×ˢ {0, a}) = f '' (J ×ˢ {0}) ∪ f '' (J ×ˢ {a}) := by
    rw [← image_union, ← prod_union, singleton_union]
  have hRbd' : (boundaryComplex 2 R).space = f '' (J ×ˢ {0, a}) := by
    rw [hRbd, hpair, ← hf.image_top_eq_bottom, union_comm]
    rw [← image_union, ← prod_union, singleton_union]
  have hinter : A.space ∩ R.space = f '' (J ×ˢ {0, a}) := by
    rw [hAsp, hRsp, hf.image_strip_inter ha, hpair]
  obtain ⟨K, hKfin, hK, hKsp⟩ := exists_isCombinatorialManifold_space_union A R hA hR
    (hinter.trans hAbd.symm) (hinter.trans hRbd'.symm)
  have hKc : IsConnected K.space := by
    rw [hKsp]
    apply IsConnected.union ?_ hAc hRc
    obtain ⟨x, hx⟩ := hJ.nonempty
    exact ⟨f (x, a), by rw [hinter]; exact ⟨(x, a), ⟨hx, Or.inr rfl⟩, rfl⟩⟩
  have hKspace : K.space = S := by
    rw [hKsp, hAsp, hRsp, hf.image_strip_union ⟨ha.1.le, ha.2.le⟩]
  exact ⟨K, A, R, hKfin, hAfin, hRfin, hK, hKc, hKspace, hA, hAc, hR, hRc,
    hAsp, hRsp, hKsp.symm, hinter, hAbd, hRbd'⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem IsCylindricalDiagram.image_subcylinder_inter_slice {P J : Set E} {S : Set F}
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f P S) (hJP : J ⊆ P)
    (hends : f '' (J ×ˢ {(1 : ℝ)}) = f '' (J ×ˢ {(0 : ℝ)}))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f '' (J ×ˢ Icc (0 : ℝ) 1) ∩ f '' (P ×ˢ {t}) = f '' (J ×ˢ {t}) := by
  have hinj₀ : InjOn f (P ×ˢ {(0 : ℝ)}) := by
    simpa only [Icc_self] using hf.injOn_strip (a := 0) (b := 0)
      le_rfl zero_le_one (Or.inr zero_lt_one)
  have hinj₁ : InjOn f (P ×ˢ {(1 : ℝ)}) := by
    simpa only [Icc_self] using hf.injOn_strip (a := 1) (b := 1)
      zero_le_one le_rfl (Or.inl zero_lt_one)
  apply Subset.antisymm
  · rintro z ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
    rcases hf.eq_or_endpoints x ⟨hJP hx.1, hx.2⟩ y ⟨hy.1, hy.2.symm ▸ ht⟩
      hyx.symm with hxy | hend | hend
    · exact ⟨y, ⟨(congrArg Prod.fst hxy) ▸ hx.1, hy.2⟩, hyx⟩
    · have hx0 : f x ∈ f '' (J ×ˢ {(0 : ℝ)}) := ⟨x, ⟨hx.1, hend.1⟩, rfl⟩
      obtain ⟨w, hw, hwx⟩ := hends.symm ▸ hx0
      have hwy := hinj₁ ⟨hJP hw.1, hw.2⟩ ⟨hy.1, hend.2⟩ (hwx.trans hyx.symm)
      exact ⟨y, ⟨(congrArg Prod.fst hwy) ▸ hw.1, hy.2⟩, hyx⟩
    · have hx1 : f x ∈ f '' (J ×ˢ {(1 : ℝ)}) := ⟨x, ⟨hx.1, hend.1⟩, rfl⟩
      obtain ⟨w, hw, hwx⟩ := hends ▸ hx1
      have hwy := hinj₀ ⟨hJP hw.1, hw.2⟩ ⟨hy.1, hend.2⟩ (hwx.trans hyx.symm)
      exact ⟨y, ⟨(congrArg Prod.fst hwy) ▸ hw.1, hy.2⟩, hyx⟩
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨⟨x, ⟨hx.1, hx.2.symm ▸ ht⟩, rfl⟩, ⟨x, ⟨hJP hx.1, hx.2⟩, rfl⟩⟩

omit [FiniteDimensional ℝ F] in
theorem IsCylindricalDiagram.closure_sdiff_image_strip {P : Set E} {S : Set F}
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f P S) (hP : IsCompact P)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    closure (S \ f '' (P ×ˢ Icc 0 a)) = f '' (P ×ˢ Icc a 1) := by
  have hset : S \ f '' (P ×ˢ Icc 0 a) = f '' (P ×ˢ Ioo a 1) := by
    apply Subset.antisymm
    · rintro z ⟨hz, hn⟩
      obtain ⟨x, hx, rfl⟩ := hf.image_eq.symm ▸ hz
      have hax : a < x.2 := lt_of_not_ge fun h => hn ⟨x, ⟨hx.1, hx.2.1, h⟩, rfl⟩
      have hx1 : x.2 ≠ 1 := by
        intro h
        have hb : f x ∈ f '' (P ×ˢ {0}) := hf.image_top_eq_bottom ▸ ⟨x, ⟨hx.1, h⟩, rfl⟩
        have hsub : P ×ˢ {(0 : ℝ)} ⊆ P ×ˢ Icc 0 a :=
          fun _ hy => ⟨hy.1, hy.2.symm ▸ ⟨le_rfl, ha.1.le⟩⟩
        exact hn (image_mono hsub hb)
      exact ⟨x, ⟨hx.1, hax, lt_of_le_of_ne hx.2.2 hx1⟩, rfl⟩
    · rintro z ⟨x, hx, rfl⟩
      have hxI : x ∈ P ×ˢ Icc (0 : ℝ) 1 := ⟨hx.1, ha.1.le.trans hx.2.1.le, hx.2.2.le⟩
      refine ⟨hf.image_eq ▸ ⟨x, hxI, rfl⟩, ?_⟩
      rintro ⟨y, hy, hyx⟩
      rcases hf.eq_or_endpoints x hxI y ⟨hy.1, hy.2.1, hy.2.2.trans ha.2.le⟩
        hyx.symm with hxy | hend | hend
      · have hs := congrArg Prod.snd hxy
        exact hx.2.1.not_ge (hs.symm ▸ hy.2.2)
      · exact (ha.1.trans hx.2.1).ne' hend.1
      · exact hx.2.2.ne hend.1
  rw [hset]
  have hc : ContinuousOn f (P ×ˢ Icc a 1) := hf.isPiecewiseAffineOn.continuousOn.mono
    (fun _ hz => ⟨hz.1, ha.1.le.trans hz.2.1, hz.2.2⟩)
  have hcl : closure (P ×ˢ Ioo a 1) = P ×ˢ Icc a 1 := by
    rw [closure_prod_eq, hP.isClosed.closure_eq, closure_Ioo ha.2.ne]
  apply Subset.antisymm
  · exact closure_minimal (image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
      ((hP.prod isCompact_Icc).image_of_continuousOn hc).isClosed
  · have h := (hcl.symm ▸ hc).image_closure
    rwa [hcl] at h

end DifferentialGeometry.Topology.PiecewiseLinear

end CylindricalSurface
