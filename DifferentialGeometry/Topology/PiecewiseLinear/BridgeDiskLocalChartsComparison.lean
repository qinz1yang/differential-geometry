/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BridgeArcShrinking
public import DifferentialGeometry.Topology.PiecewiseLinear.BridgeDiskLocalChartsOpen
public import DifferentialGeometry.Topology.PiecewiseLinear.BridgeDiskTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.ConicalCrosscutPair
public import DifferentialGeometry.Topology.PiecewiseLinear.ConicalHalfArcPair

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem geometricLink_space_inter_of_subcomplex_space_eq
    (T K L R : Geometry.SimplicialComplex ℝ E)
    (hKT : K.faces ⊆ T.faces) (hLT : L.faces ⊆ T.faces) (hRT : R.faces ⊆ T.faces)
    (hR : R.space = K.space ∩ L.space) (x : E) :
    (SimplicialComplex.geometricLink R {x}).space =
      (SimplicialComplex.geometricLink K {x}).space ∩
        (SimplicialComplex.geometricLink L {x}).space := by
  have hcompat := fun s (hs : s ∈ K.faces) t (ht : t ∈ L.faces) =>
    T.inter_subset_convexHull (hKT hs) (hLT ht)
  have heq : R = intersectionComplex K L := eq_of_faces_subset_of_space_eq R _ T hRT
    (fun _ hs => hKT hs.1) (hR.trans (intersectionComplex_space K L hcompat).symm)
  rw [heq, geometricLink_intersectionComplex]
  apply intersectionComplex_space
  intro s hs t ht
  exact (SimplicialComplex.geometricLink T {x}).inter_subset_convexHull
    ⟨hs.1, hs.2.1, hKT hs.2.2⟩ ⟨ht.1, ht.2.1, hLT ht.2.2⟩

open Classical in
theorem geometricLink_space_union_of_subcomplex_space_eq
    (T K L R : Geometry.SimplicialComplex ℝ E)
    (hKT : K.faces ⊆ T.faces) (hLT : L.faces ⊆ T.faces) (hRT : R.faces ⊆ T.faces)
    (hR : R.space = K.space ∪ L.space) (x : E) :
    (SimplicialComplex.geometricLink R {x}).space =
      (SimplicialComplex.geometricLink K {x}).space ∪
        (SimplicialComplex.geometricLink L {x}).space := by
  have hcompat := fun s (hs : s ∈ K.faces) t (ht : t ∈ L.faces) =>
    T.inter_subset_convexHull (hKT hs) (hLT ht)
  have heq : R = unionComplex K L hcompat := eq_of_faces_subset_of_space_eq R _ T hRT
    (fun _ hs => hs.elim (fun hs => hKT hs) (fun hs => hLT hs))
    (hR.trans (unionComplex_space K L hcompat).symm)
  rw [heq]
  exact geometricLink_space_unionComplex K L hcompat {x}

open Classical in
theorem geometricLink_space_eq_empty_of_finite_space
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.space.Finite) (x : E) :
    (SimplicialComplex.geometricLink K {x}).space = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hseg : segment ℝ x y ⊆ K.space := by
    rw [segment_eq_image_lineMap]
    rintro z ⟨t, ht, rfl⟩
    simpa only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] using
      mem_convexHull_insert_of_mem_geometricLink_space K hy ht.1 ht.2
  have hsingle := (convex_segment x y).isPreconnected.isDiscrete_iff_subsingleton.mp
    (hK.subset hseg).isDiscrete
  have hxy := hsingle (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  exact notMem_geometricLink_space K (hxy ▸ hy)

open Classical in
theorem geometricLink_space_eq_empty_of_notMem_space
    (K : Geometry.SimplicialComplex ℝ E) {x : E} (hx : x ∉ K.space) :
    (SimplicialComplex.geometricLink K {x}).space = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact hx (by simpa only [zero_smul, add_zero] using
    mem_convexHull_insert_of_mem_geometricLink_space K hy (t := 0) le_rfl zero_le_one)

variable [FiniteDimensional ℝ E]

theorem IsBridgeDisk.exists_frontier_parametrization
    {C A B : Set E} {a b : E} (h : IsBridgeDisk C A B a b) :
    ∃ δ : ℝ → E, IsPLHomeomorphOn δ (Icc 0 1) (B ∩ frontier C) ∧ δ 0 = a ∧ δ 1 = b := by
  classical
  have hcopy := h
  obtain ⟨q, hq, _, _, _, _, _⟩ := hcopy
  have hB : IsPLBall 2 B := ⟨q, hq⟩
  obtain ⟨K, hKfin, hKB⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := h.exists_parametrization
  have hbd := h.boundary_eq K hKB
  obtain ⟨R, δ, hδ, hδ0, hδ1, hAR, hmeet⟩ := exists_complementary_arc_of_isPLSphere_one
    (isPLSphere_boundaryComplex_space_of_isPLBall K (hKB.symm ▸ hB)) hγ
    (hbd.symm ▸ subset_union_left)
  have hAB : A ⊆ B := (subset_union_left.trans hbd.symm.subset).trans
    ((boundaryComplex_space_subset 2 K).trans hKB.subset)
  have hR : R = B ∩ frontier C := by
    rw [hγ0, hγ1] at hmeet
    ext x
    have hc := Set.ext_iff.mp (hAR.trans hbd) x
    have hm := Set.ext_iff.mp hmeet x
    have hi := Set.ext_iff.mp h.inter_frontier x
    simp only [mem_union, mem_inter_iff] at hc hm hi ⊢
    constructor
    · intro hx
      by_cases hxA : x ∈ A
      · exact ⟨hAB hxA, (hi.mpr (hm.mp ⟨hxA, hx⟩)).2⟩
      · exact (hc.mp (Or.inr hx)).resolve_left hxA
    · intro hx
      by_cases hxA : x ∈ A
      · exact (hm.mpr (hi.mp ⟨hxA, hx.2⟩)).2
      · exact (hc.mpr (Or.inr hx)).resolve_left hxA
  exact ⟨δ, hR ▸ hδ, hδ0.trans hγ0, hδ1.trans hγ1⟩
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsBridgeDisk.geometricLink_traces
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C)
    (T K L M R : Geometry.SimplicialComplex ℝ E) [Finite T.faces]
    (hKT : K.faces ⊆ T.faces) (hLT : L.faces ⊆ T.faces)
    (hMT : M.faces ⊆ T.faces) (hRT : R.faces ⊆ T.faces)
    (hKC : K.space = C) (hLB : L.space = B) (hMA : M.space = A)
    (hRβ : R.space = B ∩ frontier C) (hCT : C ⊆ interior T.space)
    (hxT : {x} ∈ T.faces) (hxβ : x ∈ B ∩ frontier C) :
    IsPLSphere 2 (SimplicialComplex.geometricLink T {x}).space ∧
    IsPLBall 2 (SimplicialComplex.geometricLink K {x}).space ∧
    IsPLBall 1 (SimplicialComplex.geometricLink L {x}).space ∧
    (SimplicialComplex.geometricLink L {x}).space ⊆
      (SimplicialComplex.geometricLink K {x}).space ∧
    (SimplicialComplex.geometricLink L {x}).space ∩
      (boundaryComplex 2 (SimplicialComplex.geometricLink K {x})).space =
        (SimplicialComplex.geometricLink R {x}).space ∧
    (boundaryComplex 1 (SimplicialComplex.geometricLink L {x})).space =
      (SimplicialComplex.geometricLink M {x}).space ∪
        (SimplicialComplex.geometricLink R {x}).space ∧
    Disjoint (SimplicialComplex.geometricLink M {x}).space
      (SimplicialComplex.geometricLink R {x}).space ∧
    (x ∈ ({a, b} : Set E) →
      IsPLBall 0 (SimplicialComplex.geometricLink M {x}).space ∧
      IsPLBall 0 (SimplicialComplex.geometricLink R {x}).space) ∧
    (x ∉ ({a, b} : Set E) →
      (SimplicialComplex.geometricLink M {x}).space = ∅ ∧
      (SimplicialComplex.geometricLink R {x}).space =
        (boundaryComplex 1 (SimplicialComplex.geometricLink L {x})).space) := by
  let _ : Finite K.faces := ((Set.toFinite T.faces).subset hKT).to_subtype
  let _ : Finite L.faces := ((Set.toFinite T.faces).subset hLT).to_subtype
  let _ : Finite M.faces := ((Set.toFinite T.faces).subset hMT).to_subtype
  let _ : Finite R.faces := ((Set.toFinite T.faces).subset hRT).to_subtype
  have hcopy := h
  obtain ⟨q, hq, hBC, _, _, _, _⟩ := hcopy
  have hL : IsPLBall 2 L.space := hLB.symm ▸ (show IsPLBall 2 B from ⟨q, hq⟩)
  have hK : IsPLBall 3 K.space := hKC.symm ▸ hC
  have hbdK : (boundaryComplex 3 K).space = frontier C := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K
      hK.isCombinatorialManifoldWithBoundary, hKC]
  have hbdL := h.boundary_eq L hLB
  have hvertex (S : Geometry.SimplicialComplex ℝ E) (hST : S.faces ⊆ T.faces)
      (hxS : x ∈ S.space) : {x} ∈ S.faces := by
    by_contra hnot
    exact notMem_space_of_notMem_faces hST hxT hnot (mem_openSimplex_singleton x) hxS
  have hxK : {x} ∈ K.faces := hvertex K hKT (hKC.symm ▸ hBC hxβ.1)
  have hxL : {x} ∈ L.faces := hvertex L hLT (hLB.symm ▸ hxβ.1)
  have hxR : {x} ∈ R.faces := hvertex R hRT (hRβ.symm ▸ hxβ)
  have hKlink : IsPLBall 2 (SimplicialComplex.geometricLink K {x}).space := by
    apply (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision K K
      hK.isCombinatorialManifoldWithBoundary (IsSubdivision.refl K) hxK).mpr
    exact hbdK.symm ▸ hxβ.2
  have hLlink : IsPLBall 1 (SimplicialComplex.geometricLink L {x}).space := by
    apply (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision L L
      hL.isCombinatorialManifoldWithBoundary (IsSubdivision.refl L) hxL).mpr
    exact hbdL.symm.subset (Or.inr hxβ)
  have hLK : L.faces ⊆ K.faces := by
    intro s hs
    by_contra hnot
    exact notMem_space_of_notMem_faces hKT (hLT hs) hnot
      (centroid_mem_openSimplex (L.nonempty_of_mem_faces hs))
      (hKC.symm.subset (hBC (hLB.subset
        (L.convexHull_subset_space hs (s.centroid_mem_convexHull
          (L.nonempty_of_mem_faces hs))))))
  have hlinksub : (SimplicialComplex.geometricLink L {x}).space ⊆
      (SimplicialComplex.geometricLink K {x}).space :=
    space_mono_of_faces_subset (fun _ hs => ⟨hs.1, hs.2.1, hLK hs.2.2⟩)
  have htrace : (SimplicialComplex.geometricLink L {x}).space ∩
      (boundaryComplex 2 (SimplicialComplex.geometricLink K {x})).space =
        (SimplicialComplex.geometricLink R {x}).space := by
    rw [← geometricLink_boundaryComplex (n := 2)]
    exact (geometricLink_space_inter_of_subcomplex_space_eq T L (boundaryComplex 3 K) R
      hLT ((boundaryComplex_faces_subset 3 K).trans hKT) hRT
      (by rw [hRβ, hLB, hbdK]) x).symm
  have hlinkbd : (boundaryComplex 1 (SimplicialComplex.geometricLink L {x})).space =
      (SimplicialComplex.geometricLink M {x}).space ∪
        (SimplicialComplex.geometricLink R {x}).space := by
    rw [← geometricLink_boundaryComplex (n := 1)]
    exact geometricLink_space_union_of_subcomplex_space_eq T M R (boundaryComplex 2 L)
      hMT hRT ((boundaryComplex_faces_subset 2 L).trans hLT)
      (by rw [hbdL, hMA, hRβ]) x
  have hAB : A ⊆ B := (subset_union_left.trans hbdL.symm.subset).trans
    ((boundaryComplex_space_subset 2 L).trans hLB.subset)
  have hAβ : A ∩ (B ∩ frontier C) = {a, b} := by
    calc
      A ∩ (B ∩ frontier C) = A ∩ frontier C := by
        ext y
        exact ⟨fun hy => ⟨hy.1, hy.2.2⟩, fun hy => ⟨hy.1, hAB hy.1, hy.2⟩⟩
      _ = {a, b} := h.inter_frontier
  have hdis : Disjoint (SimplicialComplex.geometricLink M {x}).space
      (SimplicialComplex.geometricLink R {x}).space := by
    let I := restrict M R.space
    have hI : I.space = M.space ∩ R.space :=
      restrict_space_eq_inter_of_faces_subset T M R hMT hRT
    have hIfin : I.space.Finite := by
      rw [hI, hMA, hRβ, hAβ]
      exact (finite_singleton b).insert a
    rw [disjoint_iff_inter_eq_empty,
      ← geometricLink_space_inter_of_subcomplex_space_eq T M R I hMT hRT
        ((restrict_faces_subset M R.space).trans hMT) hI x]
    exact geometricLink_space_eq_empty_of_finite_space I hIfin x
  refine ⟨isPLSphere_geometricLink_of_mem_nhds hdim T hxT
    (mem_interior_iff_mem_nhds.mp (hCT (hBC hxβ.1))), hKlink, hLlink,
    hlinksub, htrace, hlinkbd, hdis, ?_, ?_⟩
  · intro hxends
    obtain ⟨γ, hγ, hγ0, hγ1⟩ := h.exists_parametrization
    obtain ⟨δ, hδ, hδ0, hδ1⟩ := h.exists_frontier_parametrization
    have hM : IsPLBall 1 M.space := hMA.symm ▸
      (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
    have hR : IsPLBall 1 R.space := hRβ.symm ▸ h.isPLBall_inter_frontier
    have hMbd : (boundaryComplex 1 M).space = {a, b} := by
      rw [boundaryComplex_space_of_parametrized_Icc M zero_lt_one (hMA.symm ▸ hγ), hγ0, hγ1]
    have hRbd : (boundaryComplex 1 R).space = {a, b} := by
      rw [boundaryComplex_space_of_parametrized_Icc R zero_lt_one (hRβ.symm ▸ hδ), hδ0, hδ1]
    have hxM : {x} ∈ M.faces := hvertex M hMT (boundaryComplex_space_subset 1 M
      (hMbd.symm ▸ hxends))
    exact ⟨(isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision M M
      hM.isCombinatorialManifoldWithBoundary (IsSubdivision.refl M) hxM).mpr
        (hMbd.symm ▸ hxends),
      (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision R R
        hR.isCombinatorialManifoldWithBoundary (IsSubdivision.refl R) hxR).mpr
        (hRbd.symm ▸ hxends)⟩
  · intro hxends
    have hxM : x ∉ M.space := by
      intro hx
      exact hxends (h.inter_frontier.subset ⟨hMA.subset hx, hxβ.2⟩)
    have hempty := geometricLink_space_eq_empty_of_notMem_space M hxM
    exact ⟨hempty, by simpa only [hempty, empty_union] using hlinkbd.symm⟩
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
open Classical in
theorem eventually_mem_cone_geometricLink_iff
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {x : E} (hx : {x} ∈ K.faces) :
    ∀ᶠ z in 𝓝 x, z ∈ coneSet x (SimplicialComplex.geometricLink K {x}).space ↔ z ∈ K.space := by
  rw [← coneComplex_space_eq_coneSet (isConeBase_geometricLink K),
    ← closedStar_eq_coneComplex_space K hx]
  exact eventually_mem_closedStar_iff K x

open Classical in
theorem IsBridgeDisk.exists_conical_endpoint_model
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C) (hxends : x ∈ ({a, b} : Set E)) :
    ∃ (S : Geometry.SimplicialComplex ℝ E) (D J : Set E)
      (r : (Fin 3 → ℝ) → E) (η : ℝ → E),
      S.faces.Finite ∧ IsConeBase x S ∧ IsPLSphere 2 S.space ∧ coneSet x S.space ∈ 𝓝 x ∧
      D ⊆ S.space ∧ IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      IsPLHomeomorphOn η (Icc 0 1) J ∧ J ⊆ D ∧
      J ∩ (r '' stdSimplexBoundary 2) = {η 0} ∧
      (∀ᶠ z in 𝓝 x, z ∈ coneSet x D ↔ z ∈ C) ∧
      (∀ᶠ z in 𝓝 x, z ∈ coneSet x (r '' stdSimplexBoundary 2) ↔ z ∈ frontier C) ∧
      (∀ᶠ z in 𝓝 x, z ∈ coneSet x J ↔ z ∈ B) ∧
      (∀ᶠ z in 𝓝 x, z ∈ segment ℝ x (η 0) ↔ z ∈ B ∩ frontier C) ∧
      (∀ᶠ z in 𝓝 x, z ∈ segment ℝ x (η 1) ↔ z ∈ A) := by
  have hxA : x ∈ A := (h.inter_frontier.symm.subset hxends).1
  have hxfront : x ∈ frontier C := (h.inter_frontier.symm.subset hxends).2
  have hcopy := h
  obtain ⟨q, hq, hBC, hbase, _, _, _⟩ := hcopy
  have hAB : A ⊆ B := by
    rw [← hbase]
    exact (image_mono (fun _ hz => by exact hz.1)).trans hq.image_eq.subset
  have hxβ : x ∈ B ∩ frontier C := ⟨hAB hxA, hxfront⟩
  obtain ⟨T, hTfin, hCT, hTC, hTB, hTA, hTβ, _, _, hxT⟩ :=
    h.exists_compatible_triangulation hC.isPolyhedron hxβ
  let _ : Finite T.faces := hTfin.to_subtype
  let K := restrict T C
  let L := restrict T B
  let M := restrict T A
  let R := restrict T (B ∩ frontier C)
  let _ : Finite K.faces := (restrict_faces_finite T C).to_subtype
  let _ : Finite L.faces := (restrict_faces_finite T B).to_subtype
  let _ : Finite M.faces := (restrict_faces_finite T A).to_subtype
  let _ : Finite R.faces := (restrict_faces_finite T (B ∩ frontier C)).to_subtype
  obtain ⟨hS, hD, hJ, hJD, htrace, hbdJ, hdis, hends, _⟩ := h.geometricLink_traces hdim hC
    T K L M R (restrict_faces_subset T C) (restrict_faces_subset T B)
    (restrict_faces_subset T A) (restrict_faces_subset T (B ∩ frontier C))
    hTC hTB hTA hTβ hCT hxT hxβ
  obtain ⟨hM0, hR0⟩ := hends hxends
  obtain ⟨u, hu⟩ := isPLBall_zero_iff.mp hR0
  obtain ⟨v, hv⟩ := isPLBall_zero_iff.mp hM0
  have huv : u ≠ v := by
    intro heq
    exact Set.disjoint_left.mp hdis (hv.symm ▸ mem_singleton v)
      (hu.symm ▸ (show v ∈ ({u} : Set E) from heq ▸ mem_singleton u))
  have hbd : (boundaryComplex 1 (SimplicialComplex.geometricLink L {x})).space = {u, v} := by
    rw [hbdJ, hv, hu]
    ext z
    simp only [mem_union, mem_singleton_iff, mem_insert_iff]
    exact or_comm
  obtain ⟨η, hη, hη0, hη1⟩ := exists_isPLHomeomorphOn_Icc_with_boundary_endpoints
    (SimplicialComplex.geometricLink L {x}) hJ hbd
  obtain ⟨r, hr⟩ := hD
  have hrbd := hr.image_stdSimplexBoundary_eq_boundaryComplex
    (SimplicialComplex.geometricLink K {x}) rfl
  have hxK : {x} ∈ K.faces := ⟨hxT, by simpa using hBC hxβ.1⟩
  have hxL : {x} ∈ L.faces := ⟨hxT, by simpa using hxβ.1⟩
  have hxM : {x} ∈ M.faces := ⟨hxT, by simpa using hxA⟩
  have hxR : {x} ∈ R.faces := ⟨hxT, by simpa using hxβ⟩
  have hK : IsPLBall 3 K.space := hTC.symm ▸ hC
  have hfront : (boundaryComplex 3 K).space = frontier C := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K
      hK.isCombinatorialManifoldWithBoundary, hTC]
  have hxfrontK : {x} ∈ (boundaryComplex 3 K).faces := by
    by_contra hnot
    exact notMem_space_of_notMem_faces (boundaryComplex_faces_subset 3 K) hxK hnot
      (mem_openSimplex_singleton x) (hfront.symm ▸ hxfront)
  have hsegR : coneSet x (SimplicialComplex.geometricLink R {x}).space = segment ℝ x (η 0) := by
    rw [hu, hη0, coneSet_eq_iUnion_segment (singleton_nonempty u), biUnion_singleton]
  have hsegM : coneSet x (SimplicialComplex.geometricLink M {x}).space = segment ℝ x (η 1) := by
    rw [hv, hη1, coneSet_eq_iUnion_segment (singleton_nonempty v), biUnion_singleton]
  refine ⟨SimplicialComplex.geometricLink T {x},
    (SimplicialComplex.geometricLink K {x}).space,
    (SimplicialComplex.geometricLink L {x}).space, r, η,
    (hTfin.subset (geometricLink_faces_subset T {x})), isConeBase_geometricLink T,
    hS, ?_, space_mono_of_faces_subset (fun _ hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩),
    hr, hη, hJD, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← coneComplex_space_eq_coneSet (isConeBase_geometricLink T),
      ← closedStar_eq_coneComplex_space T hxT]
    exact closedStar_mem_nhds T (mem_interior_iff_mem_nhds.mp (hCT (hBC hxβ.1)))
  · rw [hrbd, htrace, hu, hη0]
  · simpa only [K, hTC] using eventually_mem_cone_geometricLink_iff K hxK
  · rw [hrbd, ← geometricLink_boundaryComplex (n := 2)]
    simpa only [hfront] using eventually_mem_cone_geometricLink_iff (boundaryComplex 3 K) hxfrontK
  · simpa only [L, hTB] using eventually_mem_cone_geometricLink_iff L hxL
  · rw [← hsegR]
    simpa only [R, hTβ] using eventually_mem_cone_geometricLink_iff R hxR
  · rw [← hsegM]
    simpa only [M, hTA] using eventually_mem_cone_geometricLink_iff M hxM
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsBridgeDisk.exists_conical_frontier_model
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C)
    (hxβ : x ∈ B ∩ frontier C) (hxends : x ∉ ({a, b} : Set E)) :
    ∃ (S : Geometry.SimplicialComplex ℝ E) (D J : Set E)
      (r : (Fin 3 → ℝ) → E) (η : ℝ → E),
      S.faces.Finite ∧ IsConeBase x S ∧ IsPLSphere 2 S.space ∧ coneSet x S.space ∈ 𝓝 x ∧
      D ⊆ S.space ∧ IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      IsPLHomeomorphOn η (Icc 0 1) J ∧ J ⊆ D ∧
      J ∩ (r '' stdSimplexBoundary 2) = {η 0, η 1} ∧
      (∀ᶠ z in 𝓝 x, z ∈ coneSet x D ↔ z ∈ C) ∧
      (∀ᶠ z in 𝓝 x, z ∈ coneSet x (r '' stdSimplexBoundary 2) ↔ z ∈ frontier C) ∧
      (∀ᶠ z in 𝓝 x, z ∈ coneSet x J ↔ z ∈ B) ∧
      (∀ᶠ z in 𝓝 x, z ∈ segment ℝ x (η 0) ∪ segment ℝ x (η 1) ↔
        z ∈ B ∩ frontier C) ∧ Aᶜ ∈ 𝓝 x := by
  obtain ⟨T, hTfin, hCT, hTC, hTB, hTA, hTβ, _, _, hxT⟩ :=
    h.exists_compatible_triangulation hC.isPolyhedron hxβ
  let _ : Finite T.faces := hTfin.to_subtype
  let K := restrict T C
  let L := restrict T B
  let M := restrict T A
  let R := restrict T (B ∩ frontier C)
  let _ : Finite K.faces := (restrict_faces_finite T C).to_subtype
  let _ : Finite L.faces := (restrict_faces_finite T B).to_subtype
  let _ : Finite M.faces := (restrict_faces_finite T A).to_subtype
  let _ : Finite R.faces := (restrict_faces_finite T (B ∩ frontier C)).to_subtype
  obtain ⟨hS, hD, hJ, hJD, htrace, _, _, _, hinner⟩ := h.geometricLink_traces hdim hC
    T K L M R (restrict_faces_subset T C) (restrict_faces_subset T B)
    (restrict_faces_subset T A) (restrict_faces_subset T (B ∩ frontier C))
    hTC hTB hTA hTβ hCT hxT hxβ
  obtain ⟨_, hRbd⟩ := hinner hxends
  obtain ⟨η, hη⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hJ
  have hηbd := boundaryComplex_space_of_parametrized_Icc
    (SimplicialComplex.geometricLink L {x}) zero_lt_one hη
  obtain ⟨r, hr⟩ := hD
  have hrbd := hr.image_stdSimplexBoundary_eq_boundaryComplex
    (SimplicialComplex.geometricLink K {x}) rfl
  have hcopy := h
  obtain ⟨q, hq, hBC, _, _, _, _⟩ := hcopy
  have hxK : {x} ∈ K.faces := ⟨hxT, by simpa using hBC hxβ.1⟩
  have hxL : {x} ∈ L.faces := ⟨hxT, by simpa using hxβ.1⟩
  have hxR : {x} ∈ R.faces := ⟨hxT, by simpa using hxβ⟩
  have hK : IsPLBall 3 K.space := hTC.symm ▸ hC
  have hfront : (boundaryComplex 3 K).space = frontier C := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K
      hK.isCombinatorialManifoldWithBoundary, hTC]
  have hxfrontK : {x} ∈ (boundaryComplex 3 K).faces := by
    by_contra hnot
    exact notMem_space_of_notMem_faces (boundaryComplex_faces_subset 3 K) hxK hnot
      (mem_openSimplex_singleton x) (hfront.symm ▸ hxβ.2)
  have hsegR : coneSet x (SimplicialComplex.geometricLink R {x}).space =
      segment ℝ x (η 0) ∪ segment ℝ x (η 1) := by
    rw [hRbd, hηbd, coneSet_eq_iUnion_segment (show ({η 0, η 1} : Set E).Nonempty from
      ⟨η 0, Or.inl rfl⟩), biUnion_pair]
  refine ⟨SimplicialComplex.geometricLink T {x},
    (SimplicialComplex.geometricLink K {x}).space,
    (SimplicialComplex.geometricLink L {x}).space, r, η,
    (hTfin.subset (geometricLink_faces_subset T {x})), isConeBase_geometricLink T,
    hS, ?_, space_mono_of_faces_subset (fun _ hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩),
    hr, hη, hJD, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← coneComplex_space_eq_coneSet (isConeBase_geometricLink T),
      ← closedStar_eq_coneComplex_space T hxT]
    exact closedStar_mem_nhds T (mem_interior_iff_mem_nhds.mp (hCT (hBC hxβ.1)))
  · rw [hrbd, htrace, hRbd, hηbd]
  · simpa only [K, hTC] using eventually_mem_cone_geometricLink_iff K hxK
  · rw [hrbd, ← geometricLink_boundaryComplex (n := 2)]
    simpa only [hfront] using eventually_mem_cone_geometricLink_iff (boundaryComplex 3 K) hxfrontK
  · simpa only [L, hTB] using eventually_mem_cone_geometricLink_iff L hxL
  · rw [← hsegR]
    simpa only [R, hTβ] using eventually_mem_cone_geometricLink_iff R hxR
  · obtain ⟨γ, hγ, _, _⟩ := h.exists_parametrization
    exact ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ).isPolyhedron.isClosed.isOpen_compl
      |>.mem_nhds
      (fun hx => hxends (h.inter_frontier.subset ⟨hx, hxβ.2⟩))
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem segment_subset_coneSet_of_mem {S : Set E} {z : E} (p : E) (hz : z ∈ S) :
    segment ℝ p z ⊆ coneSet p S := by
  have h := coneSet_mono p (singleton_subset_iff.mpr hz)
  simpa only [coneSet_eq_iUnion_segment (singleton_nonempty z), biUnion_singleton] using h

theorem IsBridgeDisk.exists_local_equivalence_at_endpoints
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    {C' A' B' : Set F} {a' b' y : F} (h' : IsBridgeDisk C' A' B' a' b')
    (hdim : Module.finrank ℝ E = 3) (hdim' : Module.finrank ℝ F = 3)
    (hC : IsPLBall 3 C) (hC' : IsPLBall 3 C')
    (hx : x ∈ ({a, b} : Set E)) (hy : y ∈ ({a', b'} : Set F)) :
    ∃ (U : Set E) (V : Set F) (f : E → F),
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ IsPLHomeomorphOn f U V ∧ f x = y ∧
      f '' (U ∩ C) = V ∩ C' ∧ f '' (U ∩ frontier C) = V ∩ frontier C' ∧
      f '' (U ∩ B) = V ∩ B' ∧ f '' (U ∩ (B ∩ frontier C)) = V ∩ (B' ∩ frontier C') ∧
      f '' (U ∩ A) = V ∩ A' := by
  obtain ⟨S, D, J, r, η, hSfin, hScone, hS, hSnhds, hDS, hr, hη, hJD, hmeet,
    hCgerm, hFgerm, hBgerm, hβgerm, hAgerm⟩ := h.exists_conical_endpoint_model hdim hC hx
  obtain ⟨S', D', J', r', η', hSfin', hScone', hS', hSnhds', hDS', hr', hη', hJD', hmeet',
    hCgerm', hFgerm', hBgerm', hβgerm', hAgerm'⟩ :=
      h'.exists_conical_endpoint_model hdim' hC' hy
  let _ : Finite S.faces := hSfin.to_subtype
  let _ : Finite S'.faces := hSfin'.to_subtype
  obtain ⟨f, hf, hfx, hfC, hfF, hfB, hfβ, hfA⟩ :=
    exists_isPLHomeomorphOn_cone_disk_arc_pair_of_boundary_singleton hScone hScone' hS hS'
      hDS hDS' hr hη hJD hmeet hr' hη' hJD' hmeet'
  let P : Fin 5 → Set E := ![coneSet x D, coneSet x (r '' stdSimplexBoundary 2),
    coneSet x J, segment ℝ x (η 0), segment ℝ x (η 1)]
  let Q : Fin 5 → Set F := ![coneSet y D', coneSet y (r' '' stdSimplexBoundary 2),
    coneSet y J', segment ℝ y (η' 0), segment ℝ y (η' 1)]
  let Z : Fin 5 → Set E := ![C, frontier C, B, B ∩ frontier C, A]
  let Z' : Fin 5 → Set F := ![C', frontier C', B', B' ∩ frontier C', A']
  have hPsub : ∀ i, P i ⊆ coneSet x S.space := by
    intro i
    fin_cases i <;> dsimp [P]
    · exact coneSet_mono x hDS
    · exact coneSet_mono x (((image_mono (fun _ hz => by exact hz.1)).trans hr.image_eq.subset).trans hDS)
    · exact coneSet_mono x (hJD.trans hDS)
    · exact segment_subset_coneSet_of_mem x (hDS (hJD (hη.bijOn.mapsTo (by norm_num))))
    · exact segment_subset_coneSet_of_mem x (hDS (hJD (hη.bijOn.mapsTo (by norm_num))))
  have hmap : ∀ i, f '' P i = Q i := by
    intro i
    fin_cases i
    · exact hfC
    · exact hfF
    · exact hfB
    · exact hfβ
    · exact hfA
  have hsource : ∀ i, ∀ᶠ z in 𝓝 x, z ∈ P i ↔ z ∈ Z i := by
    intro i
    fin_cases i
    · exact hCgerm
    · exact hFgerm
    · exact hBgerm
    · exact hβgerm
    · exact hAgerm
  have htarget : ∀ i, ∀ᶠ z in 𝓝 y, z ∈ Q i ↔ z ∈ Z' i := by
    intro i
    fin_cases i
    · exact hCgerm'
    · exact hFgerm'
    · exact hBgerm'
    · exact hβgerm'
    · exact hAgerm'
  obtain ⟨U, V, hU, hV, hxU, hyV, _, _, hfUV, hflags⟩ :=
    hf.exists_open_restriction_of_finite_germs (hdim.trans hdim'.symm) hSnhds hfx
      hPsub hmap hsource htarget
  exact ⟨U, V, f, hU, hV, hxU, hyV, hfUV, hfx,
    hflags 0, hflags 1, hflags 2, hflags 3, hflags 4⟩

theorem IsBridgeDisk.exists_local_equivalence_at_frontier
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    {C' A' B' : Set F} {a' b' y : F} (h' : IsBridgeDisk C' A' B' a' b')
    (hdim : Module.finrank ℝ E = 3) (hdim' : Module.finrank ℝ F = 3)
    (hC : IsPLBall 3 C) (hC' : IsPLBall 3 C')
    (hxβ : x ∈ B ∩ frontier C) (hyβ : y ∈ B' ∩ frontier C')
    (hx : x ∉ ({a, b} : Set E)) (hy : y ∉ ({a', b'} : Set F)) :
    ∃ (U : Set E) (V : Set F) (f : E → F),
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ IsPLHomeomorphOn f U V ∧ f x = y ∧
      f '' (U ∩ C) = V ∩ C' ∧ f '' (U ∩ frontier C) = V ∩ frontier C' ∧
      f '' (U ∩ B) = V ∩ B' ∧ f '' (U ∩ (B ∩ frontier C)) = V ∩ (B' ∩ frontier C') ∧
      f '' (U ∩ A) = V ∩ A' := by
  obtain ⟨S, D, J, r, η, hSfin, hScone, hS, hSnhds, hDS, hr, hη, hJD, hmeet,
    hCgerm, hFgerm, hBgerm, hβgerm, hAgerm⟩ := h.exists_conical_frontier_model hdim hC hxβ hx
  obtain ⟨S', D', J', r', η', hSfin', hScone', hS', hSnhds', hDS', hr', hη', hJD', hmeet',
    hCgerm', hFgerm', hBgerm', hβgerm', hAgerm'⟩ :=
      h'.exists_conical_frontier_model hdim' hC' hyβ hy
  let _ : Finite S.faces := hSfin.to_subtype
  let _ : Finite S'.faces := hSfin'.to_subtype
  obtain ⟨f, hf, hfx, hfC, hfF, hfB, hfβ₀, hfβ₁⟩ :=
    exists_isPLHomeomorphOn_cone_disk_crosscut_pair hScone hScone' hS hS'
      hDS hDS' hr hη hJD hmeet hr' hη' hJD' hmeet'
  let P : Fin 5 → Set E := ![coneSet x D, coneSet x (r '' stdSimplexBoundary 2),
    coneSet x J, segment ℝ x (η 0) ∪ segment ℝ x (η 1), ∅]
  let Q : Fin 5 → Set F := ![coneSet y D', coneSet y (r' '' stdSimplexBoundary 2),
    coneSet y J', segment ℝ y (η' 0) ∪ segment ℝ y (η' 1), ∅]
  let Z : Fin 5 → Set E := ![C, frontier C, B, B ∩ frontier C, A]
  let Z' : Fin 5 → Set F := ![C', frontier C', B', B' ∩ frontier C', A']
  have hPsub : ∀ i, P i ⊆ coneSet x S.space := by
    intro i
    fin_cases i <;> dsimp [P]
    · exact coneSet_mono x hDS
    · exact coneSet_mono x (((image_mono (fun _ hz => by exact hz.1)).trans hr.image_eq.subset).trans hDS)
    · exact coneSet_mono x (hJD.trans hDS)
    · exact union_subset
        (segment_subset_coneSet_of_mem x (hDS (hJD (hη.bijOn.mapsTo (by norm_num)))))
        (segment_subset_coneSet_of_mem x (hDS (hJD (hη.bijOn.mapsTo (by norm_num)))))
    · exact empty_subset _
  have hmap : ∀ i, f '' P i = Q i := by
    intro i
    fin_cases i
    · exact hfC
    · exact hfF
    · exact hfB
    · exact (image_union _ _ _).trans (congrArg₂ (· ∪ ·) hfβ₀ hfβ₁)
    · exact image_empty f
  have hsource : ∀ i, ∀ᶠ z in 𝓝 x, z ∈ P i ↔ z ∈ Z i := by
    intro i
    fin_cases i
    · exact hCgerm
    · exact hFgerm
    · exact hBgerm
    · exact hβgerm
    · filter_upwards [hAgerm] with z hz
      exact ⟨fun hz => hz.elim, fun hA => (hz hA).elim⟩
  have htarget : ∀ i, ∀ᶠ z in 𝓝 y, z ∈ Q i ↔ z ∈ Z' i := by
    intro i
    fin_cases i
    · exact hCgerm'
    · exact hFgerm'
    · exact hBgerm'
    · exact hβgerm'
    · filter_upwards [hAgerm'] with z hz
      exact ⟨fun hz => hz.elim, fun hA => (hz hA).elim⟩
  obtain ⟨U, V, hU, hV, hxU, hyV, _, _, hfUV, hflags⟩ :=
    hf.exists_open_restriction_of_finite_germs (hdim.trans hdim'.symm) hSnhds hfx
      hPsub hmap hsource htarget
  exact ⟨U, V, f, hU, hV, hxU, hyV, hfUV, hfx,
    hflags 0, hflags 1, hflags 2, hflags 3, hflags 4⟩
end

end DifferentialGeometry.Topology.PiecewiseLinear
