/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.BicollarNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.Bicollar
import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.MobiusEmbedding
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexBallGluing
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexNhdsWithin

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem exists_connectedComponentComplex_space_eq_of_closed_partition
    (K : Geometry.SimplicialComplex ℝ E) {S T : Set E}
    (hS : IsClosed S) (hT : IsClosed T) (hconn : IsConnected S)
    (hdis : Disjoint S T) (hcover : K.space = S ∪ T) :
    ∃ c : ConnectedComponents K.space, (connectedComponentComplex K c).space = S := by
  obtain ⟨x, hx⟩ := hconn.nonempty
  have hxK : x ∈ K.space := hcover.symm.subset (Or.inl hx)
  refine ⟨ConnectedComponents.mk (⟨x, hxK⟩ : K.space), ?_⟩
  rw [connectedComponentComplex_mk, restrict_connectedComponentIn_space]
  change connectedComponentIn K.space x = S
  rw [hcover]
  have hsdiff : S \ T = S := sdiff_eq_left.mpr hdis
  have h := connectedComponentIn_sdiff_inter_eq_sdiff hS hT
    (hsdiff.symm ▸ hconn.isPreconnected) ⟨hx, disjoint_left.mp hdis hx⟩
  simpa only [hdis.inter_eq, sdiff_empty, hsdiff] using h

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_manifold_pair_of_separating_surface
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hconnK : IsPreconnected K.space) (hconnL : IsConnected L.space)
    (hsep : ¬ IsPreconnected (K.space \ L.space)) :
    ∃ (A B : Geometry.SimplicialComplex ℝ E) (hAfin : A.faces.Finite) (hBfin : B.faces.Finite),
      letI := hAfin.to_subtype
      letI := hBfin.to_subtype
      IsCombinatorialManifoldWithBoundary 3 A ∧ IsCombinatorialManifoldWithBoundary 3 B ∧
      IsConnected A.space ∧ IsConnected B.space ∧
      A.space ∪ B.space = K.space ∧ A.space ∩ B.space = L.space ∧
      (boundaryComplex 3 A).space = L.space ∪ (A.space ∩ (boundaryComplex 3 K).space) ∧
      (boundaryComplex 3 B).space = L.space ∪ (B.space ∩ (boundaryComplex 3 K).space) ∧
      (∃ c : ConnectedComponents (boundaryComplex 3 A).space,
        (PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 A) c).space = L.space) ∧
      (∃ c : ConnectedComponents (boundaryComplex 3 B).space,
        (PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 B) c).space = L.space) := by
  obtain ⟨a, ha, b, hb, hdis, _, hcover, hmeet⟩ :=
    hK.exists_connectedComponentIn_pair_sdiff_of_separating_surface
      hL hLK hB hconnK hconnL hsep
  obtain ⟨A, hAfin, hAspace⟩ :=
    (isPolyhedron_closure_connectedComponentIn_sdiff_of_subset K L hLK a).exists_simplicialComplex
  obtain ⟨B, hBfin, hBspace⟩ :=
    (isPolyhedron_closure_connectedComponentIn_sdiff_of_subset K L hLK b).exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hmeet' : closure (connectedComponentIn (K.space \ L.space) b) ∩
      closure (connectedComponentIn (K.space \ L.space) a) = L.space := by rwa [inter_comm]
  have hA := isCombinatorialManifoldWithBoundary_of_space_eq_closure_connectedComponentIn_sdiff
    hK hL hLK hB hdis hmeet A hAspace
  have hBman := isCombinatorialManifoldWithBoundary_of_space_eq_closure_connectedComponentIn_sdiff
    hK hL hLK hB hdis.symm hmeet' B hBspace
  have hAbd := boundaryComplex_space_of_space_eq_closure_connectedComponentIn_sdiff
    hK hL hLK hB hdis hmeet A hAspace
  have hBbd := boundaryComplex_space_of_space_eq_closure_connectedComponentIn_sdiff
    hK hL hLK hB hdis.symm hmeet' B hBspace
  refine ⟨A, B, hAfin, hBfin, hA, hBman, ?_, ?_, ?_, ?_, hAbd, hBbd, ?_, ?_⟩
  · rw [hAspace]
    exact (isConnected_connectedComponentIn_iff.mpr ha).closure
  · rw [hBspace]
    exact (isConnected_connectedComponentIn_iff.mpr hb).closure
  · rwa [hAspace, hBspace]
  · rwa [hAspace, hBspace]
  · exact exists_connectedComponentComplex_space_eq_of_closed_partition (boundaryComplex 3 A)
      (isPolyhedron_space L).isClosed
      ((isPolyhedron_space A).isClosed.inter (isPolyhedron_space (boundaryComplex 3 K)).isClosed)
      hconnL (hB.mono_right inter_subset_right) hAbd
  · exact exists_connectedComponentComplex_space_eq_of_closed_partition (boundaryComplex 3 B)
      (isPolyhedron_space L).isClosed
      ((isPolyhedron_space B).isClosed.inter (isPolyhedron_space (boundaryComplex 3 K)).isClosed)
      hconnL (hB.mono_right inter_subset_right) hBbd

open Classical in
theorem IsCombinatorialManifold.not_isPreconnected_sdiff_of_subset_interior
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hdim : Module.finrank ℝ E = 3)
    (hconn : IsConnected L.space) {S : Set E} (hLS : L.space ⊆ interior S) :
    ¬ IsPreconnected (S \ L.space) := by
  obtain ⟨a, _, b, _, hdis, hcover, _, hmeet, _, _⟩ :=
    hL.exists_connectedComponentIn_pair_compl L hdim hconn
  let A := connectedComponentIn L.spaceᶜ a
  let B := connectedComponentIn L.spaceᶜ b
  have hA : IsOpen A := (isPolyhedron_space L).isClosed.isOpen_compl.connectedComponentIn
  have hB : IsOpen B := (isPolyhedron_space L).isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨x, hx⟩ := hconn.nonempty
  have hxS : S ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (hLS hx)
  have hxAB := hmeet.symm.subset hx
  obtain ⟨p, hpS, hpA⟩ := (mem_closure_iff_nhds.mp hxAB.1) S hxS
  obtain ⟨q, hqS, hqB⟩ := (mem_closure_iff_nhds.mp hxAB.2) S hxS
  intro hpre
  obtain ⟨z, _, hzA, hzB⟩ := hpre A B hA hB
    (fun z hz => hcover.symm.subset hz.2)
    ⟨p, ⟨hpS, connectedComponentIn_subset L.spaceᶜ a hpA⟩, hpA⟩
    ⟨q, ⟨hqS, connectedComponentIn_subset L.spaceᶜ b hqB⟩, hqB⟩
  exact disjoint_left.mp hdis hzA hzB

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_manifold_pair_of_surface_interior
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hdim : Module.finrank ℝ E = 3)
    (hLK : L.space ⊆ K.space \ (boundaryComplex 3 K).space)
    (hconnK : IsPreconnected K.space) (hconnL : IsConnected L.space) :
    ∃ (A B : Geometry.SimplicialComplex ℝ E) (hAfin : A.faces.Finite) (hBfin : B.faces.Finite),
      letI := hAfin.to_subtype
      letI := hBfin.to_subtype
      IsCombinatorialManifoldWithBoundary 3 A ∧ IsCombinatorialManifoldWithBoundary 3 B ∧
      IsConnected A.space ∧ IsConnected B.space ∧ IsOrientable 3 A ∧ IsOrientable 3 B ∧
      A.space ∪ B.space = K.space ∧ A.space ∩ B.space = L.space ∧
      (boundaryComplex 3 A).space = L.space ∪ (A.space ∩ (boundaryComplex 3 K).space) ∧
      (boundaryComplex 3 B).space = L.space ∪ (B.space ∩ (boundaryComplex 3 K).space) ∧
      (∃ c : ConnectedComponents (boundaryComplex 3 A).space,
        (PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 A) c).space = L.space) ∧
      (∃ c : ConnectedComponents (boundaryComplex 3 B).space,
        (PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 B) c).space = L.space) := by
  have hLint : L.space ⊆ interior K.space := by
    intro x hx
    have h := hLK hx
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK] at h
    exact not_not.mp (fun hn => h.2 ⟨subset_closure h.1, hn⟩)
  have hsep := hL.not_isPreconnected_sdiff_of_subset_interior L hdim hconnL hLint
  obtain ⟨A, B, hAfin, hBfin, hA, hB, hAc, hBc, hcover, hmeet, hAbd, hBbd, hcA, hcB⟩ :=
    hK.exists_manifold_pair_of_separating_surface hL (hLK.trans sdiff_subset)
      (disjoint_left.mpr (fun _ hx hy => (hLK hx).2 hy)) hconnK hconnL hsep
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  obtain ⟨T, _, hTcard, hKT⟩ := exists_affineIndependent_openSimplex_superset 3 hdim
    (isPolyhedron_space K).isCompact.isBounded
  have hsub : K.space ⊆ convexHull ℝ (T : Set E) := hKT.trans (openSimplex_subset_convexHull T)
  have hAo := isOrientable_of_space_subset_convexHull A hA T hTcard
    ((subset_union_left.trans hcover.subset).trans hsub)
  have hBo := isOrientable_of_space_subset_convexHull B hB T hTcard
    ((subset_union_right.trans hcover.subset).trans hsub)
  exact ⟨A, B, hAfin, hBfin, hA, hB, hAc, hBc, hAo, hBo,
    hcover, hmeet, hAbd, hBbd, hcA, hcB⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_twoSidedCollar_of_interior_surface
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hBd : Disjoint L.space (boundaryComplex 3 K).space)
    (htwo : IsTwoSided (((↑) : K.space → E) ⁻¹' L.space))
    {U : Set E} (hU : U ∈ 𝓝ˢ[K.space] L.space) :
    ∃ c : ThreeManifold.TwoSidedCollar (Set.inclusion hLK),
      range (((↑) : K.space → E) ∘ c.toFun) ⊆ U := by
  let _ : CompactSpace L.space := isCompact_iff_compactSpace.mp (isPolyhedron_space L).isCompact
  obtain ⟨W, ρ, _, hWK, hWU, hWnhds, hρ, hzero⟩ := hK.exists_bicollar hL hLK hBd htwo hU
  have hWK' : W ⊆ K.space := hWK.trans sdiff_subset
  let q : L.space × Icc (-1 : ℝ) 1 ≃ₜ W :=
    (Homeomorph.Set.prod L.space (Icc (-1 : ℝ) 1)).symm.trans hρ.homeomorph
  let k : L.space × Icc (-1 : ℝ) 1 → K.space := Set.inclusion hWK' ∘ q
  have hk : _root_.Topology.IsEmbedding k :=
    (_root_.Topology.IsEmbedding.inclusion hWK').comp q.isEmbedding
  have hkzero : ∀ s : L.space, k (s, ⟨0, by norm_num⟩) = Set.inclusion hLK s := by
    intro s
    exact Subtype.ext (hzero s.val s.property)
  have hkrange : range k = ((↑) : K.space → E) ⁻¹' W := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (q z).property
    · intro hy
      obtain ⟨z, hz⟩ := q.surjective ⟨y.val, hy⟩
      refine ⟨z, ?_⟩
      apply Subtype.ext
      change (q z).val = y.val
      exact congrArg Subtype.val hz
  have herange : range (Set.inclusion hLK) = ((↑) : K.space → E) ⁻¹' L.space := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property
    · intro hy
      exact ⟨⟨y.val, hy⟩, rfl⟩
  have hknhds : range k ∈ 𝓝ˢ (range (Set.inclusion hLK)) := by
    rw [hkrange, herange]
    apply mem_nhdsSet_subtype_iff_nhdsSetWithin.mpr
    simpa only [Subtype.image_preimage_coe, inter_eq_right.mpr hWK',
      inter_eq_right.mpr hLK] using hWnhds
  obtain ⟨c, hc⟩ := exists_twoSidedCollar_of_closedInterval zero_lt_one k hk hkzero hknhds
  refine ⟨c, ?_⟩
  rintro y ⟨z, rfl⟩
  exact hWU (hkrange.subset (hc ⟨z, rfl⟩))

section
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem subset_or_disjoint_of_closed_mem_nhdsWithin {K L R S : Set E} (hRc : IsClosed R)
    (hopen : ∀ x ∈ R \ L, R ∈ 𝓝[K] x)
    (hS : IsPreconnected S) (hSK : S ⊆ K) (hSL : Disjoint S L) :
    S ⊆ R ∨ Disjoint S R := by
  classical
  choose O hO hxO hOR using fun x : ↥(R \ L) => mem_nhdsWithin.mp (hopen x.1 x.2)
  let v : Set E := ⋃ x : ↥(R \ L), O x
  have hv : IsOpen v := isOpen_iUnion hO
  by_cases hmeet : (S ∩ R).Nonempty
  · left
    by_contra hnot
    obtain ⟨z, hzS, hzR⟩ := not_subset.mp hnot
    obtain ⟨w, hwS, hwR⟩ := hmeet
    obtain ⟨y, hy, hyv, hyR⟩ := hS v Rᶜ hv hRc.isOpen_compl
      (fun s hs => by
        by_cases h : s ∈ R
        · exact Or.inl (mem_iUnion.mpr ⟨⟨s, h, fun hl => disjoint_left.mp hSL hs hl⟩,
            hxO _⟩)
        · exact Or.inr h)
      ⟨w, hwS, mem_iUnion.mpr ⟨⟨w, hwR, fun hl => disjoint_left.mp hSL hwS hl⟩, hxO _⟩⟩
      ⟨z, hzS, hzR⟩
    obtain ⟨⟨x, hx⟩, hyx⟩ := mem_iUnion.mp hyv
    exact hyR (hOR ⟨x, hx⟩ ⟨hyx, hSK hy⟩)
  · right
    exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hmeet)

end

open Classical in
theorem exists_isPLBall_pair_of_oneSided
    {K L R : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hRK : R.space ⊆ K.space)
    (hopen : ∀ x ∈ R.space \ L.space, R.space ∈ 𝓝[K.space] x)
    (hdense : ∀ p ∈ L.space ∩ R.space, p ∈ closure (R.space \ L.space))
    (hone : ∀ p ∈ L.space ∩ R.space, p ∈ closure (K.space \ R.space))
    {p : E} (hp : p ∈ L.space ∩ R.space) :
    ∃ C D : Set E, IsPLBall 3 C ∧ IsPLBall 3 D ∧ C ⊆ R.space ∧ C ∈ 𝓝[R.space] p ∧
      D ⊆ K.space ∧ p ∈ C ∩ D ∧ IsPLBall 2 (C ∩ D) ∧
      ∃ N ∈ 𝓝[K.space] p, L.space ∩ N ⊆ C := by
  have hRc : IsClosed R.space := (isPolyhedron_space R).isClosed
  obtain ⟨W, -, hW, hWnhds, htrace, x, -, y, -, -, hcover, hX, hY, hclcover, hclmeet⟩ :=
    hK.exists_isPLBall_neighborhood_pair_sdiff hL hLK hp.1
      (fun hpB => disjoint_left.mp hB hp.1 hpB) Filter.univ_mem
  have hWK : W ⊆ K.space := hW.trans inter_subset_left
  set X := connectedComponentIn (W \ L.space) x with hXdef
  set Y := connectedComponentIn (W \ L.space) y with hYdef
  have hXs : X ⊆ W \ L.space := connectedComponentIn_subset _ _
  have hYs : Y ⊆ W \ L.space := connectedComponentIn_subset _ _
  have hXdis : Disjoint X L.space := disjoint_left.mpr fun z hz hzL => (hXs hz).2 hzL
  have hYdis : Disjoint Y L.space := disjoint_left.mpr fun z hz hzL => (hYs hz).2 hzL
  have hXc : IsPreconnected X := isPreconnected_connectedComponentIn
  have hYc : IsPreconnected Y := isPreconnected_connectedComponentIn
  have hX2 := DifferentialGeometry.Topology.PiecewiseLinear.subset_or_disjoint_of_closed_mem_nhdsWithin hRc hopen hXc
    ((hXs.trans sdiff_subset).trans hWK) hXdis
  have hY2 := DifferentialGeometry.Topology.PiecewiseLinear.subset_or_disjoint_of_closed_mem_nhdsWithin hRc hopen hYc
    ((hYs.trans sdiff_subset).trans hWK) hYdis
  have hpL := hp.1
  have hpR := hp.2
  have hpX := hclmeet.symm.subset ⟨mem_of_mem_nhdsWithin (hLK hpL) hWnhds, hpL⟩
  have hnear : ∀ {z : E}, z ∈ W → z ∈ K.space → z ∉ L.space → z ∈ X ∪ Y := fun hz hzK hzL =>
    hcover.symm.subset ⟨hz, hzL⟩
  obtain ⟨O, hO, hpO, hOW⟩ := mem_nhdsWithin.mp hWnhds
  have hdn : ∃ q ∈ O, q ∈ R.space \ L.space := by
    obtain ⟨q, hqO, hqR⟩ := mem_closure_iff.mp (hdense p hp) O hO hpO
    exact ⟨q, hqO, hqR⟩
  have hon : ∃ q ∈ O, q ∈ K.space \ R.space := by
    obtain ⟨q, hqO, hqR⟩ := mem_closure_iff.mp (hone p hp) O hO hpO
    exact ⟨q, hqO, hqR⟩
  obtain ⟨q, hqO, hqR, hqL⟩ := hdn
  obtain ⟨q', hq'O, hq'K, hq'R⟩ := hon
  have hqXY := hnear (hOW ⟨hqO, hRK hqR⟩) (hRK hqR) hqL
  have hKc : IsClosed K.space := (isPolyhedron_space K).isClosed
  have hpW : p ∈ W := mem_of_mem_nhdsWithin (hLK hpL) hWnhds
  have hcl : closure X ∩ closure Y = W ∩ L.space := hclmeet
  have hcov : X ∪ Y = W \ L.space := hcover
  have hWR : W ∈ 𝓝[R.space] p := nhdsWithin_mono p hRK hWnhds
  have finish : ∀ (P Q : Set E), P ∪ Q = W \ L.space → closure P ∩ closure Q = W ∩ L.space →
      Q ⊆ K.space → P ⊆ R.space → Disjoint Q R.space → IsPLBall 3 (closure P) →
      IsPLBall 3 (closure Q) →
      ∃ C D : Set E, IsPLBall 3 C ∧ IsPLBall 3 D ∧ C ⊆ R.space ∧ C ∈ 𝓝[R.space] p ∧
        D ⊆ K.space ∧ p ∈ C ∩ D ∧ IsPLBall 2 (C ∩ D) ∧
          ∃ N ∈ 𝓝[K.space] p, L.space ∩ N ⊆ C := by
    intro P Q hPQ hPQcl hQK hPR hQR hPb hQb
    refine ⟨closure P, closure Q, hPb, hQb, closure_minimal hPR hRc, ?_,
      closure_minimal hQK hKc, hPQcl.symm ▸ ⟨hpW, hpL⟩, hPQcl.symm ▸ htrace,
      W, hWnhds, fun z hz => (hPQcl.symm.subset ⟨hz.2, hz.1⟩).1⟩
    apply Filter.mem_of_superset (Filter.inter_mem hWR self_mem_nhdsWithin)
    rintro z ⟨hzW, hzR⟩
    by_cases hzL : z ∈ L.space
    · exact (hPQcl.symm.subset ⟨hzW, hzL⟩).1
    · rcases hPQ.symm.subset ⟨hzW, hzL⟩ with hzP | hzQ
      · exact subset_closure hzP
      · exact (disjoint_left.mp hQR hzQ hzR).elim
  have hXK : X ⊆ K.space := (hXs.trans sdiff_subset).trans hWK
  have hYK : Y ⊆ K.space := (hYs.trans sdiff_subset).trans hWK
  by_cases hXR : X ⊆ R.space
  · have hYR : Disjoint Y R.space := by
      refine hY2.resolve_left fun hYR => ?_
      have hq'W : q' ∈ W := hOW ⟨hq'O, hq'K⟩
      by_cases hq'L : q' ∈ L.space
      · exact hq'R (closure_minimal hXR hRc (hcl.symm.subset ⟨hq'W, hq'L⟩).1)
      · rcases hcov.symm.subset ⟨hq'W, hq'L⟩ with h | h
        · exact hq'R (hXR h)
        · exact hq'R (hYR h)
    exact finish X Y hcov hcl hYK hXR hYR hX hY
  · have hXd : Disjoint X R.space := hX2.resolve_left hXR
    have hYR : Y ⊆ R.space := by
      rcases hqXY with h | h
      · exact (disjoint_left.mp hXd h hqR).elim
      · exact (hY2.resolve_right (fun hd => disjoint_left.mp hd h hqR))
    exact finish Y X (by rw [union_comm]; exact hcov) (by rw [inter_comm]; exact hcl)
      hXK hYR hXd hY hX

open Classical in
theorem isCombinatorialManifoldWithBoundary_of_oneSided
    {K L R : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hRK : R.space ⊆ K.space)
    (hopen : ∀ x ∈ R.space \ L.space, R.space ∈ 𝓝[K.space] x)
    (hdense : ∀ p ∈ L.space ∩ R.space, p ∈ closure (R.space \ L.space))
    (hone : ∀ p ∈ L.space ∩ R.space, p ∈ closure (K.space \ R.space)) :
    IsCombinatorialManifoldWithBoundary 3 R ∧
      (boundaryComplex 3 R).space = (L.space ∩ R.space) ∪ (R.space ∩ (boundaryComplex 3 K).space) := by
  have hman : IsCombinatorialManifoldWithBoundary 3 R := by
    apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods R
    intro p hp
    by_cases hpL : p ∈ L.space
    · obtain ⟨C, D, hC, -, hsub, hnhds, -, -, -, -⟩ :=
        exists_isPLBall_pair_of_oneSided hK hL hLK hB hRK hopen hdense hone ⟨hpL, hp⟩
      exact ⟨C, hC, hsub, hnhds⟩
    · obtain ⟨C, hC, hsub, hnhds⟩ :=
        hK.exists_isPLBall_subset_of_mem_nhdsWithin (hRK hp) (hopen p ⟨hp, hpL⟩)
      exact ⟨C, hC, hsub.trans inter_subset_right, nhdsWithin_mono p hRK hnhds⟩
  refine ⟨hman, ?_⟩
  apply Subset.antisymm
  · intro p hp
    have hpR := boundaryComplex_space_subset 3 R hp
    by_cases hpL : p ∈ L.space
    · exact Or.inl ⟨hpL, hpR⟩
    · exact Or.inr ⟨hpR, (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin
        K R hK hman hRK hpR (hopen p ⟨hpR, hpL⟩)).mp hp⟩
  · rintro p (⟨hpL, hpR⟩ | ⟨hpR, hpB⟩)
    · obtain ⟨C, D, hC, hD, hsub, hnhds, hDK, hpI, hI, -⟩ :=
        exists_isPLBall_pair_of_oneSided hK hL hLK hB hRK hopen hdense hone ⟨hpL, hpR⟩
      obtain ⟨Q, hQfin, hQC⟩ := hC.isPolyhedron.exists_simplicialComplex
      let _ : Finite Q.faces := hQfin.to_subtype
      have hQ : IsPLBall 3 Q.space := hQC.symm ▸ hC
      have hQR : Q.space ⊆ R.space := by rwa [hQC]
      have hQnhds : Q.space ∈ 𝓝[R.space] p := by rwa [hQC]
      have hpQ : p ∈ Q.space := hQC.symm.subset hpI.1
      have hpB : p ∈ (boundaryComplex 3 Q).space :=
        hK.inter_subset_boundaryComplex_of_isPLBall Q hQ (hQR.trans hRK) hD hDK
          (by rwa [hQC]) ⟨hpQ, hpI.2⟩
      exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin R Q hman
        hQ.isCombinatorialManifoldWithBoundary hQR hpQ hQnhds).mp hpB
    · exact inter_boundaryComplex_space_subset_of_subset K R hK hman hRK ⟨hpR, hpB⟩

open Classical in
theorem isPolyhedron_of_clopen_sdiff
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hLK : L.space ⊆ K.space) {W : Set E} (hWK : W ⊆ K.space) (hWc : IsClosed W)
    (hopen : ∀ x ∈ W \ L.space, W ∈ 𝓝[K.space] x)
    (hdense : ∀ p ∈ L.space ∩ W, p ∈ closure (W \ L.space)) : IsPolyhedron W := by
  obtain ⟨T, hT, hTfin, hTL⟩ := exists_isSubdivision_restrict_isSubdivision K L hLK
  let _ : Finite T.faces := hTfin.to_subtype
  let A := restrict T L.space
  let Z := restrict T W
  let _ : Finite A.faces := (restrict_faces_finite T L.space).to_subtype
  let _ : Finite Z.faces := (restrict_faces_finite T W).to_subtype
  have hA : A.space = L.space := hTL.space_eq
  have hTK : T.space = K.space := hT.space_eq
  have hAT : A.faces ⊆ T.faces := restrict_faces_subset T L.space
  have hZc : IsClosed Z.space := (isPolyhedron_space Z).isClosed
  have hdiff : W \ L.space ⊆ Z.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex T (hTK.symm ▸ hWK hx.1)
    have hsA : s ∉ A.faces := fun h => hx.2 (hA ▸ A.convexHull_subset_space h
      (openSimplex_subset_convexHull s hxs))
    have hopenS : openSimplex s ⊆ K.space \ L.space := fun y hy =>
      ⟨hTK ▸ T.convexHull_subset_space hs (openSimplex_subset_convexHull s hy),
        hA ▸ notMem_space_of_notMem_faces hAT hs hsA hy⟩
    have hSW : openSimplex s ⊆ W := by
      rcases DifferentialGeometry.Topology.PiecewiseLinear.subset_or_disjoint_of_closed_mem_nhdsWithin hWc hopen (convex_openSimplex s).isPreconnected
        (hopenS.trans sdiff_subset) (disjoint_left.mpr fun y hy hyL => (hopenS hy).2 hyL) with h | h
      · exact h
      · exact (disjoint_left.mp h hxs hx.1).elim
    have hsZ : s ∈ Z.faces := ⟨hs, (convexHull_subset_closure_openSimplex
      (T.nonempty_of_mem_faces hs)).trans (closure_minimal hSW hWc)⟩
    exact Z.convexHull_subset_space hsZ (openSimplex_subset_convexHull s hxs)
  have hWZ : W ⊆ Z.space := by
    intro x hx
    by_cases hxL : x ∈ L.space
    · exact closure_minimal hdiff hZc (hdense x ⟨hxL, hx⟩)
    · exact hdiff ⟨hx, hxL⟩
  have : Z.space = W := Subset.antisymm (restrict_space_subset T W) hWZ
  exact this ▸ isPolyhedron_space Z

open Classical in
theorem exists_cutManifold
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    {W : Set E} (hWK : W ⊆ K.space) (hWc : IsClosed W)
    (hopen : ∀ x ∈ W \ L.space, W ∈ 𝓝[K.space] x)
    (hdense : ∀ p ∈ L.space ∩ W, p ∈ closure (W \ L.space))
    (hone : ∀ p ∈ L.space ∩ W, p ∈ closure (K.space \ W)) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hfin : R.faces.Finite),
      letI := hfin.to_subtype
      R.space = W ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      (boundaryComplex 3 R).space = (L.space ∩ W) ∪ (W ∩ (boundaryComplex 3 K).space) ∧
      (IsOrientable 3 K → IsOrientable 3 R) := by
  obtain ⟨R, hRfin, hR⟩ := (DifferentialGeometry.Topology.PiecewiseLinear.isPolyhedron_of_clopen_sdiff hLK hWK hWc hopen hdense).exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  subst hR
  obtain ⟨hman, hbd⟩ := DifferentialGeometry.Topology.PiecewiseLinear.isCombinatorialManifoldWithBoundary_of_oneSided hK hL hLK hB hWK
    hopen hdense hone
  exact ⟨R, hRfin, rfl, hman, hbd, fun h => IsOrientable.of_space_subset K R hWK hK hman h⟩

end DifferentialGeometry.Topology.PiecewiseLinear
