/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronIn
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPolyhedralPieceTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralGraph
public import DifferentialGeometry.Topology.PiecewiseLinear.ArcDerivedNeighborhood

@[expose] public section

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.space_subset_interior_of_faces_notMem_boundary
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hn : Module.finrank ℝ E = 3)
    (hLK : L.faces ⊆ K.faces)
    (hL : ∀ s ∈ L.faces, s ∉ (boundaryComplex 3 K).faces) :
    L.space ⊆ interior K.space := by
  have hfront : frontier K.space = (boundaryComplex 3 K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (n := 2) hn K hK
  intro x hx
  have hxK : x ∈ K.space := space_mono_of_faces_subset hLK hx
  refine (mem_interior_iff_notMem_frontier hxK).mpr ?_
  rw [hfront]
  intro hxB
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex L hx
  exact notMem_space_of_notMem_faces (boundaryComplex_faces_subset 3 K)
    (hLK hs) (hL s hs) hxs hxB

open Classical in
theorem IsCombinatorialManifoldWithBoundary.space_subset_interior_derivedNeighborhood
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hn : Module.finrank ℝ E = 3)
    (hLK : L.faces ⊆ K.faces)
    (hL : ∀ s ∈ L.faces, s ∉ (boundaryComplex 3 K).faces) :
    L.space ⊆ interior (PiecewiseLinear.derivedNeighborhood K L).space := by
  intro x hx
  have hxint : x ∈ interior K.space :=
    hK.space_subset_interior_of_faces_notMem_boundary hn hLK hL hx
  have hnhds : (PiecewiseLinear.derivedNeighborhood K L).space ∈ nhdsWithin x K.space :=
    derivedNeighborhood_mem_nhdsWithin hLK hx
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hxint)] at hnhds
  exact mem_interior_iff_mem_nhds.mpr hnhds

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLBall_arcNeighborhood
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hn : Module.finrank ℝ E = 3)
    {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    (hinterior : ∀ j ≤ 2 * n, arcChainFace v j ∉ (boundaryComplex 3 K).faces) :
    ∃ Ab : Geometry.SimplicialComplex ℝ E,
      Ab.faces.Finite ∧ IsPLBall 3 Ab.space ∧
      (arcComplexIn K v n).space ⊆ interior Ab.space ∧
      Ab.space ⊆ K.space ∧
      Ab.space ∈ nhdsSetWithin (arcComplexIn K v n).space K.space := by
  let Ab := PiecewiseLinear.derivedNeighborhood K (arcComplexIn K v n)
  have hfin : Ab.faces.Finite := by
    simpa only [Ab] using PiecewiseLinear.derivedNeighborhood_faces_finite K (arcComplexIn K v n)
  have hball : IsPLBall 3 Ab.space := by
    simpa only [Ab] using hK.isPLBall_derivedNeighborhood_arcComplexIn hvert hedge hinj
  have hsub : (arcComplexIn K v n).space ⊆ interior Ab.space := by
    simpa only [Ab] using
      hK.space_subset_interior_derivedNeighborhood hn
        (arcComplexIn_faces_subset K v n) (by
          rintro s ⟨-, j, hj, rfl⟩
          exact hinterior j hj)
  have hsubK : Ab.space ⊆ K.space := by
    simpa only [Ab] using derivedNeighborhood_space_subset K (arcComplexIn K v n)
  refine ⟨Ab, hfin, hball, hsub, hsubK, ?_⟩
  exact Filter.mem_inf_of_inter (subset_interior_iff_mem_nhdsSet.mp hsub)
    (Filter.mem_principal_self K.space) inter_subset_left

end DifferentialGeometry.Topology.PiecewiseLinear

open Set Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem arcComplexIn_space_subset_interior_of_interior_faces [FiniteDimensional ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hn : Module.finrank ℝ E = 3) (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {n : ℕ} {v : ℕ → E}
    (hinterior : ∀ j ≤ 2 * n, arcChainFace v j ∉ (boundaryComplex 3 K).faces) :
    (arcComplexIn K v n).space ⊆ interior K.space := by
  exact hK.space_subset_interior_of_faces_notMem_boundary hn
    (arcComplexIn_faces_subset K v n) (by
      rintro s ⟨-, j, hj, rfl⟩
      exact hinterior j hj)

open Classical in
theorem arcComplexIn_space_subset_interior_derivedNeighborhood_of_interior_faces
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hn : Module.finrank ℝ E = 3) (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {n : ℕ} {v : ℕ → E}
    (hinterior : ∀ j ≤ 2 * n, arcChainFace v j ∉ (boundaryComplex 3 K).faces) :
    (arcComplexIn K v n).space ⊆
      interior (PiecewiseLinear.derivedNeighborhood K (arcComplexIn K v n)).space := by
  exact hK.space_subset_interior_derivedNeighborhood hn
    (arcComplexIn_faces_subset K v n) (by
      rintro s ⟨-, j, hj, rfl⟩
      exact hinterior j hj)

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLBall_neighborhood_arcComplexIn
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hn : Module.finrank ℝ E = 3)
    {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    (hinterior : ∀ j ≤ 2 * n, arcChainFace v j ∉ (boundaryComplex 3 K).faces) :
    ∃ C : Set E, IsPLBall 3 C ∧ (arcComplexIn K v n).space ⊆ interior C ∧ C ⊆ K.space := by
  obtain ⟨Ab, -, hball, hsub, hsubK, -⟩ :=
    hK.exists_isPLBall_arcNeighborhood hn hvert hedge hinj hinterior
  exact ⟨Ab.space, hball, hsub, hsubK⟩

open Classical in
theorem exists_isLocallyFiniteRegularNeighborhoodOf_nonempty_arc :
    ∃ (N K U : Set (EuclideanSpace ℝ (Fin 3))),
      N.Nonempty ∧ K.Nonempty ∧ U.Nonempty ∧
        IsLocallyFiniteRegularNeighborhoodOf (n := 3) N K U := by
  let E := EuclideanSpace ℝ (Fin 3)
  obtain ⟨A, v, hAfin, hA, hvert, hedge, hinj, hinterior⟩ :=
    exists_simplicialArc_one_with_all_faces_interior (E := E)
      (by simp only [E, finrank_euclideanSpace, Fintype.card_fin])
  let _ : Finite A.faces := hAfin.to_subtype
  let e := chartAt E (0 : E)
  have he : e ∈ atlas E E := chart_mem_atlas _ _
  have hAe : A.space ⊆ e.target := by
    simp only [e, chartAt_self_eq, OpenPartialHomeomorph.refl_target, subset_univ]
  let Q := chartPieceOfComplex e he A hAe
  let P : PLPiece 3 E (e.symm '' A.space) := ⟨3, Q⟩
  let _ : Finite P.piece.complex.faces := P.piece.finite_faces.to_subtype
  have hcomplex : P.piece.complex = A := rfl
  have hmap : P.piece.map = id := by
    simp only [P, Q, chartPieceOfComplex, e, chartAt_self_eq,
      OpenPartialHomeomorph.refl_symm]
    rfl
  let _ : DecidableEq E := Classical.decEq E
  let G := arcComplexIn A v 1
  have hGA : G.faces ⊆ A.faces := arcComplexIn_faces_subset A v 1
  have hGP : G.faces ⊆ P.piece.complex.faces := by
    simpa only [hcomplex] using hGA
  have hcard : ∀ s ∈ G.faces, s.card ≤ 2 := by
    rintro s ⟨-, j, -, rfl⟩
    exact arcChainFace_card_le_two v j
  have hP : IsCombinatorialManifoldWithBoundary 3 P.piece.complex := by
    simpa only [hcomplex] using hA
  have hD : IsCombinatorialManifoldWithBoundary 3
      (derivedNeighborhood P.piece.complex G) := by
    simpa only [Nat.reduceAdd] using hP.derivedNeighborhood G
  have hinner : G.space ⊆ interior (derivedNeighborhood P.piece.complex G).space := by
    simpa only [G, hcomplex] using
      (arcComplexIn_space_subset_interior_derivedNeighborhood_of_interior_faces
        (K := A) (n := 1) (v := v)
          (by simp only [E, finrank_euclideanSpace, Fintype.card_fin]) hA hinterior)
  have hnhds : P.piece.map '' (derivedNeighborhood P.piece.complex G).space ∈
      nhdsSet (P.piece.map '' G.space) := by
    rw [hmap, image_id, image_id]
    exact subset_interior_iff_mem_nhdsSet.mp hinner
  have hvface : arcChainFace v 0 ∈ G.faces := by
    exact arcChainFace_mem_arcComplexIn_faces hvert hedge (by omega)
  have hvG : v 0 ∈ G.space := by
    apply G.subset_space hvface
    simp [arcChainFace]
  have hvD : v 0 ∈ (derivedNeighborhood P.piece.complex G).space :=
    interior_subset (hinner hvG)
  have hvA : v 0 ∈ A.space := space_mono_of_faces_subset hGA hvG
  have hregular := PLPiece.isLocallyFiniteRegularNeighborhoodOf_derivedNeighborhood
    (n := 3) (X := E) (U := e.symm '' A.space) (P := P) (G := G)
      hGP hcard hP hD hnhds
  refine ⟨P.piece.map '' (derivedNeighborhood P.piece.complex G).space,
    P.piece.map '' G.space, e.symm '' A.space,
    ⟨P.piece.map (v 0), ⟨v 0, hvD, rfl⟩⟩,
    ⟨P.piece.map (v 0), ⟨v 0, hvG, rfl⟩⟩, ?_, hregular⟩
  · exact ⟨P.piece.map (v 0), P.piece.bijOn.mapsTo hvA⟩

end DifferentialGeometry.Topology.PiecewiseLinear
