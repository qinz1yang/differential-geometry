import DifferentialGeometry.Topology.PiecewiseLinear.ArcDerivedNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary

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
