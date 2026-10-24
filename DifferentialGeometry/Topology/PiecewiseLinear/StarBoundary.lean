import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryFacets
import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarCone
import DifferentialGeometry.Topology.PiecewiseLinear.LinkDimension
import DifferentialGeometry.Topology.PiecewiseLinear.StarComplex

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem geometricLink_subset_boundary_star_of_isPLBall
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {v : E} (hv : {v} ∈ K.faces)
    (hlink : IsPLBall n (SimplicialComplex.geometricLink K {v}).space) :
    (SimplicialComplex.geometricLink K {v}).space ⊆
      (boundaryComplex (n + 1) (starComplex K v)).space := by
  classical
  let _ : Finite (starComplex K v).faces := (starComplex_faces_finite K v).to_subtype
  let _ : Finite (SimplicialComplex.geometricLink K {v}).faces :=
    ((Set.toFinite K.faces).subset (SimplicialComplex.geometricLink_le K {v})).to_subtype
  have hball : IsPLBall (n + 1) (starComplex K v).space := by
    rw [starComplex_space K v hv]
    exact hK.isPLBall_closedStar hv
  apply space_mono_of_faces_subset
  intro s hs
  obtain ⟨t, ht, hst, htcard⟩ := exists_face_superset_card_eq_of_isPLBall _ hlink hs
  obtain ⟨htne, hvt, hinst⟩ := (SimplicialComplex.mem_geometricLink_singleton K v t).mp ht
  have htB : t ∈ (boundaryComplex (n + 1) (starComplex K v)).faces := by
    refine (hball.isCombinatorialManifoldWithBoundary.mem_boundaryComplex_iff_unique_coface
      (starComplex K v) htcard).mpr ⟨v, ?_⟩
    ext w
    constructor
    · rintro ⟨hwt, hw⟩
      by_contra hwv
      have hle := hK.card_le K hw.2
      have hvw : v ∉ insert w t := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hwv (mem_singleton_iff.mpr h.symm), hvt⟩
      rw [Finset.card_insert_of_notMem hvw, Finset.card_insert_of_notMem hwt, htcard] at hle
      omega
    · intro hwv
      rw [mem_singleton_iff] at hwv
      subst w
      exact ⟨hvt, hinst, by rwa [Finset.insert_idem]⟩
  exact (boundaryComplex (n + 1) (starComplex K v)).down_closed htB hst
    ((SimplicialComplex.geometricLink K {v}).nonempty_of_mem_faces hs)

end DifferentialGeometry.Topology.PiecewiseLinear
