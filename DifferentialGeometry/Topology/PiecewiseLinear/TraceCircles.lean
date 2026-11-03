module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

namespace TraceCircles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def traceCircles (L T : Set E) : Set (Set E) :=
  {G | ∃ x ∈ L ∩ T, G = connectedComponentIn (L ∩ T) x ∧ IsPLSphere 1 G}

private theorem isCompact_of_isPLSphere_one {G : Set E} (hG : IsPLSphere 1 G) :
    IsCompact G := by
  obtain ⟨f, hf⟩ := hG
  rw [← hf.image_eq]
  refine (show IsCompact (stdSimplexBoundary 2) from ?_).image_of_continuousOn
    hf.isPiecewiseAffineOn.continuousOn
  have hclosed : IsClosed (⋃ i : Fin 3, {x : Fin 3 → ℝ | x i = 0}) :=
    isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  convert (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).inter_right hclosed using 1
  ext x
  simp [stdSimplexBoundary]

private theorem component_eq_of_finite_circle_union {ι : Type*} [Finite ι]
    {G : ι → Set E} (hG : ∀ i, IsPLSphere 1 (G i))
    (hdis : Pairwise fun i j => Disjoint (G i) (G j)) {i : ι} {x : E}
    (hx : x ∈ G i) : connectedComponentIn (⋃ j, G j) x = G i := by
  classical
  let R : Set E := ⋃ j ∈ {j | j ≠ i}, G j
  have hR : IsClosed R :=
    (Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_of_isPLSphere_one (hG j)).isClosed
  have hGR : Disjoint (G i) R := by
    refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj => ?_
    exact hdis (Ne.symm hj)
  have hcover : (⋃ j, G j) ⊆ G i ∪ R := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_biUnion hji hj)
  have hxU : x ∈ ⋃ j, G j := mem_iUnion.mpr ⟨i, hx⟩
  refine Subset.antisymm ?_
    ((hG i).isConnected.isPreconnected.subset_connectedComponentIn hx (subset_iUnion G i))
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
    (G i) R (isCompact_of_isPLSphere_one (hG i)).isClosed hR
    ((connectedComponentIn_subset _ _).trans hcover)
    (by rw [hGR.inter_eq, inter_empty]) with h | h
  · exact h
  · exact (disjoint_left.mp hGR hx (h (mem_connectedComponentIn hxU))).elim

theorem traceCircles_eq_range_of_finite_circle_union {L T : Set E} {ι : Type*} [Finite ι]
    {G : ι → Set E} (hG : ∀ i, IsPLSphere 1 (G i))
    (hdis : Pairwise fun i j => Disjoint (G i) (G j)) (hcover : L ∩ T = ⋃ i, G i) :
    traceCircles L T = range G := by
  ext C
  constructor
  · rintro ⟨x, hx, hC, -⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover ▸ hx)
    refine ⟨i, ?_⟩
    rw [hC, hcover, component_eq_of_finite_circle_union hG hdis hxi]
  · rintro ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := (hG i).nonempty
    refine ⟨x, hcover.symm ▸ mem_iUnion.mpr ⟨i, hx⟩, ?_, hG i⟩
    rw [hcover, component_eq_of_finite_circle_union hG hdis hx]

end TraceCircles

end DifferentialGeometry.Topology.PiecewiseLinear
