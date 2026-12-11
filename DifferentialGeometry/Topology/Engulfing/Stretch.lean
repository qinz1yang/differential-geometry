module

public import DifferentialGeometry.Topology.SimplicialComplex.Weights.TwoSubcomplexesStretch

@[expose] public section

namespace DifferentialGeometry.Topology.Engulfing

open Set _root_.Geometry _root_.Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private def stretchWeight (K : SimplicialComplex ℝ E) (C : Set E) (v : E) : ℝ := by
  classical
  exact if v ∈ frontier K.space ∨ v ∈ C then 1 else 0

omit [FiniteDimensional ℝ E] in
private theorem stretchWeight_nonneg (K : SimplicialComplex ℝ E) (C : Set E) (v : E) :
    0 ≤ stretchWeight K C v := by
  classical
  simp only [stretchWeight]
  split_ifs <;> norm_num

omit [FiniteDimensional ℝ E] in
private theorem stretchWeight_boundary (K : SimplicialComplex ℝ E) (C : Set E) {v : E}
    (hv : v ∈ frontier K.space) : stretchWeight K C v = 1 := by
  classical
  simp [stretchWeight, hv]

omit [FiniteDimensional ℝ E] in
private theorem stretchWeight_filters (K : SimplicialComplex ℝ E) (C : Set E)
    [DecidablePred (fun v => v ∈ C)]
    {s : Finset E} (hinside : convexHull ℝ (s : Set E) ⊆ interior K.space) :
    s.filter (fun v => stretchWeight K C v ≠ 0) = s.filter (fun v => v ∈ C) ∧
      s.filter (fun v => stretchWeight K C v = 0) = s.filter (fun v => v ∈ Cᶜ) := by
  classical
  have hn (v : E) (hv : v ∈ s) : v ∉ frontier K.space :=
    (mem_interior_iff_notMem_frontier (interior_subset (hinside (subset_convexHull ℝ _ hv)))).mp
      (hinside (subset_convexHull ℝ _ hv))
  constructor <;> apply Finset.filter_congr <;> intro v hv <;>
    simp [stretchWeight, hn v hv]

omit [FiniteDimensional ℝ E] in
private theorem convexHull_filter_subset_vertexRestriction (K : SimplicialComplex ℝ E)
    (S : Set E) [DecidablePred (fun x => x ∈ S)] {s : Finset E} (hs : s ∈ K.faces) :
    convexHull ℝ ((s.filter (fun x => x ∈ S) : Finset E) : Set E) ⊆
      (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction K S).space := by
  classical
  by_cases hne : (s.filter (fun x => x ∈ S)).Nonempty
  · exact (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction K S).convexHull_subset_space
      ⟨K.down_closed hs (Finset.filter_subset _ _) hne,
        fun _ hv => (Finset.mem_filter.mp hv).2⟩
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

theorem exists_homeomorph_engulfing_of_vertex_coloring {M : Type*}
    [TopologicalSpace M] [T2Space M] {j : E → M} (hj : IsOpenEmbedding j)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hconv : Convex ℝ K.space)
    (C : Set E) {R : Set E} {U V : Set M}
    (hR : IsCompact R) (hRK : R ⊆ K.space) (hU : IsOpen U) (hV : IsOpen V)
    (hinterior : ∀ s : Finset E, s ∈ K.faces →
      (convexHull ℝ (s : Set E) ∩ R).Nonempty →
      convexHull ℝ (s : Set E) ⊆ interior K.space)
    (hlow : j '' (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction K C).space ⊆ U)
    (hhigh : j '' (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction K Cᶜ).space ⊆ V) :
    ∃ H : M ≃ₜ M, (∀ x ∉ j '' interior K.space, H x = x) ∧
      j '' R ⊆ H '' U ∪ V ∧
      ∀ s ∈ K.faces, H '' (j '' convexHull ℝ (s : Set E)) =
        j '' convexHull ℝ (s : Set E) := by
  classical
  apply DifferentialGeometry.Topology.SimplicialComplex.Weights.exists_stretch_cover_in_chart hj K hK hconv (stretchWeight K C)
    (fun v _ => stretchWeight_nonneg K C v)
    (fun _ _ hv => stretchWeight_boundary K C hv)
    {s : Finset E | s ∈ K.faces ∧ (convexHull ℝ (s : Set E) ∩ R).Nonempty}
    (fun _ hs => hs.1) hR hU hV
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp (hRK hx)
    exact ⟨s, ⟨hs, x, hxs, hx⟩, hxs⟩
  · intro s hs
    rw [(stretchWeight_filters K C (hinterior s hs.1 hs.2)).1]
    exact (image_mono (convexHull_filter_subset_vertexRestriction K C hs.1)).trans hlow
  · intro s hs
    rw [(stretchWeight_filters K C (hinterior s hs.1 hs.2)).2]
    exact (image_mono (convexHull_filter_subset_vertexRestriction K Cᶜ hs.1)).trans hhigh

end

end DifferentialGeometry.Topology.Engulfing
