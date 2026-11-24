module

public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellCone

@[expose] public section

section DerivedCellSubcomplex

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem derivedNeighborhoodCell_inter_subcomplex (K L : Geometry.SimplicialComplex ℝ E)
    (hLK : L.faces ⊆ K.faces) {s : Finset E} (hs : s ∈ L.faces) :
    (derivedNeighborhoodCell K s).space ∩ L.space = (derivedNeighborhoodCell L s).space := by
  have hL' : (barycentricSubdivision L).faces ⊆ (barycentricSubdivision K).faces :=
    barycentricSubdivision_faces_subset hLK
  have hcL : {s.centroid ℝ id} ∈ (barycentricSubdivision L).faces :=
    singleton_centroid_mem_barycentricSubdivision L hs
  rw [derivedNeighborhoodCell_space_eq_closedStar K (hLK hs),
    derivedNeighborhoodCell_space_eq_closedStar L hs,
    ← (barycentricSubdivision_isSubdivision L).space_eq]
  simp only [secondDerived]
  exact closedStar_barycentricSubdivision_inter_space_eq hL' hcL

open Classical in
theorem coneSet_upperLink_inter_subcomplex (K L : Geometry.SimplicialComplex ℝ E)
    (hLK : L.faces ⊆ K.faces) {s : Finset E} (hs : s ∈ L.faces) :
    coneSet (s.centroid ℝ id)
          (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).space ∩ L.space =
      coneSet (s.centroid ℝ id)
        (upperLink (barycentricSubdivision L) {s.centroid ℝ id}).space := by
  rw [← derivedNeighborhoodCell_space_eq_coneSet K (hLK hs),
    ← derivedNeighborhoodCell_space_eq_coneSet L hs]
  exact derivedNeighborhoodCell_inter_subcomplex K L hLK hs

end DifferentialGeometry.Topology.PiecewiseLinear
end DerivedCellSubcomplex

section DerivedCellSurfaceTrace

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem derivedNeighborhoodCellBase_inter_subcomplex
    (K L : Geometry.SimplicialComplex ℝ E) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ L.faces) :
    (derivedNeighborhoodCellBase K s).space ∩ L.space =
      (derivedNeighborhoodCellBase L s).space := by
  have hsub : (derivedNeighborhoodCellBase L s).space ⊆
      (derivedNeighborhoodCellBase K s).space := by
    apply space_mono_of_faces_subset
    rintro u ⟨d, hd, hne, hlt, rfl⟩
    exact ⟨d, hd.of_le (barycentricSubdivision_faces_subset hLK), hne, hlt, rfl⟩
  have hcone := coneSet_upperLink_inter_subcomplex K L hLK hs
  change coneSet (s.centroid ℝ id) (derivedNeighborhoodCellBase K s).space ∩ L.space =
    coneSet (s.centroid ℝ id) (derivedNeighborhoodCellBase L s).space at hcone
  have hrad := isConeBase_centroid_upperLink K (hLK hs)
  apply Subset.antisymm
  · rintro x ⟨hxS, hxL⟩
    have hxC : x ∈ coneSet (s.centroid ℝ id)
        (derivedNeighborhoodCellBase L s).space := by
      rw [← hcone]
      exact ⟨subset_coneSet _ _ hxS, hxL⟩
    rcases mem_coneSet_iff.mp hxC with rfl | ⟨z, hz, t, ht, -, rfl⟩
    · exact (hrad.notMem_space hxS).elim
    · have hzx := hrad.radial z (hsub hz) _ hxS t ht rfl
      rw [hzx]
      exact hz
  · intro x hx
    refine ⟨hsub hx, ?_⟩
    have hxC : x ∈ coneSet (s.centroid ℝ id)
        (derivedNeighborhoodCellBase L s).space := subset_coneSet _ _ hx
    rw [← hcone] at hxC
    exact hxC.2

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCellBase_inter
    [FiniteDimensional ℝ E] {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifoldWithBoundary (n + 1) L)
    (hLK : L.faces ⊆ K.faces) {s : Finset E}
    (hs : s ∈ (boundaryComplex (n + 1) L).faces) :
    IsPLBall n ((derivedNeighborhoodCellBase K s).space ∩ L.space) := by
  rw [derivedNeighborhoodCellBase_inter_subcomplex K L hLK
    (boundaryComplex_faces_subset (n + 1) L hs)]
  exact hL.isPLBall_derivedNeighborhoodCellBase hs

end DifferentialGeometry.Topology.PiecewiseLinear
end DerivedCellSurfaceTrace

section DerivedCellCore

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem derivedNeighborhoodCell_inter_eq_coneSet_of_poles
    (R Γ : Geometry.SimplicialComplex ℝ E) (hΓR : Γ.faces ⊆ R.faces)
    {s : Finset E} (hs : s ∈ Γ.faces) {y₀ y₁ : E}
    (hpoles : Γ.space ∩ (derivedNeighborhoodCellBase R s).space = {y₀, y₁}) :
    (derivedNeighborhoodCell R s).space ∩ Γ.space = coneSet (s.centroid ℝ id) {y₀, y₁} := by
  rw [derivedNeighborhoodCell_inter_subcomplex R Γ hΓR hs,
    derivedNeighborhoodCell_space_eq_coneSet Γ hs]
  change coneSet (s.centroid ℝ id) (derivedNeighborhoodCellBase Γ s).space = _
  rw [← derivedNeighborhoodCellBase_inter_subcomplex R Γ hΓR hs, inter_comm, hpoles]

open Classical in
theorem ne_of_derivedNeighborhoodCell_inter_subset_base
    (R : Geometry.SimplicialComplex ℝ E) {s t : Finset E} (hs : s ∈ R.faces)
    (hsub : (derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R t).space ⊆
      (derivedNeighborhoodCellBase R s).space) : s ≠ t := by
  rintro rfl
  have hc : s.centroid ℝ id ∈ (derivedNeighborhoodCell R s).space := by
    rw [derivedNeighborhoodCell_space_eq_coneSet R hs]
    exact mem_coneSet_iff.mpr (Or.inl rfl)
  exact (isConeBase_centroid_upperLink R hs).notMem_space (hsub ⟨hc, hc⟩)

theorem inter_cap_eq_singleton_of_pair_inter
    {X : Type*} {Γ S D₀ D₁ : Set X} {y₀ y₁ : X}
    (hpoles : Γ ∩ S = {y₀, y₁}) (hD₀ : D₀ ⊆ S) (hD₁ : D₁ ⊆ S)
    (hdis : Disjoint D₀ D₁) (hy₀ : y₀ ∈ D₀) (hy₁ : y₁ ∈ D₁) :
    Γ ∩ D₀ = {y₀} ∧ Γ ∩ D₁ = {y₁} := by
  constructor
  · ext y
    constructor
    · rintro ⟨hyΓ, hyD⟩
      rcases hpoles.subset ⟨hyΓ, hD₀ hyD⟩ with h | rfl
      · exact h
      · exact (disjoint_left.mp hdis hyD hy₁).elim
    · rintro rfl
      exact ⟨(hpoles.symm.subset (Or.inl rfl)).1, hy₀⟩
  · ext y
    constructor
    · rintro ⟨hyΓ, hyD⟩
      rcases hpoles.subset ⟨hyΓ, hD₁ hyD⟩ with rfl | h
      · exact (disjoint_left.mp hdis hy₀ hyD).elim
      · exact h
    · rintro rfl
      exact ⟨(hpoles.symm.subset (Or.inr rfl)).1, hy₁⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end DerivedCellCore
