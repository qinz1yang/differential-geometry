module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDerivedNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeSphereBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.DualCellVertexInterface

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem derivedNeighborhoodCell_space_eq_coneSet (K : Geometry.SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) :
    (derivedNeighborhoodCell K s).space =
      coneSet (s.centroid ℝ id)
        (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).space := by
  have hd : IsFlag K ({s} : Finset (Finset E)) :=
    ⟨by simpa using hs, by
      intro a ha b hb
      simp only [Finset.mem_singleton] at ha hb
      rw [ha, hb]
      exact Or.inl (Finset.Subset.refl s)⟩
  have h := iInter_derivedNeighborhoodCell_space K hd (Finset.singleton_nonempty s)
  rw [Finset.set_biInter_singleton] at h
  simpa only [Finset.image_singleton, dualCell, coneComplex_space_eq_coneSet,
    Finset.centroid_singleton, id_eq] using h

open Classical in
theorem isConeBase_centroid_upperLink (K : Geometry.SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) :
    IsConeBase (s.centroid ℝ id) (upperLink (barycentricSubdivision K) {s.centroid ℝ id}) := by
  have h := isConeBase_upperLink (barycentricSubdivision K)
    (singleton_centroid_mem_barycentricSubdivision K hs)
  rwa [Finset.centroid_singleton] at h

open Classical in
theorem IsCombinatorialManifold.isPLSphere_upperLink_centroid [FiniteDimensional ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] (hK : IsCombinatorialManifold 3 K)
    {s : Finset E} (hs : s ∈ K.faces) :
    IsPLSphere 2 (upperLink (PiecewiseLinear.barycentricSubdivision K) {s.centroid ℝ id}).space :=
  hK.barycentricSubdivision.isPLSphere_upperLink _
    (singleton_centroid_mem_barycentricSubdivision K hs) (k := 0) (Finset.card_singleton _)
    (Nat.zero_le 2)

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLSphere_upperLink_of_not_mem_boundaryComplex
    [FiniteDimensional ℝ E] {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {s : Finset E}
    (hs : s ∈ K.faces) (hsB : s ∉ (boundaryComplex (n + 1) K).faces) {k : ℕ}
    (hcard : s.card = k + 1) (hk : k ≤ n) : IsPLSphere (n - k) (upperLink K s).space := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_upperLink K hs
  exact
    (hK.isPLSphere_geometricLink_of_not_mem_boundaryComplex K hs hsB hcard hk).of_isPLHomeomorphOn
      hf.symm

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLSphere_upperLink_centroid_of_not_mem_boundaryComplex
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {s : Finset E} (hs : s ∈ K.faces)
    (hsB : s ∉ (boundaryComplex 3 K).faces) :
    IsPLSphere 2
      (upperLink (PiecewiseLinear.barycentricSubdivision K) {s.centroid ℝ id}).space := by
  let c := s.centroid ℝ id
  have hc : ({c} : Finset E) ∈ (PiecewiseLinear.barycentricSubdivision K).faces :=
    singleton_centroid_mem_barycentricSubdivision K hs
  have hcB : ({c} : Finset E) ∉
      (boundaryComplex 3 (PiecewiseLinear.barycentricSubdivision K)).faces := by
    intro hcB
    have hcspace : c ∈
        (boundaryComplex 3 (PiecewiseLinear.barycentricSubdivision K)).space :=
      (boundaryComplex 3 (PiecewiseLinear.barycentricSubdivision K)).subset_space hcB
        (Finset.mem_singleton_self c)
    rw [boundaryComplex_space_of_isSubdivision K _ hK
      (barycentricSubdivision_isSubdivision K)] at hcspace
    exact notMem_space_of_notMem_faces (boundaryComplex_faces_subset 3 K) hs hsB
      (centroid_mem_openSimplex_of_mem_faces K s hs) hcspace
  simpa only [c] using hK.barycentricSubdivision.isPLSphere_upperLink_of_not_mem_boundaryComplex
    (PiecewiseLinear.barycentricSubdivision K) hc hcB (k := 0) (Finset.card_singleton c)
      (Nat.zero_le 2)

open Classical in
theorem centroid_ne_centroid_of_ne (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hne : s ≠ t) :
    s.centroid ℝ id ≠ t.centroid ℝ id := fun h =>
  hne (injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K) hs ht h)

open Classical in
theorem derivedNeighborhoodCell_inter_eq_coneSet (K : Geometry.SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊆ t ∨ t ⊆ s) :
    (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space =
      coneSet (({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id)
        (upperLink (barycentricSubdivision K) {s.centroid ℝ id, t.centroid ℝ id}).space := by
  have hsingle : ∀ u, u ∈ K.faces → IsFlag K ({u} : Finset (Finset E)) := by
    intro u hu
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [Finset.mem_singleton] at hv
      subst hv
      exact hu
    · intro v hv w hw
      rw [Finset.mem_singleton] at hv hw
      rw [hv, hw]
      exact Or.inl (Finset.Subset.refl u)
  have hd : IsFlag K ({s, t} : Finset (Finset E)) := by
    rcases hst with hst | hst
    · simpa using (hsingle t ht).insert_of_subset hs (by
        intro u hu
        rw [Finset.mem_singleton] at hu
        subst hu
        exact hst)
    · rw [Finset.pair_comm]
      simpa using (hsingle s hs).insert_of_subset ht (by
        intro u hu
        rw [Finset.mem_singleton] at hu
        subst hu
        exact hst)
  have h := iInter_derivedNeighborhoodCell_space K hd (by simp)
  rw [Finset.set_biInter_insert, Finset.set_biInter_singleton] at h
  simpa only [Finset.image_insert, Finset.image_singleton, dualCell,
    coneComplex_space_eq_coneSet] using h

open Classical in
theorem IsCombinatorialManifold.isPLSphere_upperLink_pair_centroid [FiniteDimensional ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] (hK : IsCombinatorialManifold 3 K)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hne : s ≠ t)
    (hst : s ⊆ t ∨ t ⊆ s) :
    IsPLSphere 1
      (upperLink (PiecewiseLinear.barycentricSubdivision K)
        {s.centroid ℝ id, t.centroid ℝ id}).space :=
  hK.barycentricSubdivision.isPLSphere_upperLink _
    (pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hs ht hst) (k := 1)
    (Finset.card_pair (centroid_ne_centroid_of_ne K hs ht hne)) (by norm_num)

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLSphere_upperLink_pair_centroid_of_interior_face
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hsB : s ∉ (boundaryComplex 3 K).faces)
    (hne : s ≠ t) (hst : s ⊆ t ∨ t ⊆ s) :
    IsPLSphere 1
      (upperLink (PiecewiseLinear.barycentricSubdivision K)
        {s.centroid ℝ id, t.centroid ℝ id}).space := by
  have hp := pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hs ht hst
  have hcent := centroid_ne_centroid_of_ne K hs ht hne
  have hsB' : ({s.centroid ℝ id} : Finset E) ∉
      (boundaryComplex 3 (PiecewiseLinear.barycentricSubdivision K)).faces := by
    intro h
    have hspace : s.centroid ℝ id ∈
        (boundaryComplex 3 (PiecewiseLinear.barycentricSubdivision K)).space :=
      (boundaryComplex 3 (PiecewiseLinear.barycentricSubdivision K)).subset_space h
        (Finset.mem_singleton_self _)
    rw [boundaryComplex_space_of_isSubdivision K _ hK
      (barycentricSubdivision_isSubdivision K)] at hspace
    exact notMem_space_of_notMem_faces (boundaryComplex_faces_subset 3 K) hs hsB
      (centroid_mem_openSimplex_of_mem_faces K s hs) hspace
  have hpB : ({s.centroid ℝ id, t.centroid ℝ id} : Finset E) ∉
      (boundaryComplex 3 (PiecewiseLinear.barycentricSubdivision K)).faces := by
    intro h
    exact hsB' ((boundaryComplex 3 (PiecewiseLinear.barycentricSubdivision K)).down_closed h
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (Finset.singleton_nonempty _))
  exact hK.barycentricSubdivision.isPLSphere_upperLink_of_not_mem_boundaryComplex
    (PiecewiseLinear.barycentricSubdivision K) hp hpB (k := 1) (Finset.card_pair hcent)
      (by norm_num)

open Classical in
theorem coneSet_pair_centroid_subset_upperLink (K : Geometry.SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hne : s ≠ t)
    (hst : s ⊆ t ∨ t ⊆ s) :
    coneSet (({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id)
        (upperLink (barycentricSubdivision K) {s.centroid ℝ id, t.centroid ℝ id}).space ⊆
      (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).space := by
  have hcent := centroid_ne_centroid_of_ne K hs ht hne
  have hpair := pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hs ht hst
  have hss : ({s.centroid ℝ id} : Finset E) ⊂ {s.centroid ℝ id, t.centroid ℝ id} := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), fun h => hcent ?_⟩
    have hmem : t.centroid ℝ id ∈ ({s.centroid ℝ id} : Finset E) := by
      rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.mem_singleton.mp hmem).symm
  have h := space_mono_of_faces_subset
    (dualCell_faces_subset_upperLink (barycentricSubdivision K) hpair hss)
  rwa [dualCell, coneComplex_space_eq_coneSet] at h

open Classical in
theorem coneSet_pair_centroid_subset_upperLink_right (K : Geometry.SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hne : s ≠ t)
    (hst : s ⊆ t ∨ t ⊆ s) :
    coneSet (({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id)
        (upperLink (barycentricSubdivision K) {s.centroid ℝ id, t.centroid ℝ id}).space ⊆
      (upperLink (barycentricSubdivision K) {t.centroid ℝ id}).space := by
  rw [Finset.pair_comm]
  exact coneSet_pair_centroid_subset_upperLink K ht hs hne.symm hst.symm

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem derivedNeighborhoodCell_inter_derivedNeighborhood_eq_upperLink
    (K L : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hL : ∀ r, r ∈ L.faces ↔ r ∈ K.faces ∧ r ≠ s) :
    (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space =
      (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).space := by
  have hLK : L.faces ⊆ K.faces := fun r hr => ((hL r).mp hr).1
  have hU : (derivedNeighborhood K L).space =
      ⋃ q ∈ (barycentricSubdivision K).vertices \ ({s.centroid ℝ id} : Set E),
        closedStar (secondDerived K) q := by
    rw [← iUnion_derivedNeighborhoodCell_space K L hLK]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx
      have hrK := hLK hr
      have hne : r.centroid ℝ id ≠ s.centroid ℝ id := fun h =>
        ((hL r).mp hr).2 (injOn_faces_of_mem_openSimplex K
          (centroid_mem_openSimplex_of_mem_faces K) hrK hs h)
      refine mem_iUnion₂.mpr ⟨r.centroid ℝ id,
        ⟨singleton_centroid_mem_barycentricSubdivision K hrK, hne⟩, ?_⟩
      rwa [← derivedNeighborhoodCell_space_eq_closedStar K hrK]
    · intro x hx
      obtain ⟨q, ⟨hq, hqs⟩, hxq⟩ := mem_iUnion₂.mp hx
      obtain ⟨r, hr, hcr⟩ := exists_mem_image_centroid_of_mem_barycentricSubdivision hq
      have hcrq : r.centroid ℝ id = q := Finset.mem_singleton.mp hcr
      have hrs : r ≠ s := by
        intro h
        exact hqs (by simp only [mem_singleton_iff, ← hcrq, h])
      refine mem_iUnion₂.mpr ⟨r, (hL r).mpr ⟨hr, hrs⟩, ?_⟩
      rw [derivedNeighborhoodCell_space_eq_closedStar K hr, hcrq]
      exact hxq
  rw [derivedNeighborhoodCell_eq_dualCell K hs, hU]
  simpa only [Finset.coe_singleton, secondDerived] using
    dualCell_space_inter_iUnion_closedStar_eq_upperLink (barycentricSubdivision K)
      (singleton_centroid_mem_barycentricSubdivision K hs)

open Classical in
theorem boundaryComplex_derivedNeighborhoodCell_space_of_not_mem_boundaryComplex
    [FiniteDimensional ℝ E] {n : ℕ} (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {s : Finset E} (hs : s ∈ K.faces) (hsB : s ∉ (boundaryComplex (n + 1) K).faces) :
    (boundaryComplex (n + 1) (derivedNeighborhoodCell K s)).space =
      (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).space := by
  have hc := singleton_centroid_mem_barycentricSubdivision K hs
  have hcB : {s.centroid ℝ id} ∉
      (boundaryComplex (n + 1) (barycentricSubdivision K)).faces := by
    intro h
    have hx : s.centroid ℝ id ∈
        (boundaryComplex (n + 1) (barycentricSubdivision K)).space :=
      (boundaryComplex (n + 1) (barycentricSubdivision K)).subset_space h
        (Finset.mem_singleton_self _)
    rw [boundaryComplex_space_of_isSubdivision K _ hK
      (barycentricSubdivision_isSubdivision K)] at hx
    exact notMem_space_of_notMem_faces (boundaryComplex_faces_subset (n + 1) K) hs hsB
      (centroid_mem_openSimplex_of_mem_faces K s hs) hx
  have hbase : IsPLSphere n
      (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).space := by
    simpa only [Nat.sub_zero] using
      hK.barycentricSubdivision.isPLSphere_upperLink_of_not_mem_boundaryComplex
        (barycentricSubdivision K) hc hcB (k := 0) (Finset.card_singleton _) (Nat.zero_le n)
  let _ : Finite (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).faces :=
    (upperLink_faces_finite _ _).to_subtype
  rw [derivedNeighborhoodCell_eq_dualCell K hs, dualCell]
  have hcone := isConeBase_upperLink (barycentricSubdivision K) hc
  exact hcone.boundaryComplex_space_of_isPLSphere hbase

open Classical in
theorem boundaryComplex_derivedNeighborhoodCell_eq_iUnion_graphDualCell
    [FiniteDimensional ℝ E] {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {s : Finset E} (hs : s ∈ K.faces) (hsB : s ∉ (boundaryComplex (n + 1) K).faces)
    (hL : ∀ r, r ∈ L.faces ↔ r ∈ K.faces ∧ r ≠ s) :
    (boundaryComplex (n + 1) (derivedNeighborhoodCell K s)).space =
      ⋃ v ∈ {v : E | {v} ∈ L.faces},
        (graphDualCell K L v).space ∩ (derivedNeighborhoodCell K s).space := by
  rw [boundaryComplex_derivedNeighborhoodCell_space_of_not_mem_boundaryComplex K hK hs hsB,
    ← derivedNeighborhoodCell_inter_derivedNeighborhood_eq_upperLink K L hs hL,
    ← iUnion_graphDualCell_space K L (fun r hr => ((hL r).mp hr).1),
    inter_iUnion]
  simp only [inter_iUnion, inter_comm]

open Classical in
theorem boundaryComplex_triangleCell_eq_iUnion_graphDualCell [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    (hmax : ∀ r ∈ K.faces, r ⊆ s)
    (hL : ∀ r, r ∈ L.faces ↔ r ∈ K.faces ∧ r ≠ s) :
    (boundaryComplex 2 (derivedNeighborhoodCell K s)).space =
      ⋃ v ∈ s, (graphDualCell K L v).space ∩ (derivedNeighborhoodCell K s).space := by
  have hKsp : K.space = convexHull ℝ (s : Set E) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨r, hr, hxr⟩ := K.mem_space_iff.mp hx
      exact convexHull_mono (Finset.coe_subset.mpr (hmax r hr)) hxr
    · exact K.convexHull_subset_space hs
  have hKball : IsPLBall 2 K.space := by
    rw [hKsp]
    exact isPLBall_convexHull_of_affineIndependent s (K.indep hs) hcard
  have hK := hKball.isCombinatorialManifoldWithBoundary
  have hsB : s ∉ (boundaryComplex 2 K).faces := by
    intro h
    have hc := ((hK.mem_boundaryComplex_faces_iff K).mp h).2.1
    omega
  have hvertices : {v : E | {v} ∈ L.faces} = (s : Set E) := by
    ext v
    constructor
    · intro hv
      exact hmax {v} ((hL {v}).mp hv).1 (Finset.mem_singleton_self _)
    · intro hv
      refine (hL {v}).mpr ⟨K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty _), ?_⟩
      intro heq
      have hc := congrArg Finset.card heq
      rw [Finset.card_singleton, hcard] at hc
      omega
  simpa only [hvertices, Finset.mem_coe] using
    boundaryComplex_derivedNeighborhoodCell_eq_iUnion_graphDualCell K L hK hs hsB hL

end DifferentialGeometry.Topology.PiecewiseLinear

end
