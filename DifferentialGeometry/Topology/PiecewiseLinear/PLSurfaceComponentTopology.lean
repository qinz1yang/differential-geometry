/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.FinitePartition
public import DifferentialGeometry.Topology.PiecewiseLinear.ComponentComplex
public import DifferentialGeometry.Topology.PiecewiseLinear.CurveInclusion
public import DifferentialGeometry.Topology.PiecewiseLinear.StarComponents

@[expose] public section

section ComponentPartitionEquivalenceBody

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_equiv_connectedComponents_of_finite_partition
    (K : Geometry.SimplicialComplex ℝ E) {ι : Type*} [Finite ι] (C : ι → Set E)
    (hC : ∀ i, IsConnected (C i)) (hclosed : ∀ i, IsClosed (C i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : K.space = ⋃ i, C i) :
    ∃ e : ι ≃ ConnectedComponents K.space,
      ∀ i, (connectedComponentComplex K (e i)).space = C i := by
  classical
  choose p hp using fun i => (hC i).nonempty
  have hsub (i : ι) : C i ⊆ K.space := (subset_iUnion C i).trans hcover.symm.subset
  let f : ι → ConnectedComponents K.space := fun i =>
    ConnectedComponents.mk (⟨p i, hsub i (hp i)⟩ : K.space)
  have hcover' : K.space = ⋃ i, C i ∩ K.space := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.subset hx)
      exact mem_iUnion.mpr ⟨i, hi, hx⟩
    · intro x hx
      obtain ⟨i, hi, -⟩ := mem_iUnion.mp hx
      exact hcover.symm.subset (mem_iUnion.mpr ⟨i, hi⟩)
  have hdisj : ∀ i j, i ≠ j → Disjoint (C i ∩ K.space) (C j ∩ K.space) :=
    fun i j hij => (hdis hij).mono inter_subset_left inter_subset_left
  have hconn : ∀ i, IsConnected (C i ∩ K.space) := by
    intro i
    rw [Set.inter_eq_left.mpr (hsub i)]
    exact hC i
  have hpart (i : ι) : connectedComponentIn K.space (p i) = C i := by
    calc
      connectedComponentIn K.space (p i) = C i ∩ K.space :=
        DifferentialGeometry.Topology.connectedComponentIn_eq_of_finite_closed_partition
          hcover' hclosed hdisj hconn i ⟨hp i, hsub i (hp i)⟩
      _ = C i := Set.inter_eq_left.mpr (hsub i)
  have hf (i : ι) : (connectedComponentComplex K (f i)).space = C i := by
    dsimp only [f]
    rw [connectedComponentComplex_mk, restrict_connectedComponentIn_space]
    exact hpart i
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have heq : C i = C j := (hf i).symm.trans
      ((congrArg (fun c => (connectedComponentComplex K c).space) hij).trans (hf j))
    exact disjoint_left.mp (hdis hne) (hp i) (heq.subset (hp i))
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨x, hx⟩ := (isConnected_connectedComponentComplex_space K c).nonempty
    have hxK : x ∈ K.space := (iUnion_connectedComponentComplex_space K).subset
      (mem_iUnion.mpr ⟨c, hx⟩)
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover.subset hxK)
    refine ⟨i, ?_⟩
    by_contra hne
    exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space K hne)
      ((hf i).symm.subset hxi) hx
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end ComponentPartitionEquivalenceBody

section CirclePartitionBody

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem setOf_isPLSphere_one_subset_sUnion_eq {C : Set (Set E)} (hC : C.Finite)
    (hCsphere : ∀ S ∈ C, IsPLSphere 1 S) (hdisjoint : C.PairwiseDisjoint id) :
    {S | IsPLSphere 1 S ∧ S ⊆ ⋃₀ C} = C := by
  ext S
  constructor
  · rintro ⟨hS, hSC⟩
    obtain ⟨T, ⟨hTC, hST⟩, -⟩ := existsUnique_subset_of_isConnected_of_finite_closed_partition
      hS.isConnected_one hC (fun T hT => (hCsphere T hT).isPolyhedron.isClosed) hdisjoint hSC
    exact eq_of_subset_of_isPLSphere_one hS (hCsphere T hTC) hST ▸ hTC
  · intro hS
    exact ⟨hCsphere S hS, subset_sUnion_of_mem hS⟩

theorem isPLSphere_one_sUnion_iff_isConnected {C : Set (Set E)} (hC : C.Finite)
    (hCsphere : ∀ S ∈ C, IsPLSphere 1 S) (hdisjoint : C.PairwiseDisjoint id) :
    IsPLSphere 1 (⋃₀ C) ↔ IsConnected (⋃₀ C) := by
  refine ⟨fun h => h.isConnected_one, fun h => ?_⟩
  obtain ⟨T, ⟨hTC, hsub⟩, -⟩ := existsUnique_subset_of_isConnected_of_finite_closed_partition h hC
    (fun T hT => (hCsphere T hT).isPolyhedron.isClosed) hdisjoint Subset.rfl
  exact Subset.antisymm hsub (subset_sUnion_of_mem hTC) ▸ hCsphere T hTC

theorem isPLSphere_one_sUnion_iff_encard_eq_one {C : Set (Set E)} (hC : C.Finite)
    (hCsphere : ∀ S ∈ C, IsPLSphere 1 S) (hdisjoint : C.PairwiseDisjoint id) :
    IsPLSphere 1 (⋃₀ C) ↔ C.encard = 1 := by
  constructor
  · intro h
    have hconn : IsConnected (⋃₀ C) :=
      (isPLSphere_one_sUnion_iff_isConnected hC hCsphere hdisjoint).mp h
    obtain ⟨T, ⟨hTC, hsub⟩, -⟩ := existsUnique_subset_of_isConnected_of_finite_closed_partition
      hconn hC (fun T hT => (hCsphere T hT).isPolyhedron.isClosed) hdisjoint Subset.rfl
    have hCT : C = {T} := by
      apply Subset.antisymm
      · intro U hU
        have hUT : U ⊆ T := (subset_sUnion_of_mem hU).trans hsub
        have hUT' : U = T :=
          eq_of_subset_of_isPLSphere_one (hCsphere U hU) (hCsphere T hTC) hUT
        simp [hUT']
      · exact singleton_subset_iff.mpr hTC
    rw [hCT]
    simp
  · intro h
    obtain ⟨T, rfl⟩ := Set.encard_eq_one.mp h
    simpa only [sUnion_singleton] using hCsphere T (mem_singleton T)

end DifferentialGeometry.Topology.PiecewiseLinear

end CirclePartitionBody

section SurfaceNeighborhoodBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLBall_neighborhood_pair_sdiff
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) {p : E} (hp : p ∈ L.space)
    (hpB : p ∉ (boundaryComplex 3 K).space) {U : Set E} (hU : U ∈ 𝓝[K.space] p) :
    ∃ C : Set E, IsPLBall 3 C ∧ C ⊆ K.space ∩ U ∧ C ∈ 𝓝[K.space] p ∧
      IsPLBall 2 (C ∩ L.space) ∧
      ∃ x ∈ C \ L.space, ∃ y ∈ C \ L.space,
        let C₀ := connectedComponentIn (C \ L.space) x
        let C₁ := connectedComponentIn (C \ L.space) y
        Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = C \ L.space ∧
        IsPLBall 3 (closure C₀) ∧ IsPLBall 3 (closure C₁) ∧
        closure C₀ ∪ closure C₁ = C ∧ closure C₀ ∩ closure C₁ = C ∩ L.space := by
  classical
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨R, hR, hRfin, hpR, hRV⟩ :=
    exists_isSubdivision_closedStar_subset_of_mem_nhds K (hLK hp) hV
  let : Finite R.faces := hRfin.to_subtype
  obtain ⟨T, hT, hTfin, hTL⟩ :=
    exists_isSubdivision_restrict_isSubdivision R L (by rwa [hR.space_eq])
  let : Finite T.faces := hTfin.to_subtype
  have hTK : IsSubdivision T K := hT.trans hR
  have hpT : {p} ∈ T.faces := hT.singleton_mem hpR
  let A := restrict T L.space
  let : Finite A.faces := (restrict_faces_finite T L.space).to_subtype
  have hA : A.space = L.space := hTL.space_eq
  have hAT : A.faces ⊆ T.faces := restrict_faces_subset T L.space
  have hpA : {p} ∈ A.faces := by
    refine ⟨hpT, ?_⟩
    simpa only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff] using hp
  have hAM : IsCombinatorialManifold 2 A := hL.of_isSubdivision hTL
  have hKlink : IsPLSphere 2 (SimplicialComplex.geometricLink T {p}).space := by
    rcases hK.of_isSubdivision hTK p hpT with hsphere | hball
    · exact hsphere
    · exact (hpB ((isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision
        K T hK hTK hpT).mp hball)).elim
  let C := closedStar (PiecewiseLinear.barycentricSubdivision T) p
  have hpTb : {p} ∈ (PiecewiseLinear.barycentricSubdivision T).faces :=
    (barycentricSubdivision_isSubdivision T).singleton_mem hpT
  have hC : IsPLBall 3 C := isPLBall_closedStar (PiecewiseLinear.barycentricSubdivision T) hpTb
    ((isPLSphere_geometricLink_iff_of_isSubdivision (barycentricSubdivision_isSubdivision T)
      hpT).mpr hKlink)
  have hCsub : C ⊆ K.space := by
    rw [← hTK.space_eq, ← (barycentricSubdivision_isSubdivision T).space_eq]
    exact closedStar_subset_space (PiecewiseLinear.barycentricSubdivision T) p
  have hCV : C ⊆ V :=
    (closedStar_subset_of_isSubdivision (barycentricSubdivision_isSubdivision T) p).trans
      ((closedStar_subset_of_isSubdivision hT p).trans hRV)
  have hCnhds : C ∈ 𝓝[K.space] p := by
    rw [← hTK.space_eq, ← (barycentricSubdivision_isSubdivision T).space_eq]
    exact closedStar_mem_nhdsWithin (PiecewiseLinear.barycentricSubdivision T) p
  have htrace : C ∩ L.space = closedStar (PiecewiseLinear.barycentricSubdivision A) p := by
    rw [← hA]
    exact closedStar_barycentricSubdivision_inter_space_eq hAT hpA
  have htraceball : IsPLBall 2 (C ∩ L.space) := by
    rw [htrace]
    exact (hAM.of_isSubdivision (barycentricSubdivision_isSubdivision A)).isPLBall_closedStar
      ((barycentricSubdivision_isSubdivision A).singleton_mem hpA)
  refine ⟨C, hC, fun z hz => ⟨hCsub hz, hVU ⟨hCV hz, hCsub hz⟩⟩, hCnhds, htraceball, ?_⟩
  have hcomponents := exists_connectedComponentIn_pair_closedStar_sdiff hAT hpA hKlink (hAM p hpA)
  rwa [hA] at hcomponents

end DifferentialGeometry.Topology.PiecewiseLinear

end SurfaceNeighborhoodBody
