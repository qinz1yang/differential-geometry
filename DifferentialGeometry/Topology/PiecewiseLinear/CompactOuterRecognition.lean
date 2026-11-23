/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CompactResidualRecognition
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexSpace
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactOuterFace
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphDualCellRestriction
public import DifferentialGeometry.Topology.PiecewiseLinear.PLDiskCapRemoval
public import DifferentialGeometry.Topology.PiecewiseLinear.SplittingDiskRim
public import DifferentialGeometry.Topology.PiecewiseLinear.UpperLinkBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.UpperLinkSubcomplex

@[expose] public section

section SplittingDiskBoundaryTrace

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem boundaryComplex_starComplex_eq_geometricLink {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {v : E}
    (hv : {v} ∈ K.faces)
    (hlink : IsPLSphere n (SimplicialComplex.geometricLink K {v}).space) :
    boundaryComplex (n + 1) (starComplex K v) =
      SimplicialComplex.geometricLink K {v} := by
  ext s
  rw [hK.mem_boundaryComplex_starComplex_faces_iff hv hlink,
    SimplicialComplex.mem_geometricLink_singleton]
  constructor
  · rintro ⟨hs, hvs⟩
    exact ⟨K.nonempty_of_mem_faces hs.1, hvs, hs.2⟩
  · rintro ⟨hne, hvs, hins⟩
    exact ⟨⟨K.down_closed hins (Finset.subset_insert _ _) hne, hins⟩, hvs⟩

open Classical in
theorem boundaryComplex_splittingDisk_eq_upperLink
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {e : Finset E}
    (he : e ∈ K.faces) (hcard : e.card = 2)
    (hebd : e ∉ (boundaryComplex 3 K).faces) :
    boundaryComplex 2 (splittingDisk K e he) =
      upperLink (dualCell K e he) {e.centroid ℝ id} := by
  let D := dualCell K e he
  let _ : Finite D.faces := (dualCell_faces_finite K he).to_subtype
  have hDball : IsPLBall 2 D.space := by
    exact hK.isPLBall_dualCell K he (k := 1) hcard (by omega)
  have hc : {e.centroid ℝ id} ∈ D.faces := singleton_centroid_mem_dualCell K he
  have hlink : IsPLSphere 1
      (SimplicialComplex.geometricLink D {e.centroid ℝ id}).space := by
    rw [show D = dualCell K e he from rfl, geometricLink_dualCell K he]
    exact hK.isPLSphere_upperLink_of_not_mem_boundaryComplex K he hebd
      (k := 1) hcard (by omega)
  have hsub := barycentricSubdivision_isSubdivision D
  have hlink' : IsPLSphere 1
      (SimplicialComplex.geometricLink (barycentricSubdivision D)
        {e.centroid ℝ id}).space :=
    (isPLSphere_geometricLink_iff_of_isSubdivision hsub hc).mpr hlink
  change boundaryComplex 2 (starComplex (barycentricSubdivision D) (e.centroid ℝ id)) = _
  rw [boundaryComplex_starComplex_eq_geometricLink _
    hDball.isCombinatorialManifoldWithBoundary.barycentricSubdivision
    (hsub.singleton_mem hc) hlink', geometricLink_barycentricSubdivision_singleton D hc]

open Classical in
theorem boundaryComplex_splittingDisk_inter_subcomplex
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hAK : A.faces ⊆ K.faces)
    {e : Finset E} (he : e ∈ A.faces) (hcard : e.card = 2)
    (hebd : e ∉ (boundaryComplex 3 K).faces) :
    (boundaryComplex 2 (splittingDisk K e (hAK he))).space ∩ A.space =
      (upperLink (dualCell A e he) {e.centroid ℝ id}).space := by
  rw [boundaryComplex_splittingDisk_eq_upperLink K hK (hAK he) hcard hebd]
  have hsub : (upperLink (dualCell K e (hAK he)) {e.centroid ℝ id}).space ⊆
      (dualCell K e (hAK he)).space := by
    exact (space_mono_of_faces_subset (upperLink_faces_subset _ _)).trans
      (barycentricSubdivision_isSubdivision _).space_eq.subset
  calc
    _ = (upperLink (dualCell K e (hAK he)) {e.centroid ℝ id}).space ∩
        (dualCell A e he).space := by
      rw [← dualCell_space_inter_subcomplex K A hAK he]
      ext x
      exact ⟨fun h => ⟨h.1, hsub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    _ = _ := upperLink_space_inter_subcomplex _ _
      (dualCell_faces_subset_of_subcomplex K A hAK he) _

open Classical in
theorem isPLBall_boundary_splittingDisk_inter_subcomplex
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifoldWithBoundary 3 A) (hAK : A.faces ⊆ K.faces)
    {e : Finset E} (he : e ∈ (boundaryComplex 3 A).faces) (hcard : e.card = 2)
    (hebd : e ∉ (boundaryComplex 3 K).faces) :
    IsPLBall 1 ((boundaryComplex 2 (splittingDisk K e
      (hAK (boundaryComplex_faces_subset 3 A he)))).space ∩ A.space) := by
  have heA := boundaryComplex_faces_subset 3 A he
  rw [boundaryComplex_splittingDisk_inter_subcomplex K A hK hAK heA hcard hebd]
  let D := dualCell A e heA
  let _ : Finite D.faces := (dualCell_faces_finite A heA).to_subtype
  have hDball : IsPLBall 2 D.space :=
    hA.isPLBall_dualCell A heA (k := 1) hcard (by omega)
  have hc : {e.centroid ℝ id} ∈ D.faces := singleton_centroid_mem_dualCell A heA
  have hcbd : {e.centroid ℝ id} ∈ (boundaryComplex 2 D).faces := by
    apply (hDball.isCombinatorialManifoldWithBoundary.mem_boundaryComplex_faces_iff D).mpr
    refine ⟨hc, by simp, ?_⟩
    rw [Finset.card_singleton, show 2 - 1 = 1 from rfl,
      show D = dualCell A e heA from rfl, geometricLink_dualCell A heA]
    exact hA.isPLBall_upperLink_of_mem_boundaryComplex A he (k := 1) hcard
  exact hDball.isCombinatorialManifoldWithBoundary.isPLBall_upperLink_of_mem_boundaryComplex
    D hcbd (k := 0) (Finset.card_singleton _)

open Classical in
theorem isPLBall_closure_boundary_splittingDisk_sdiff
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifoldWithBoundary 3 A) (hAK : A.faces ⊆ K.faces)
    {e : Finset E} (he : e ∈ (boundaryComplex 3 A).faces) (hcard : e.card = 2)
    (hebd : e ∉ (boundaryComplex 3 K).faces) :
    IsPLBall 1 (closure ((boundaryComplex 2 (splittingDisk K e
      (hAK (boundaryComplex_faces_subset 3 A he)))).space \ A.space)) := by
  have heK := hAK (boundaryComplex_faces_subset 3 A he)
  let D := splittingDisk K e heK
  let _ : Finite D.faces := (splittingDisk_faces_finite K heK).to_subtype
  have hD : IsPLBall 2 D.space :=
    hK.isPLBall_splittingDisk K heK (k := 1) hcard (by omega)
  have hS := isPLSphere_boundaryComplex_space_of_isPLBall D hD
  have htrace := isPLBall_boundary_splittingDisk_inter_subcomplex K A hK hA hAK
    he hcard hebd
  have h := hS.isPLBall_closure_sdiff_one htrace inter_subset_left
  have heq : (boundaryComplex 2 D).space \ ((boundaryComplex 2 D).space ∩ A.space) =
      (boundaryComplex 2 D).space \ A.space := by
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  exact heq ▸ h

open Classical in
theorem exists_parametrizations_boundary_splittingDisk_complement
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifoldWithBoundary 3 A) (hAK : A.faces ⊆ K.faces)
    {e : Finset E} (he : e ∈ (boundaryComplex 3 A).faces) (hcard : e.card = 2)
    (hebd : e ∉ (boundaryComplex 3 K).faces) :
    let S := (boundaryComplex 2 (splittingDisk K e
      (hAK (boundaryComplex_faces_subset 3 A he)))).space
    ∃ γ δ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) (S ∩ A.space) ∧
      IsPLHomeomorphOn δ (Icc 0 1) (closure (S \ A.space)) ∧
      δ 0 = γ 0 ∧ δ 1 = γ 1 ∧
      (S ∩ A.space) ∩ closure (S \ A.space) = {γ 0, γ 1} := by
  dsimp only
  have heK := hAK (boundaryComplex_faces_subset 3 A he)
  let D := splittingDisk K e heK
  let _ : Finite D.faces := (splittingDisk_faces_finite K heK).to_subtype
  have hD : IsPLBall 2 D.space :=
    hK.isPLBall_splittingDisk K heK (k := 1) hcard (by omega)
  have hS := isPLSphere_boundaryComplex_space_of_isPLBall D hD
  have htrace := isPLBall_boundary_splittingDisk_inter_subcomplex K A hK hA hAK
    he hcard hebd
  obtain ⟨γ, hγ⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one htrace
  obtain ⟨δ, hδ, hδ0, hδ1, hmeet, -⟩ :=
    hS.exists_isPLHomeomorphOn_closure_sdiff hγ inter_subset_left
  have heq : (boundaryComplex 2 D).space \ ((boundaryComplex 2 D).space ∩ A.space) =
      (boundaryComplex 2 D).space \ A.space := by
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [heq] at hδ hmeet
  exact ⟨γ, δ, hγ, hδ, hδ0, hδ1, hmeet⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end SplittingDiskBoundaryTrace

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
private theorem exists_parametrization_compact_outerFace
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (o : CompactOuterVertexIndex K K) :
    ∃ r : (Fin 3 → ℝ) → E3,
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (compactDualCutCell M K hKM (.outerFace o)) ∧
      r '' stdSimplexBoundary 2 = compactDualCutCell M K hKM (.outerFace o) ∩
        (K.space ∪ ⋃ e : CompactEdgeIndex K K, compactDualSplitDisk M K hKM e) := by
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  let L := restrict K (compactGraphSkeleton K)
  let v := o.1.1.centroid ℝ id
  have hvs : {v} = o.1.1 := singleton_centroid_eq_compactVertexIndex o.1
  have hvL : {v} ∈ L.faces := by
    rw [hvs]
    exact ⟨o.1.2.1, o.1.2.2.2⟩
  have hvB : {v} ∈ (boundaryComplex 3 K).faces := by
    apply mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 K)
      (show {v} ∈ K.faces by rw [hvs]; exact o.1.2.1)
      (by simpa only [Finset.centroid_singleton, id_eq] using
        centroid_mem_openSimplex (Finset.singleton_nonempty v))
    rw [← frontier_space_eq_boundaryComplex_space (n := 2) hK]
    exact o.2 (hvs ▸ Finset.mem_singleton_self v)
  have hBTransport : @boundaryComplex E3 _ _ dNative 3 K = boundaryComplex 3 K :=
    congrArg (fun d : DecidableEq E3 => @boundaryComplex E3 _ _ d 3 K)
      (Subsingleton.elim _ _)
  have hvBNative : {v} ∈ (@boundaryComplex E3 _ _ dNative 3 K).faces := hBTransport.symm ▸ hvB
  obtain ⟨r, hr, hrb⟩ := exists_isPLHomeomorphOn_graphDualCell_outer_boundary M K L hM hK hKM
    (restrict_faces_subset K _)
    (fun _ hs => card_le_two_of_mem_restrict_compactGraphSkeleton hs)
    hint hvL hvBNative
  have hU : (⋃ e : {e : Finset E3 // e ∈ L.faces ∧ e.card = 2},
      (splittingDisk M e.1 (hKM ((restrict_faces_subset K _) e.2.1))).space) =
        ⋃ e : CompactEdgeIndex K K, compactDualSplitDisk M K hKM e := by
    ext x
    constructor
    · intro hx
      obtain ⟨e, hxe⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨e.1, e.2.1.1, e.2.2, e.2.1.2⟩, hxe⟩
    · intro hx
      obtain ⟨e, hxe⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨e.1, ⟨e.2.1, e.2.2.2⟩, e.2.2.1⟩, hxe⟩
  rw [hU] at hr hrb
  exact ⟨r, hr, hrb⟩

open Classical in
theorem isPLBall_compactDualCutCell_outerFace
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (o : CompactOuterVertexIndex K K) :
    IsPLBall 2 (compactDualCutCell M K hKM (.outerFace o)) := by
  obtain ⟨r, hr, -⟩ := exists_parametrization_compact_outerFace M K hM hK hKM hint o
  exact ⟨r, hr⟩

open Classical in
theorem compactDualCutBoundary_outerFace_eq_inter
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (o : CompactOuterVertexIndex K K) :
    compactDualCutBoundary M K hKM (.outerFace o) =
      compactDualCutCell M K hKM (.outerFace o) ∩
        (K.space ∪ ⋃ e : CompactEdgeIndex K K, compactDualSplitDisk M K hKM e) := by
  obtain ⟨r, hr, hrb⟩ := exists_parametrization_compact_outerFace M K hM hK hKM hint o
  let R := restrict (secondDerived M) (compactDualCutCell M K hKM (.outerFace o))
  let _ : Finite R.faces := (restrict_faces_finite (secondDerived M) _).to_subtype
  have hR := restrict_compactDualCutCell_space M K hKM (.outerFace o)
  exact (hr.image_stdSimplexBoundary_eq_boundaryComplex R hR).symm.trans hrb

theorem compactDualCutCell_outerFace_inter_base_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (o : CompactOuterVertexIndex K K) :
    compactDualCutCell M K hKM (.outerFace o) ∩ K.space ⊆
      compactDualCutBoundary M K hKM (.outerFace o) := by
  rw [compactDualCutBoundary_outerFace_eq_inter M K hM hK hKM hint o]
  exact fun _ hx => ⟨hx.1, Or.inl hx.2⟩

open Classical in
private theorem exists_parametrization_compact_outerArc
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (q : CompactOuterEdgeIndex K K) :
    ∃ r : (Fin 2 → ℝ) → E3,
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) (compactDualCutCell M K hKM (.outerArc q)) ∧
      r '' stdSimplexBoundary 1 = compactDualCutCell M K hKM (.outerArc q) ∩ K.space := by
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  let D := splittingDisk M q.1.1 (hKM q.1.2.1)
  let _ : Finite D.faces := (splittingDisk_faces_finite M (hKM q.1.2.1)).to_subtype
  let S := (boundaryComplex 2 D).space
  have hDTransport : @boundaryComplex E3 _ _ dNative 2 D = boundaryComplex 2 D :=
    congrArg (fun d : DecidableEq E3 => @boundaryComplex E3 _ _ d 2 D)
      (Subsingleton.elim _ _)
  have hOuter : compactDualCutCell M K hKM (.outerArc q) = closure (S \ K.space) := by
    change closure ((@boundaryComplex E3 _ _ dNative 2 D).space \ K.space) = _
    rw [hDTransport]
  rw [hOuter]
  have heB : q.1.1 ∈ (boundaryComplex 3 K).faces := by
    apply mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 K) q.1.2.1
      (centroid_mem_openSimplex_of_mem_faces K q.1.1 q.1.2.1)
    rw [← frontier_space_eq_boundaryComplex_space (n := 2) hK]
    exact q.2 (q.1.1.centroid_mem_convexHull (K.nonempty_of_mem_faces q.1.2.1))
  have heM : q.1.1 ∉ (boundaryComplex 3 M).faces :=
    hM.notMem_boundaryComplex_faces_of_forall_mem_interior (by simp) (hKM q.1.2.1)
      (fun v hv => hint (K.subset_space q.1.2.1 hv))
  obtain ⟨γ, δ, -, hδ, hδ0, hδ1, hmeet⟩ :=
    exists_parametrizations_boundary_splittingDisk_complement M K hM hK hKM heB q.1.2.2.1 heM
  obtain ⟨hr, hrb⟩ := hδ.image_stdSimplexBoundary_one_of_Icc
  refine ⟨_, hr, ?_⟩
  rw [hrb, hδ0, hδ1, ← hmeet]
  have hsub : closure (S \ K.space) ⊆ S :=
    closure_minimal sdiff_subset (isPolyhedron_space (boundaryComplex 2 D)).isClosed
  change (S ∩ K.space) ∩ closure (S \ K.space) = closure (S \ K.space) ∩ K.space
  ext x
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub h.1, h.2⟩, h.1⟩⟩

open Classical in
theorem isPLBall_compactDualCutCell_outerArc
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (q : CompactOuterEdgeIndex K K) :
    IsPLBall 1 (compactDualCutCell M K hKM (.outerArc q)) := by
  obtain ⟨r, hr, -⟩ := exists_parametrization_compact_outerArc M K hM hK hKM hint q
  exact ⟨r, hr⟩

open Classical in
theorem compactDualCutBoundary_outerArc_eq_inter
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (q : CompactOuterEdgeIndex K K) :
    compactDualCutBoundary M K hKM (.outerArc q) =
      compactDualCutCell M K hKM (.outerArc q) ∩ K.space := by
  obtain ⟨r, hr, hrb⟩ := exists_parametrization_compact_outerArc M K hM hK hKM hint q
  let R := restrict (secondDerived M) (compactDualCutCell M K hKM (.outerArc q))
  let _ : Finite R.faces := (restrict_faces_finite (secondDerived M) _).to_subtype
  have hR := restrict_compactDualCutCell_space M K hKM (.outerArc q)
  exact (hr.image_stdSimplexBoundary_eq_boundaryComplex R hR).symm.trans hrb

theorem compactDualCutCell_outerArc_inter_base_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (q : CompactOuterEdgeIndex K K) :
    compactDualCutCell M K hKM (.outerArc q) ∩ K.space ⊆
      compactDualCutBoundary M K hKM (.outerArc q) := by
  exact (compactDualCutBoundary_outerArc_eq_inter M K hM hK hKM hint q).symm.subset

end DifferentialGeometry.Topology.PiecewiseLinear
