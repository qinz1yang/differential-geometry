/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Geometry.Manifold.HasGroupoid
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSubcomplexTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFiniteSplittingDisks
public import DifferentialGeometry.Topology.PiecewiseLinear.PLManifoldTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.VertexBallStar

@[expose] public section

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_finite_subcomplex_superset_of_isCompact
    {K : Geometry.SimplicialComplex ℝ E}
    (hK : LocallyFinite (fun s : K.faces =>
      (Subtype.val : K.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E)))
    {C : Set E} (hC : IsCompact C) (hCK : C ⊆ K.space) :
    ∃ L : Geometry.SimplicialComplex ℝ E,
      L.faces.Finite ∧ L.faces ⊆ K.faces ∧ C ⊆ L.space := by
  let C' : Set K.space := (Subtype.val : K.space → E) ⁻¹' C
  have hC' : IsCompact C' := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hCK]
    exact hC
  let A : Set (Finset E) := Subtype.val ''
    {s : K.faces | ((Subtype.val : K.space → E) ⁻¹'
      convexHull ℝ (s.1 : Set E) ∩ C').Nonempty}
  have hA : A.Finite := (hK.finite_nonempty_inter_compact hC').image Subtype.val
  refine ⟨subcomplexGeneratedBy K A, ?_,
    subcomplexGeneratedBy_faces_subset K A, ?_⟩
  · apply (hA.biUnion fun s _ => s.powerset.finite_toSet).subset
    rintro s ⟨t, ht, hst, -⟩
    exact mem_biUnion ht.2 (Finset.mem_powerset.mpr hst)
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp (hCK hx)
    apply (subcomplexGeneratedBy K A).convexHull_subset_space _ hxs
    exact ⟨s, ⟨hs, ⟨⟨s, hs⟩, ⟨⟨x, hCK hx⟩, hxs, hx⟩, rfl⟩⟩,
      Finset.Subset.rfl, K.nonempty_of_mem_faces hs⟩

end DifferentialGeometry.Topology.PiecewiseLinear

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X}

theorem LocallyFinitePLPieceIn.isOpen_preimage_openStar
    (T : LocallyFinitePLPieceIn E 3 X U) (v : E) :
    IsOpen ((Subtype.val : T.complex.space → E) ⁻¹' openStar T.complex v) := by
  have heq : (Subtype.val : T.complex.space → E) ⁻¹' openStar T.complex v =
      ((Subtype.val : T.complex.space → E) ⁻¹' avoidingUnion T.complex v)ᶜ := by
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  rw [heq]
  exact (T.isClosed_preimage_avoidingUnion v).isOpen_compl

theorem LocallyFinitePLPieceIn.exists_finite_subcomplex_neighborhood
    (T : LocallyFinitePLPieceIn E 3 X U) {x : E} (hx : x ∈ T.complex.space) :
    ∃ S : Geometry.SimplicialComplex ℝ E, S.faces.Finite ∧ S.faces ⊆ T.complex.faces ∧
      S.space ∈ 𝓝[T.complex.space] x := by
  classical
  obtain ⟨v, hv, hxv⟩ := exists_vertex_mem_openStar T.complex hx
  let _ : Finite (starComplex T.complex v).faces := (T.starComplex_faces_finite hv).to_subtype
  have hC : IsCompact (starComplex T.complex v).space :=
    SimplicialComplex.isCompact_geometricSpace (starComplex T.complex v)
  have hCK : (starComplex T.complex v).space ⊆ T.complex.space :=
    space_mono_of_faces_subset (starComplex_faces_subset T.complex v)
  obtain ⟨S, hSfin, hSsub, hCS⟩ :=
    exists_finite_subcomplex_superset_of_isCompact T.locallyFinite hC hCK
  refine ⟨S, hSfin, hSsub, ?_⟩
  rw [starComplex_space T.complex v hv] at hCS
  have hpre : (Subtype.val : T.complex.space → E) ⁻¹' closedStar T.complex v ∈
      𝓝 (⟨x, hx⟩ : T.complex.space) :=
    Filter.mem_of_superset ((T.isOpen_preimage_openStar v).mem_nhds hxv)
      (preimage_mono (openStar_subset_closedStar T.complex hv))
  exact Filter.mem_of_superset (preimage_coe_mem_nhds_subtype.mp hpre) hCS

open Classical in
theorem LocallyFinitePLPieceIn.derivedNeighborhood_mem_nhdsWithin
    (T : LocallyFinitePLPieceIn E 3 X U) {L : Geometry.SimplicialComplex ℝ E}
    (hL : L.faces ⊆ T.complex.faces) {x : E} (hx : x ∈ L.space) :
    (derivedNeighborhood T.complex L).space ∈ 𝓝[T.complex.space] x := by
  have hxT := space_mono_of_faces_subset hL hx
  obtain ⟨S, hfin, hS, hnbhd⟩ := T.exists_finite_subcomplex_neighborhood hxT
  let _ : Finite S.faces := hfin.to_subtype
  have hLS : (restrict L S.space).faces ⊆ S.faces := fun s hs =>
    ((mem_restrict_faces_iff_of_faces_subset T.complex L S hL hS).mp hs).2
  have hxS : x ∈ S.space := mem_of_mem_nhdsWithin hxT hnbhd
  have hxLS : x ∈ (restrict L S.space).space := by
    rw [restrict_space_eq_inter_of_faces_subset T.complex L S hL hS]
    exact ⟨hx, hxS⟩
  have hlocal := PiecewiseLinear.derivedNeighborhood_mem_nhdsWithin hLS hxLS
  have hmem := nhdsWithin_le_of_mem hnbhd hlocal
  exact Filter.mem_of_superset hmem (space_mono_of_faces_subset
    (derivedNeighborhood_faces_mono hS (restrict_faces_subset L S.space)))

open Classical in
theorem LocallyFinitePLPieceIn.image_derivedNeighborhood_mem_nhdsSet
    (T : LocallyFinitePLPieceIn E 3 X U) (hU : IsOpen U)
    {L : Geometry.SimplicialComplex ℝ E} (hL : L.faces ⊆ T.complex.faces) :
    T.map '' (derivedNeighborhood T.complex L).space ∈ nhdsSet (T.map '' L.space) := by
  apply mem_nhdsSet_iff_forall.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hxT := space_mono_of_faces_subset hL hx
  have hpre : (Subtype.val : T.complex.space → E) ⁻¹'
      (derivedNeighborhood T.complex L).space ∈ 𝓝 (⟨x, hxT⟩ : T.complex.space) :=
    preimage_coe_mem_nhds_subtype.mpr (T.derivedNeighborhood_mem_nhdsWithin hL hx)
  have himage := T.isEmbedding.isInducing.image_mem_nhdsWithin hpre
  have hrange : range (fun z : T.complex.space => T.map z) = U := by
    change range (T.map ∘ (Subtype.val : T.complex.space → E)) = U
    rw [range_comp, Subtype.range_coe, T.bijOn.image_eq]
  rw [hrange, nhdsWithin_eq_nhds.mpr (hU.mem_nhds (T.bijOn.mapsTo hxT))] at himage
  exact Filter.mem_of_superset himage (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
