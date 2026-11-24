/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallPairModel
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeSphereBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellCone
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellLocal
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeDerivedCells
public import DifferentialGeometry.Topology.PiecewiseLinear.UpperLinkBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.UpperLinkSubcomplex

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_singleton_cap_boundary_inter_surface
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifold 3 K) (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hLK : L.faces ⊆ K.faces) {s t : Finset E}
    (hs : s ∈ (boundaryComplex 2 L).faces) (ht : t ∈ (boundaryComplex 2 L).faces)
    (hne : s ≠ t) (hcomp : s ⊆ t ∨ t ⊆ s) {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space)) :
    ∃ x : E, q '' stdSimplexBoundary 2 ∩
      ((derivedNeighborhoodCellBase K s).space ∩ L.space) = {x} ∧
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space) ∩ L.space =
        segment ℝ (({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id) x := by
  have hsL := boundaryComplex_faces_subset 2 L hs
  have htL := boundaryComplex_faces_subset 2 L ht
  have hsK := hLK hsL
  have htK := hLK htL
  let e : Finset E := {s.centroid ℝ id, t.centroid ℝ id}
  have he : e ∈ (barycentricSubdivision K).faces :=
    pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hsK htK hcomp
  let A := dualCell (barycentricSubdivision K) e he
  let _ : Finite A.faces := (dualCell_faces_finite _ he).to_subtype
  let _ : Finite (upperLink (barycentricSubdivision K) e).faces :=
    (upperLink_faces_finite _ _).to_subtype
  have hAspace : A.space =
      (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space :=
    (derivedNeighborhoodCell_space_inter K hsK htK hcomp).symm
  have hqb := hq.image_stdSimplexBoundary_eq_boundaryComplex A hAspace
  have hS : IsPLSphere 1 (upperLink (barycentricSubdivision K) e).space :=
    hK.isPLSphere_upperLink_pair_centroid hsK htK hne hcomp
  have hAb : (boundaryComplex 2 A).space =
      (upperLink (barycentricSubdivision K) e).space :=
    (isConeBase_upperLink (barycentricSubdivision K) he).boundaryComplex_space_of_isPLSphere hS
  let _ : Finite (boundaryComplex 2 L).faces := (boundaryComplex_faces_finite 2 L).to_subtype
  have heB : e ∈ (boundaryComplex 2 (barycentricSubdivision L)).faces := by
    rw [boundaryComplex_barycentricSubdivision L hL]
    exact pair_centroid_mem_barycentricSubdivision_of_subset_or_subset _ hs ht hcomp
  have hecard : e.card = 1 + 1 :=
    Finset.card_pair (centroid_ne_centroid_of_ne K hsK htK hne)
  have hball : IsPLBall 0 (upperLink (barycentricSubdivision L) e).space :=
    hL.barycentricSubdivision.isPLBall_upperLink_of_mem_boundaryComplex _ heB hecard
  obtain ⟨x, hx⟩ := isPLBall_zero_iff.mp hball
  have hsub : (upperLink (barycentricSubdivision K) e).space ⊆
      (derivedNeighborhoodCellBase K s).space := by
    apply space_mono_of_faces_subset
    rintro u ⟨d, hd, hdne, hlt, rfl⟩
    refine ⟨d, hd, hdne, fun f hf => ?_, rfl⟩
    exact (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)).trans_ssubset
      (hlt f hf)
  refine ⟨x, ?_, ?_⟩
  · rw [hqb, hAb]
    calc
      (upperLink (barycentricSubdivision K) e).space ∩
          ((derivedNeighborhoodCellBase K s).space ∩ L.space) =
          (upperLink (barycentricSubdivision K) e).space ∩ L.space := by
        ext y
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub h.1, h.2⟩⟩
      _ = (upperLink (barycentricSubdivision L) e).space := by
        rw [← (barycentricSubdivision_isSubdivision L).space_eq]
        exact upperLink_space_inter_subcomplex _ _ (barycentricSubdivision_faces_subset hLK) e
      _ = {x} := hx
  · calc
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space) ∩ L.space =
          ((derivedNeighborhoodCell K s).space ∩ L.space) ∩
            ((derivedNeighborhoodCell K t).space ∩ L.space) := by
        ext y
        exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩,
          fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩
      _ = (derivedNeighborhoodCell L s).space ∩ (derivedNeighborhoodCell L t).space := by
        rw [derivedNeighborhoodCell_inter_subcomplex K L hLK hsL,
          derivedNeighborhoodCell_inter_subcomplex K L hLK htL]
      _ = coneSet (e.centroid ℝ id) (upperLink (barycentricSubdivision L) e).space :=
        derivedNeighborhoodCell_inter_eq_coneSet L hsL htL hcomp
      _ = segment ℝ (e.centroid ℝ id) x := by
        rw [hx, coneSet_eq_iUnion_segment (singleton_nonempty x), biUnion_singleton]

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem pair_centroid_not_mem_derived_cap_boundary
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces] (hR : IsCombinatorialManifold 3 R)
    {s t : Finset E} (hs : s ∈ R.faces) (ht : t ∈ R.faces)
    (hne : s ≠ t) (hcomp : s ⊆ t ∨ t ⊆ s) {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      ((derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R t).space)) :
    ({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id ∉
      q '' stdSimplexBoundary 2 := by
  let e : Finset E := {s.centroid ℝ id, t.centroid ℝ id}
  have he : e ∈ (barycentricSubdivision R).faces :=
    pair_centroid_mem_barycentricSubdivision_of_subset_or_subset R hs ht hcomp
  let B := dualCell (barycentricSubdivision R) e he
  let _ : Finite B.faces := (dualCell_faces_finite _ he).to_subtype
  let _ : Finite (upperLink (barycentricSubdivision R) e).faces :=
    (upperLink_faces_finite _ _).to_subtype
  have hB : B.space = (derivedNeighborhoodCell R s).space ∩
      (derivedNeighborhoodCell R t).space :=
    (derivedNeighborhoodCell_space_inter R hs ht hcomp).symm
  have hcone := isConeBase_upperLink (barycentricSubdivision R) he
  have hbd : (boundaryComplex 2 B).space = (upperLink (barycentricSubdivision R) e).space :=
    hcone.boundaryComplex_space_of_isPLSphere
      (hR.isPLSphere_upperLink_pair_centroid hs ht hne hcomp)
  rw [hq.image_stdSimplexBoundary_eq_boundaryComplex B hB, hbd]
  exact hcone.notMem_space

open Classical in
theorem exists_derived_cap_surface_segment
    (R A : Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite A.faces]
    (hR : IsCombinatorialManifold 3 R) (hA : IsCombinatorialManifoldWithBoundary 2 A)
    (hAR : A.faces ⊆ R.faces) {s t : Finset E}
    (hs : s ∈ (boundaryComplex 2 A).faces) (ht : t ∈ (boundaryComplex 2 A).faces)
    (hne : s ≠ t) (hcomp : s ⊆ t ∨ t ⊆ s) {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      ((derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R t).space)) :
    ∃ x : E,
      q '' stdSimplexBoundary 2 ∩ ((derivedNeighborhoodCellBase R s).space ∩ A.space) = {x} ∧
      ((derivedNeighborhoodCellBase R s).space ∩ A.space) ∩
        ((derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R t).space) =
        segment ℝ (({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id) x ∧
      ({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id ≠ x := by
  have hsR := hAR (boundaryComplex_faces_subset 2 A hs)
  have htR := hAR (boundaryComplex_faces_subset 2 A ht)
  obtain ⟨x, hbd, hseg⟩ :=
    exists_singleton_cap_boundary_inter_surface R A hR hA hAR hs ht hne hcomp hq
  refine ⟨x, hbd, ?_, ?_⟩
  · have hsub := derivedNeighborhoodCell_inter_subset_base R hsR htR hne
    convert hseg using 1
    ext y
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub h.1, h.2⟩, h.1⟩⟩
  · intro hcx
    have hx : x ∈ q '' stdSimplexBoundary 2 := (hbd.symm ▸ mem_singleton x).1
    exact pair_centroid_not_mem_derived_cap_boundary R hR hsR htR hne hcomp hq (hcx.symm ▸ hx)

omit [FiniteDimensional ℝ E] in
open Classical in
theorem derived_cap_core_eq_pole
    (R Γ : Geometry.SimplicialComplex ℝ E) (hΓR : Γ.faces ⊆ R.faces)
    {s t : Finset E} (hs : s ∈ Γ.faces) (ht : t ∈ Γ.faces)
    (hcomp : s ⊆ t ∨ t ⊆ s) {D₀ D₁ : Set E} {y₀ y₁ : E}
    (hcap : (derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R t).space = D₁)
    (hD₁S : D₁ ⊆ (derivedNeighborhoodCellBase R s).space)
    (hpoles : Γ.space ∩ (derivedNeighborhoodCellBase R s).space = {y₀, y₁})
    (hdis : Disjoint D₀ D₁) (hy₀ : y₀ ∈ D₀) (hy₁ : y₁ ∈ D₁) :
    Γ.space ∩ D₁ = {y₁} ∧
      ({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id = y₁ := by
  have hcore : Γ.space ∩ D₁ = {y₁} := by
    ext y
    constructor
    · rintro ⟨hyΓ, hyD⟩
      have hy : y ∈ ({y₀, y₁} : Set E) := hpoles.subset ⟨hyΓ, hD₁S hyD⟩
      rcases hy with rfl | h
      · exact (disjoint_left.mp hdis hy₀ hyD).elim
      · exact h
    · rintro rfl
      exact ⟨(hpoles.symm.subset (Or.inr rfl)).1, hy₁⟩
  refine ⟨hcore, ?_⟩
  apply hcore.subset
  refine ⟨pair_centroid_mem_space_of_subset hs ht hcomp, ?_⟩
  rw [← hcap, derivedNeighborhoodCell_inter_eq_coneSet R (hΓR hs) (hΓR ht) hcomp]
  exact mem_coneSet_iff.mpr (Or.inl rfl)

end DifferentialGeometry.Topology.PiecewiseLinear
