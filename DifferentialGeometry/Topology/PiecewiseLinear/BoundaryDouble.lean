/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LemmaTwo
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldRelativeTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem frontier_preimage_glued₂_space_in_double {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) :
    frontier (((↑) : (double (n + 2) K).space → E × E × ℝ) ⁻¹'
      (glued₂ K (boundaryComplex (n + 2) K) id).space) =
      ((↑) : (double (n + 2) K).space → E × E × ℝ) ⁻¹'
        (simplicialMap K (glueEmbed₂ (boundaryComplex (n + 2) K) id) ''
          (boundaryComplex (n + 2) K).space) := by
  classical
  let R := boundaryRelSubdivision (n + 2) K
  let B := boundaryComplex (n + 2) K
  let A := glued₂ K B id
  let L := double (n + 2) K
  let _ : Finite R.faces := (boundaryRelSubdivision_faces_finite (n + 2) K).to_subtype
  let _ : Finite A.faces := (glued₂_faces_finite K B id).to_subtype
  let _ : Finite L.faces := (gluedComplex_faces_finite R K (isGlueIso_id B)
    (boundaryComplex_faces_subset (n + 2) K)
    (boundaryComplex_full_boundaryRelSubdivision (n + 2) K)).to_subtype
  have hL : IsCombinatorialManifold (n + 2) L :=
    isCombinatorialManifold_double_succ_succ K hK
  have hι : IsPLHomeomorphOn (simplicialMap K (glueEmbed₂ B id)) K.space A.space :=
    isPLHomeomorphOn_embedComplex K (glueEmbed₂ B id) (glueSnd E E) (fun _ _ _ _ => rfl)
  have hAL : A.space ⊆ L.space := by
    dsimp only [L, double]
    rw [gluedComplex_space]
    exact subset_union_right
  let _ : DecidableEq (E × E × ℝ) := Classical.decEq _
  have hLB : (boundaryComplex (n + 2) L).space = ∅ := by
    change (⋃ t ∈ (boundaryComplex (n + 2) L).faces,
      convexHull ℝ (t : Set (E × E × ℝ))) = ∅
    rw [hL.boundaryComplex_faces_eq_empty]
    simp
  have hdis : Disjoint A.space (boundaryComplex (n + 2) L).space := by
    rw [hLB]
    simp
  have hfront := frontier_preimage_space_eq_preimage_boundaryComplex L A
    hL.isCombinatorialManifoldWithBoundary (hK.of_isPLHomeomorphOn hι) hAL hdis
  rw [boundaryComplex_space_of_isPLHomeomorphOn K A hK hι] at hfront
  exact hfront

open Classical in
theorem frontier_image_glued₂_space_in_double_chart {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K)
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph (double (n + 2) K).space X) :
    e.target ∩ frontier (e '' (e.source ∩
      ((↑) : (double (n + 2) K).space → E × E × ℝ) ⁻¹'
        (glued₂ K (boundaryComplex (n + 2) K) id).space)) =
      e '' (e.source ∩ ((↑) : (double (n + 2) K).space → E × E × ℝ) ⁻¹'
        (simplicialMap K (glueEmbed₂ (boundaryComplex (n + 2) K) id) ''
          (boundaryComplex (n + 2) K).space)) := by
  let C := ((↑) : (double (n + 2) K).space → E × E × ℝ) ⁻¹'
    (glued₂ K (boundaryComplex (n + 2) K) id).space
  have himage : e.IsImage C (e '' (e.source ∩ C)) := by
    intro x hx
    constructor
    · rintro ⟨z, ⟨hz, hzC⟩, hzx⟩
      exact e.injOn hz hx hzx ▸ hzC
    · exact fun hxC => ⟨x, ⟨hx, hxC⟩, rfl⟩
  have h := himage.frontier.image_eq.symm
  rw [show frontier C = _ from frontier_preimage_glued₂_space_in_double K hK] at h
  exact h

open Classical in
theorem eventually_mem_frontier_image_glued₂_iff {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K)
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph (double (n + 2) K).space X)
    {y : (double (n + 2) K).space} (hy : y ∈ e.source) :
    ∀ᶠ z in 𝓝 (e y), z ∈ frontier (e '' (e.source ∩
      ((↑) : (double (n + 2) K).space → E × E × ℝ) ⁻¹'
        (glued₂ K (boundaryComplex (n + 2) K) id).space)) ↔
      z ∈ e '' (e.source ∩ ((↑) : (double (n + 2) K).space → E × E × ℝ) ⁻¹'
        (simplicialMap K (glueEmbed₂ (boundaryComplex (n + 2) K) id) ''
          (boundaryComplex (n + 2) K).space)) := by
  filter_upwards [e.open_target.mem_nhds (e.map_source hy)] with z hz
  rw [← frontier_image_glued₂_space_in_double_chart K hK e]
  exact (and_iff_right hz).symm

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem NormalSystem.exists_singular_two_cell_in_double_with_frontier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E) :
    let K := S.manifoldComplex
    letI : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K S.isManifold)
    let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' (PiecewiseLinear.boundaryComplex 3 K).space)
    ∃ D : SingularTwoCell (double 3 K).space,
      D.domain = S.sourceComplex.space ∧
      EqOn (fun x => (D x : E × E × ℝ)) (ι ∘ S.singularMap) S.sourceComplex.space ∧
      Subtype.val '' (D '' D.domain) = ι '' S.imageComplex.space ∧
      Set.range (fun x => (D.boundary x : E × E × ℝ)) = ι '' S.loopComplex.space ∧
      Subtype.val '' (D '' D.domain) ∩ ι '' (PiecewiseLinear.boundaryComplex 3 K).space =
        ι '' S.loopComplex.space ∧
      (∀ θ, (D (S.boundaryParam θ) : E × E × ℝ) = ι (S.boundaryLoop θ)) ∧
      (D.IsNonsingular ↔ S.IsNonsingular) ∧
      (∀ x ∈ S.sourceComplex.space, D.domain ∩ D ⁻¹' {D x} =
        S.sourceComplex.space ∩ S.singularMap ⁻¹' {S.singularMap x}) ∧
      MapsTo D D.domain C ∧ frontier C = Bd ∧
      D '' D.domain ∩ frontier C = Set.range D.boundary ∧
      ∀ (e : OpenPartialHomeomorph (double 3 K).space (EuclideanSpace ℝ (Fin 3)))
        (y : (double 3 K).space), y ∈ e.source →
        ∀ᶠ z in 𝓝 (e y), z ∈ frontier (e '' (e.source ∩ C)) ↔
          z ∈ e '' (e.source ∩ Bd) := by
  classical
  intro K
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold)
  let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
    (ι '' (PiecewiseLinear.boundaryComplex 3 K).space)
  obtain ⟨D, hdom, hDeq, himage, hboundary, hinter, hparam, hnonsingular⟩ :=
    S.exists_singular_two_cell_in_double
  have hι : IsPLHomeomorphOn ι K.space
      (glued₂ K (PiecewiseLinear.boundaryComplex 3 K) id).space :=
    isPLHomeomorphOn_embedComplex K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
      (glueSnd E E) (fun _ _ _ _ => rfl)
  have hfiber (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ S.sourceComplex.space) :
      D.domain ∩ D ⁻¹' {D x} =
        S.sourceComplex.space ∩ S.singularMap ⁻¹' {S.singularMap x} := by
    rw [hdom]
    ext z
    apply and_congr_right
    intro hz
    change D z = D x ↔ S.singularMap z = S.singularMap x
    constructor
    · intro hzx
      apply hι.bijOn.injOn (S.singularMap_mapsTo_manifoldComplex hz)
        (S.singularMap_mapsTo_manifoldComplex hx)
      exact (hDeq hz).symm.trans ((congrArg Subtype.val hzx).trans (hDeq hx))
    · intro hzx
      apply Subtype.ext
      exact (hDeq hz).trans ((congrArg ι hzx).trans (hDeq hx).symm)
  have hC : C = ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (glued₂ K (PiecewiseLinear.boundaryComplex 3 K) id).space := by
    rw [glued₂_space]
  have hfront : frontier C = Bd := by
    rw [hC]
    exact frontier_preimage_glued₂_space_in_double K S.isManifold
  have hmap : MapsTo D D.domain C := by
    intro x hx
    have hDx : (D x : E × E × ℝ) ∈ ι '' S.imageComplex.space :=
      himage ▸ mem_image_of_mem Subtype.val (mem_image_of_mem D hx)
    exact image_mono S.image_space_subset_manifoldComplex hDx
  have hinter' : D '' D.domain ∩ frontier C = Set.range D.boundary := by
    rw [hfront]
    apply Subtype.val_injective.image_injective
    rw [image_inter_preimage, ← range_comp, hinter]
    exact hboundary.symm
  refine ⟨D, hdom, hDeq, himage, hboundary, hinter, hparam, hnonsingular,
    hfiber, hmap, hfront, hinter', ?_⟩
  intro e y hy
  change ∀ᶠ z in 𝓝 (e y), z ∈ frontier (e '' (e.source ∩ C)) ↔
    z ∈ e '' (e.source ∩ Bd)
  rw [hC]
  exact eventually_mem_frontier_image_glued₂_iff K S.isManifold e hy

end DifferentialGeometry.Topology.PiecewiseLinear
end
