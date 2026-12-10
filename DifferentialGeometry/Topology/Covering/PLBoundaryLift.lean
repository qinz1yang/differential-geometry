/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Covering.PLBoundary
public import DifferentialGeometry.Topology.Covering.PLMapLift
public import DifferentialGeometry.Topology.Covering.PLTriangulation
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexCollapse
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplexTopology

@[expose] public section

open Set Topology

noncomputable local instance PLBoundaryLift.euclideanDecidableEq (N : ℕ) :
    DecidableEq (EuclideanSpace ℝ (Fin N)) := Classical.decEq _

namespace DifferentialGeometry.Topology.Covering

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X]
  (K : Geometry.SimplicialComplex ℝ E) (p : X → K.space)
  [Finite K.faces] [Finite (PiecewiseLinear.coveringVertex K p)]

open Classical in
theorem exists_simplicialMap_lift_with_boundary
    {n m : ℕ} (hK : PiecewiseLinear.IsCombinatorialManifoldWithBoundary (n + 1) K)
    (D : Geometry.SimplicialComplex ℝ F) [Finite D.faces] (hD : PiecewiseLinear.IsPLBall (m + 1) D.space)
    (φ : F → E) (hφ : ∀ s ∈ D.faces, s.image φ ∈ K.faces)
    (hboundary : D.space ∩ PiecewiseLinear.simplicialMap D φ ⁻¹' (PiecewiseLinear.boundaryComplex (n + 1) K).space =
      (PiecewiseLinear.boundaryComplex (m + 1) D).space)
    (hp : IsCoveringMap p) (x₀ : D.space) (e₀ : X)
    (h₀ : p e₀ = ⟨PiecewiseLinear.simplicialMap D φ x₀, PiecewiseLinear.simplicialMap_mapsTo D K φ hφ x₀.2⟩) :
    ∃ (ψ : F → EuclideanSpace ℝ (Fin (Nat.card (PiecewiseLinear.coveringVertex K p))))
      (hψ : ∀ s ∈ D.faces, s.image ψ ∈ (PiecewiseLinear.coveringComplex K p).faces),
      EqOn (PiecewiseLinear.coveringBaseMap K p ∘ PiecewiseLinear.simplicialMap D ψ) (PiecewiseLinear.simplicialMap D φ) D.space ∧
      D.space ∩ PiecewiseLinear.simplicialMap D ψ ⁻¹' (PiecewiseLinear.boundaryComplex (n + 1) (PiecewiseLinear.coveringComplex K p)).space =
        (PiecewiseLinear.boundaryComplex (m + 1) D).space ∧
      PiecewiseLinear.coveringSpaceHomeomorph K p hp
        ⟨PiecewiseLinear.simplicialMap D ψ x₀, PiecewiseLinear.simplicialMap_mapsTo D (PiecewiseLinear.coveringComplex K p) ψ hψ x₀.2⟩ = e₀ := by
  obtain ⟨ψ, hψ₀, -, hproj, hanchor⟩ :=
    exists_simplicialMap_lift_of_isPLBall K p D hD φ hφ hp x₀ e₀ h₀
  have hψ : ∀ s ∈ D.faces, s.image ψ ∈ (PiecewiseLinear.coveringComplex K p).faces := by
    intro s hs
    convert hψ₀ s hs using 1
    exact congrArg (fun d : DecidableEq (EuclideanSpace ℝ (Fin (Nat.card (PiecewiseLinear.coveringVertex K p)))) =>
      @Finset.image _ _ d ψ s) (Subsingleton.elim _ _)
  let L := PiecewiseLinear.coveringComplex K p
  let _ : Finite L.faces := (PiecewiseLinear.coveringComplex_faces_finite K p).to_subtype
  have hL := PiecewiseLinear.isCombinatorialManifoldWithBoundary_coveringComplex K p hp hK
  have hbd (x : F) (hx : x ∈ D.space) :
      PiecewiseLinear.simplicialMap D ψ x ∈ (PiecewiseLinear.boundaryComplex (n + 1) L).space ↔
        PiecewiseLinear.simplicialMap D φ x ∈ (PiecewiseLinear.boundaryComplex (n + 1) K).space := by
    have h := (isPiecewiseAffineOn_coveringBaseMap K p).mem_boundaryComplex_iff_of_isCoveringMap
      L K hL hK (coveringBaseMap_mapsTo K p) (isCoveringMap_coveringBaseMap_restrict K p hp)
      (PiecewiseLinear.simplicialMap_mapsTo D L ψ hψ hx)
    change PiecewiseLinear.coveringBaseMap K p (PiecewiseLinear.simplicialMap D ψ x) ∈ _ ↔ _ at h
    rw [show PiecewiseLinear.coveringBaseMap K p (PiecewiseLinear.simplicialMap D ψ x) = PiecewiseLinear.simplicialMap D φ x from hproj hx] at h
    exact h.symm
  refine ⟨ψ, hψ, hproj, ?_, hanchor⟩
  apply Subset.antisymm
  · rintro x ⟨hx, hxB⟩
    exact hboundary.subset ⟨hx, (hbd x hx).mp hxB⟩
  · intro x hx
    have hxD := PiecewiseLinear.boundaryComplex_space_subset (m + 1) D hx
    exact ⟨hxD, (hbd x hxD).mpr (hboundary.superset hx).2⟩

open Classical in
theorem exists_simplicialMap_lift_image_subcomplexes
    {n m : ℕ} (hK : PiecewiseLinear.IsCombinatorialManifoldWithBoundary (n + 1) K)
    (D : Geometry.SimplicialComplex ℝ F) [Finite D.faces] (hD : PiecewiseLinear.IsPLBall (m + 1) D.space)
    (φ : F → E) (hφ : ∀ s ∈ D.faces, s.image φ ∈ K.faces)
    (hboundary : D.space ∩ PiecewiseLinear.simplicialMap D φ ⁻¹' (PiecewiseLinear.boundaryComplex (n + 1) K).space =
      (PiecewiseLinear.boundaryComplex (m + 1) D).space)
    (hp : IsCoveringMap p) (x₀ : D.space) (e₀ : X)
    (h₀ : p e₀ = ⟨PiecewiseLinear.simplicialMap D φ x₀, PiecewiseLinear.simplicialMap_mapsTo D K φ hφ x₀.2⟩) :
    ∃ (ψ : F → EuclideanSpace ℝ (Fin (Nat.card (PiecewiseLinear.coveringVertex K p))))
      (hψ : ∀ s ∈ D.faces, s.image ψ ∈ (PiecewiseLinear.coveringComplex K p).faces)
      (A C : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (Nat.card (PiecewiseLinear.coveringVertex K p))))),
      A.faces.Finite ∧ C.faces.Finite ∧ A.faces ⊆ (PiecewiseLinear.coveringComplex K p).faces ∧
      C.faces ⊆ A.faces ∧ C.faces ⊆ (PiecewiseLinear.boundaryComplex (n + 1) (PiecewiseLinear.coveringComplex K p)).faces ∧
      (∀ s ∈ D.faces, s.image ψ ∈ A.faces) ∧
      A.space = PiecewiseLinear.simplicialMap D ψ '' D.space ∧
      C.space = PiecewiseLinear.simplicialMap D ψ '' (PiecewiseLinear.boundaryComplex (m + 1) D).space ∧
      A.space ∩ (PiecewiseLinear.boundaryComplex (n + 1) (PiecewiseLinear.coveringComplex K p)).space = C.space ∧
      D.space ∩ PiecewiseLinear.simplicialMap D ψ ⁻¹' (PiecewiseLinear.boundaryComplex (n + 1) (PiecewiseLinear.coveringComplex K p)).space =
        (PiecewiseLinear.boundaryComplex (m + 1) D).space ∧
      EqOn (PiecewiseLinear.coveringBaseMap K p ∘ PiecewiseLinear.simplicialMap D ψ) (PiecewiseLinear.simplicialMap D φ) D.space ∧
      PiecewiseLinear.coveringSpaceHomeomorph K p hp
        ⟨PiecewiseLinear.simplicialMap D ψ x₀, PiecewiseLinear.simplicialMap_mapsTo D (PiecewiseLinear.coveringComplex K p) ψ hψ x₀.2⟩ = e₀ := by
  obtain ⟨ψ, hψ, hproj, hproper, hanchor⟩ :=
    exists_simplicialMap_lift_with_boundary K p hK D hD φ hφ hboundary hp x₀ e₀ h₀
  let L := PiecewiseLinear.coveringComplex K p
  let B := PiecewiseLinear.boundaryComplex (m + 1) D
  let _ : Finite B.faces := (PiecewiseLinear.boundaryComplex_faces_finite (m + 1) D).to_subtype
  obtain ⟨A, hAfinite, hAL, hAfaces, hAspace⟩ :=
    PiecewiseLinear.exists_finite_subcomplex_space_eq_image_simplicialMap D L ψ hψ
  obtain ⟨C, hCfinite, hCL, hCfaces, hCspace⟩ :=
    PiecewiseLinear.exists_finite_subcomplex_space_eq_image_simplicialMap B L ψ
      (fun s hs => hψ s (PiecewiseLinear.boundaryComplex_faces_subset (m + 1) D hs))
  have hCA : C.faces ⊆ A.faces := by
    rw [hCfaces, hAfaces]
    rintro t ⟨s, hs, rfl⟩
    exact ⟨s, PiecewiseLinear.boundaryComplex_faces_subset (m + 1) D hs, rfl⟩
  have hCspace' : C.space = PiecewiseLinear.simplicialMap D ψ '' B.space :=
    hCspace.trans (PiecewiseLinear.simplicialMap_eqOn_of_faces_subset D B
      (PiecewiseLinear.boundaryComplex_faces_subset (m + 1) D) ψ).image_eq.symm
  have htrace : A.space ∩ (PiecewiseLinear.boundaryComplex (n + 1) L).space = C.space := by
    rw [hAspace, hCspace']
    apply Subset.antisymm
    · rintro y ⟨⟨x, hx, rfl⟩, hxB⟩
      exact ⟨x, hproper.subset ⟨hx, hxB⟩, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨⟨x, PiecewiseLinear.boundaryComplex_space_subset (m + 1) D hx, rfl⟩, (hproper.superset hx).2⟩
  have hCbd : C.faces ⊆ (PiecewiseLinear.boundaryComplex (n + 1) L).faces := by
    intro s hs
    have hcent := PiecewiseLinear.centroid_mem_openSimplex_of_mem_faces C s hs
    have hxC := C.convexHull_subset_space hs (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull s hcent)
    exact PiecewiseLinear.mem_faces_of_mem_openSimplex_of_mem_space (PiecewiseLinear.boundaryComplex_faces_subset (n + 1) L)
      (hCL hs) hcent (htrace.superset hxC).2
  refine ⟨ψ, hψ, A, C, hAfinite, hCfinite, hAL, hCA, hCbd, ?_,
    hAspace, hCspace', htrace, hproper, hproj, hanchor⟩
  intro s hs
  rw [hAfaces]
  exact ⟨s, hs, rfl⟩

end DifferentialGeometry.Topology.Covering
