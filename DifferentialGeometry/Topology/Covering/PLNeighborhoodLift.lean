/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Covering.PLBoundaryLift
public import DifferentialGeometry.Topology.PiecewiseLinear.RelativeSimplexBoundaryNeighborhood

@[expose] public section

open Set Topology

noncomputable local instance PLNeighborhoodLift.euclideanDecidableEq (N : ℕ) :
    DecidableEq (EuclideanSpace ℝ (Fin N)) := Classical.decEq _

namespace DifferentialGeometry.Topology.Covering

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X]

open Classical in
theorem exists_simplicialMap_lift_derivedNeighborhood
    (K : Geometry.SimplicialComplex ℝ E) (p : X → K.space)
    [Finite K.faces] [Finite (PiecewiseLinear.coveringVertex K p)]
    {n m : ℕ} (hK : PiecewiseLinear.IsCombinatorialManifoldWithBoundary (n + 1) K)
    (D : Geometry.SimplicialComplex ℝ F) [Finite D.faces] (hD : PiecewiseLinear.IsPLBall (m + 1) D.space)
    (φ : F → E) (hφ : ∀ s ∈ D.faces, s.image φ ∈ K.faces)
    (hboundary : D.space ∩ PiecewiseLinear.simplicialMap D φ ⁻¹' (PiecewiseLinear.boundaryComplex (n + 1) K).space =
      (PiecewiseLinear.boundaryComplex (m + 1) D).space)
    (hp : IsCoveringMap p) (x₀ : D.space) (e₀ : X)
    (h₀ : p e₀ = ⟨PiecewiseLinear.simplicialMap D φ x₀, PiecewiseLinear.simplicialMap_mapsTo D K φ hφ x₀.2⟩)
    {V : Set E} (hV : V ∈ 𝓝ˢ[(PiecewiseLinear.boundaryComplex (n + 1) K).space]
      (PiecewiseLinear.simplicialMap D φ '' (PiecewiseLinear.boundaryComplex (m + 1) D).space)) :
    ∃ (ψ : F → EuclideanSpace ℝ (Fin (Nat.card (PiecewiseLinear.coveringVertex K p))))
      (hψ : ∀ s ∈ D.faces, s.image ψ ∈ (PiecewiseLinear.coveringComplex K p).faces)
      (A C : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (Nat.card (PiecewiseLinear.coveringVertex K p)))))
      (T : PiecewiseLinear.DerivedNeighborhoodTriangulation (PiecewiseLinear.coveringComplex K p) A),
      A.faces ⊆ (PiecewiseLinear.coveringComplex K p).faces ∧ C.faces ⊆ A.faces ∧
      (∀ s ∈ D.faces, s.image ψ ∈ A.faces) ∧
      A.space = PiecewiseLinear.simplicialMap D ψ '' D.space ∧
      C.space = PiecewiseLinear.simplicialMap D ψ '' (PiecewiseLinear.boundaryComplex (m + 1) D).space ∧
      PiecewiseLinear.IsCombinatorialManifoldWithBoundary (n + 1) T.complex ∧
      C.faces ⊆ (PiecewiseLinear.boundaryComplex (n + 1) T.complex).faces ∧
      A.space ∩ (PiecewiseLinear.boundaryComplex (n + 1) T.complex).space = C.space ∧
      D.space ∩ PiecewiseLinear.simplicialMap D ψ ⁻¹' (PiecewiseLinear.boundaryComplex (n + 1) T.complex).space =
        (PiecewiseLinear.boundaryComplex (m + 1) D).space ∧
      MapsTo (PiecewiseLinear.coveringBaseMap K p)
        (PiecewiseLinear.derivedNeighborhood (PiecewiseLinear.boundaryComplex (n + 1) T.complex) C).space V ∧
      EqOn (PiecewiseLinear.coveringBaseMap K p ∘ PiecewiseLinear.simplicialMap D ψ) (PiecewiseLinear.simplicialMap D φ) D.space ∧
      PiecewiseLinear.coveringSpaceHomeomorph K p hp
        ⟨PiecewiseLinear.simplicialMap D ψ x₀, PiecewiseLinear.simplicialMap_mapsTo D (PiecewiseLinear.coveringComplex K p) ψ hψ x₀.2⟩ = e₀ := by
  obtain ⟨ψ, hψ, A, C, -, -, hAL, hCA, -, hfaces, hAspace, hCspace,
    htrace, hproper, hproj, hanchor⟩ :=
    exists_simplicialMap_lift_image_subcomplexes K p hK D hD φ hφ hboundary hp x₀ e₀ h₀
  let L := PiecewiseLinear.coveringComplex K p
  let q := PiecewiseLinear.coveringBaseMap K p
  let _ : Finite L.faces := (PiecewiseLinear.coveringComplex_faces_finite K p).to_subtype
  have hL := PiecewiseLinear.isCombinatorialManifoldWithBoundary_coveringComplex K p hp hK
  have hq := isPiecewiseAffineOn_coveringBaseMap K p
  have hpre := hq.preimage_boundaryComplex_eq_of_isCoveringMap L K hL hK
    (coveringBaseMap_mapsTo K p) (isCoveringMap_coveringBaseMap_restrict K p hp)
  have hVlift := hq.continuousOn.preimage_mem_nhdsSetWithin hV
  rw [hpre] at hVlift
  have hCsub : C.space ⊆ L.space ∩ q ⁻¹'
      (PiecewiseLinear.simplicialMap D φ '' (PiecewiseLinear.boundaryComplex (m + 1) D).space) := by
    rw [hCspace]
    rintro y ⟨x, hx, rfl⟩
    have hxD := PiecewiseLinear.boundaryComplex_space_subset (m + 1) D hx
    exact ⟨PiecewiseLinear.simplicialMap_mapsTo D L ψ hψ hxD, x, hx, (hproj hxD).symm⟩
  have hVC : q ⁻¹' V ∈ 𝓝ˢ[(PiecewiseLinear.boundaryComplex (n + 1) L).space] C.space :=
    nhdsSetWithin_mono_left hCsub hVlift
  obtain ⟨T, hCT, hsmall⟩ := hL.exists_derivedNeighborhoodTriangulation_boundary_mem
    L A C hAL hCA htrace hVC
  have htraceT : A.space ∩ (PiecewiseLinear.boundaryComplex (n + 1) T.complex).space = C.space :=
    (T.inter_boundaryComplex_space hL hAL).trans htrace
  have hproperT : D.space ∩ PiecewiseLinear.simplicialMap D ψ ⁻¹' (PiecewiseLinear.boundaryComplex (n + 1) T.complex).space =
      (PiecewiseLinear.boundaryComplex (m + 1) D).space := by
    rw [← hproper]
    ext x
    apply and_congr_right
    intro hx
    exact T.mem_boundaryComplex_iff hL hAL (hAspace.symm ▸ mem_image_of_mem _ hx)
  exact ⟨ψ, hψ, A, C, T, hAL, hCA, hfaces, hAspace, hCspace,
    T.isCombinatorialManifoldWithBoundary hL, hCT, htraceT, hproperT,
    fun _ hx => (hsmall hx).2, hproj, hanchor⟩

end DifferentialGeometry.Topology.Covering
