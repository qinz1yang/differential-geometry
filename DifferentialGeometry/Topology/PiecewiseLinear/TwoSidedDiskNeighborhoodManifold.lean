/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronIn
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPieceInTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralManifold
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDiskNeighborhood
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.PLManifoldTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldRelativeTopology

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem PLPieceIn.exists_restrict_of_isPolyhedralManifoldWithBoundary
    {m : ℕ} {Y N : Set X} (P : PLPieceIn E n X Y)
    (hN : IsPolyhedralManifoldWithBoundary (n := n) m N) (hNY : N ⊆ Y) :
    ∃ S : PLPieceIn E n X N,
      S.complex.space = P.complex.space ∩ P.map ⁻¹' N ∧ S.map = P.map ∧
        IsCombinatorialManifoldWithBoundary m S.complex := by
  obtain ⟨T, hT⟩ := hN
  let _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  have hg := T.piece.isPLHomeomorphOn_transition_of_subset P hNY
  have hQ : IsPolyhedron (P.complex.space ∩ P.map ⁻¹' N) := by
    rw [← hg.image_eq]
    exact T.piece.isPolyhedron_space.image_of_isPiecewiseAffineOn
      hg.isPiecewiseAffineOn hg.bijOn.injOn
  obtain ⟨S, hSspace, hSmap⟩ := P.exists_restrict_of_isPolyhedron hQ inter_subset_left
  let _ : Finite S.complex.faces := S.finite_faces.to_subtype
  have hS : IsCombinatorialManifoldWithBoundary m S.complex := by
    apply hT.of_isPLHomeomorphOn (f := Function.invFunOn P.map P.complex.space ∘ T.piece.map)
    rw [hSspace]
    exact hg
  have himage : P.map '' (P.complex.space ∩ P.map ⁻¹' N) = N := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy.2
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := P.bijOn.surjOn (hNY hx)
      exact ⟨y, ⟨hy, hx⟩, rfl⟩
  have h : ∃ S : PLPieceIn E n X (P.map '' (P.complex.space ∩ P.map ⁻¹' N)),
      S.complex.space = P.complex.space ∩ P.map ⁻¹' N ∧ S.map = P.map ∧
        IsCombinatorialManifoldWithBoundary m S.complex := ⟨S, hSspace, hSmap, hS⟩
  rwa [himage] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLBall_pair_inter_boundaryComplex_eq
    {K A : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifoldWithBoundary 3 A) (hAK : A.space ⊆ K.space)
    (hdis : Disjoint A.space (boundaryComplex 3 K).space) {D U : Set E}
    (hD : IsPLBall 2 D) (hDA : D ⊆ (boundaryComplex 3 A).space)
    (hU : U ∈ 𝓝ˢ[K.space] D) :
    ∃ C₁ C₂ : Set E, IsPLBall 3 C₁ ∧ IsPLBall 3 C₂ ∧
      C₁ ⊆ A.space ∧ C₂ ⊆ closure (K.space \ A.space) ∧ C₁ ⊆ U ∧ C₂ ⊆ U ∧
        C₁ ∩ (boundaryComplex 3 A).space = D ∧
          C₂ ∩ (boundaryComplex 3 A).space = D ∧ C₁ ∩ C₂ = D := by
  obtain ⟨R, hRfin, hR, hRspace⟩ :=
    hK.exists_isCombinatorialManifoldWithBoundary_closure_sdiff_of_disjoint_boundary hA hAK hdis
  let _ : Finite R.faces := hRfin.to_subtype
  have hRK : R.space ⊆ K.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hmeet : A.space ∩ R.space = (boundaryComplex 3 A).space := by
    rw [hRspace]
    exact inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary K A hK hA hAK hdis
  have hboundary : (boundaryComplex 3 A).space ⊆ (boundaryComplex 3 R).space := by
    rw [← hmeet]
    exact inter_space_complement_subset_boundaryComplex K A R hK hA hAK hR hRspace
  obtain ⟨C₁, _, hC₁, hC₁A, hC₁U, hC₁D, _⟩ :=
    hA.exists_isPLBall_inter_boundaryComplex_eq_subset hD hDA (nhdsSetWithin_mono_right hAK hU)
  obtain ⟨C₂, _, hC₂, hC₂R, hC₂U, hC₂D, _⟩ :=
    hR.exists_isPLBall_inter_boundaryComplex_eq_subset hD (hDA.trans hboundary)
      (nhdsSetWithin_mono_right hRK hU)
  have hC₂A : C₂.space ∩ (boundaryComplex 3 A).space = D := by
    apply Subset.antisymm
    · rintro x ⟨hx, hb⟩
      exact hC₂D.subset ⟨hx, hboundary hb⟩
    · intro x hx
      exact ⟨(hC₂D.symm.subset hx).1, hDA hx⟩
  refine ⟨C₁.space, C₂.space, hC₁, hC₂, hC₁A,
    hC₂R.trans hRspace.subset, hC₁U, hC₂U, hC₁D, hC₂A, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨hx₁, hx₂⟩
    exact hC₁D.subset ⟨hx₁, hmeet.subset ⟨hC₁A hx₁, hC₂R hx₂⟩⟩
  · intro x hx
    exact ⟨(hC₁D.symm.subset hx).1, (hC₂A.symm.subset hx).1⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLBall_pair_inter_frontier_eq
    (hdim : Module.finrank ℝ E = 3)
    {K A : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifoldWithBoundary 3 A) (hAK : A.space ⊆ interior K.space)
    {D U : Set E} (hD : IsPLBall 2 D) (hDA : D ⊆ frontier A.space) (hU : U ∈ 𝓝ˢ D) :
    ∃ C₁ C₂ : Set E, IsPLBall 3 C₁ ∧ IsPLBall 3 C₂ ∧
      C₁ ⊆ A.space ∧ C₂ ⊆ closure (K.space \ A.space) ∧ C₁ ⊆ U ∧ C₂ ⊆ U ∧
        C₁ ∩ frontier A.space = D ∧ C₂ ∩ frontier A.space = D ∧ C₁ ∩ C₂ = D := by
  have hfrontK := frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK
  have hfrontA := frontier_space_eq_boundaryComplex_space_of_finrank hdim A hA
  have hdis : Disjoint A.space (boundaryComplex 3 K).space := by
    rw [← hfrontK]
    exact disjoint_left.mpr fun _ hx hb => hb.2 (hAK hx)
  have hU' : U ∈ 𝓝ˢ[K.space] D := Filter.mem_inf_of_left hU
  simpa only [← hfrontA] using
    hK.exists_isPLBall_pair_inter_boundaryComplex_eq hA (hAK.trans interior_subset)
      hdis hD (hfrontA ▸ hDA) hU'

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

open Classical in
theorem PLPieceIn.exists_isPolyhedralBall_pair_inter_frontier_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {Y N D U : Set X} (P : PLPieceIn E 3 X Y)
    (hP : IsCombinatorialManifoldWithBoundary 3 P.complex)
    (hN : IsPolyhedralManifoldWithBoundary (n := 3) 3 N) (hNY : N ⊆ interior Y)
    (hD : IsPolyhedralBall (n := 3) 2 D) (hDN : D ⊆ frontier N) (hU : U ∈ 𝓝ˢ D) :
    ∃ C₁ C₂ : Set X, IsPolyhedralBall (n := 3) 3 C₁ ∧
      IsPolyhedralBall (n := 3) 3 C₂ ∧ C₁ ⊆ N ∧ C₂ ⊆ closure (Y \ N) ∧
        C₁ ⊆ U ∧ C₂ ⊆ U ∧ C₁ ∩ frontier N = D ∧
          C₂ ∩ frontier N = D ∧ C₁ ∩ C₂ = D := by
  let _ : Finite P.complex.faces := P.finite_faces.to_subtype
  have hNsub : N ⊆ Y := hNY.trans interior_subset
  obtain ⟨S, hSspace, hSmap, hS⟩ :=
    P.exists_restrict_of_isPolyhedralManifoldWithBoundary hN hNsub
  let _ : Finite S.complex.faces := S.finite_faces.to_subtype
  have hSK : S.complex.space ⊆ P.complex.space := hSspace.subset.trans inter_subset_left
  have hfront : frontier N = P.map '' (boundaryComplex 3 S.complex).space :=
    (S.frontier_eq_image_boundaryComplex (n := 2) hS).trans
      (congrArg (fun f => f '' (boundaryComplex 3 S.complex).space) hSmap)
  have hdis : Disjoint S.complex.space (boundaryComplex 3 P.complex).space :=
    disjoint_left.mpr fun x hx hb =>
      (P.mem_interior_iff_not_mem_boundaryComplex_space (n := 2) hP (hSK hx)).mp
        (hNY (hSspace.subset hx).2) hb
  let Q := P.complex.space ∩ P.map ⁻¹' D
  have hDN' : D ⊆ N := hDN.trans hN.isCompact.isClosed.frontier_subset
  have hDY : D ⊆ Y := hDN'.trans hNsub
  have hQball : IsPLBall 2 Q := hD.isPLBall_inter_preimage P hDY
  have hQB : Q ⊆ (boundaryComplex 3 S.complex).space := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hfront.subset (hDN hx.2)
    exact (P.bijOn.injOn (hSK (boundaryComplex_space_subset 3 S.complex hy)) hx.1 hyx) ▸ hy
  have hQimage : P.map '' Q = D := by
    refine Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, rfl⟩ := hx
      exact hy.2
    · obtain ⟨y, hy, rfl⟩ := P.bijOn.surjOn (hDY hx)
      exact ⟨y, ⟨hy, hx⟩, rfl⟩
  have hpair := hP.exists_isPLBall_pair_inter_boundaryComplex_eq (K := P.complex) (A := S.complex)
    (D := Q) hS hSK hdis hQball hQB
      (P.continuousOn.preimage_mem_nhdsSetWithin_of_mem_nhdsSet hU)
  obtain ⟨A, B, hA, hB, hAS, hBR, hAU, hBU, hABd, hBBd, hAB⟩ := hpair
  have hRK : closure (P.complex.space \ S.complex.space) ⊆ P.complex.space :=
    closure_minimal sdiff_subset P.isPolyhedron_space.isClosed
  have hAK := hAS.trans hSK
  have hBK := hBR.trans hRK
  have hBdK := (boundaryComplex_space_subset 3 S.complex).trans hSK
  have hAI₁ : P.map '' (A ∩ (boundaryComplex 3 S.complex).space) =
      P.map '' A ∩ P.map '' (boundaryComplex 3 S.complex).space :=
    P.bijOn.injOn.image_inter hAK hBdK
  have hAI₂ : P.map '' (B ∩ (boundaryComplex 3 S.complex).space) =
      P.map '' B ∩ P.map '' (boundaryComplex 3 S.complex).space :=
    P.bijOn.injOn.image_inter hBK hBdK
  have hAI₃ : P.map '' (A ∩ B) = P.map '' A ∩ P.map '' B :=
    P.bijOn.injOn.image_inter hAK hBK
  exact ⟨P.map '' A, P.map '' B,
    P.isPolyhedralBall_image (m := 3) hA hAK, P.isPolyhedralBall_image (m := 3) hB hBK,
    image_subset_iff.mpr fun y hy => (hSspace.subset (hAS hy)).2,
    (image_mono hBR).trans (((P.continuousOn.mono hRK).image_closure).trans
      (closure_mono fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨P.bijOn.mapsTo hy.1, fun hyN => hy.2 (hSspace.symm.subset ⟨hy.1, hyN⟩)⟩)),
    image_subset_iff.mpr hAU, image_subset_iff.mpr hBU,
    by rw [hfront, ← hAI₁, hABd, hQimage],
    by rw [hfront, ← hAI₂, hBBd, hQimage],
    by rw [← hAI₃, hAB, hQimage]⟩

open Classical in
theorem IsPolyhedralManifoldWithBoundary.exists_isPolyhedralBall_pair_inter_frontier_eq
    {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [HasGroupoid X (plGroupoid 3)]
    {N M D U : Set X} (hN : IsPolyhedralManifoldWithBoundary (n := 3) 3 N)
    (hNM : N ⊆ interior M) (hD : IsPolyhedralBall (n := 3) 2 D)
    (hDN : D ⊆ frontier N) (hU : U ∈ 𝓝ˢ D) :
    ∃ C₁ C₂ : Set X, IsPolyhedralBall (n := 3) 3 C₁ ∧
      IsPolyhedralBall (n := 3) 3 C₂ ∧ C₁ ⊆ N ∧ C₂ ⊆ closure (M \ N) ∧
        C₁ ⊆ U ∧ C₂ ⊆ U ∧ C₁ ∩ frontier N = D ∧
          C₂ ∩ frontier N = D ∧ C₁ ∩ C₂ = D := by
  let _ : Nonempty X := ⟨hD.nonempty.some⟩
  obtain ⟨Y, _, ⟨P, hP⟩, hNY, hYM⟩ :=
    exists_isPolyhedralManifoldWithBoundary_neighborhood (m := 2)
      hN.isCompact isOpen_interior hNM
  obtain ⟨C₁, C₂, h₁, h₂, h₁N, h₂Y, h₁U, h₂U, h₁D, h₂D, h₁₂⟩ :=
    P.piece.exists_isPolyhedralBall_pair_inter_frontier_eq hP hN hNY hD hDN hU
  exact ⟨C₁, C₂, h₁, h₂, h₁N,
    h₂Y.trans (closure_mono (sdiff_subset_sdiff_left (hYM.trans interior_subset))),
    h₁U, h₂U, h₁D, h₂D, h₁₂⟩

end DifferentialGeometry.Topology.PiecewiseLinear
