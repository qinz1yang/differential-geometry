/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.TwoSided
public import DifferentialGeometry.Topology.PiecewiseLinear.ComplementComponents
public import DifferentialGeometry.Topology.Connected.ComponentNeighborhood
public import DifferentialGeometry.Topology.Connected.LocalSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity
public import DifferentialGeometry.Topology.PiecewiseLinear.ComponentComplex
public import DifferentialGeometry.Topology.PiecewiseLinear.ExhaustionGeneral
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexNhdsWithin
public import DifferentialGeometry.Topology.PiecewiseLinear.PLManifoldTopology
public import Mathlib.Topology.Connected.LocallyConnected
public import DifferentialGeometry.Topology.SimplicialComplex.GeometricConnectivity
public import DifferentialGeometry.External.ClassificationOfSurfaces.Topology.InvarianceOfDomain
public import DifferentialGeometry.Topology.PiecewiseLinear.Triangulation
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPolyhedronTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexBallGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.StarComponents
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSurfaceComponentTopology

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifoldWithBoundary.exists_connected_neighborhood
    {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {C U : Set E}
    (hC : IsCompact C) (hconn : IsConnected C) (hCK : C ⊆ K.space)
    (hU : U ∈ 𝓝ˢ[K.space] C) :
    ∃ L : Geometry.SimplicialComplex ℝ E, L.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) L ∧ IsConnected L.space ∧
      L.space ⊆ K.space ∧ L.space ⊆ U ∧ ∀ x ∈ C, L.space ∈ 𝓝[K.space] x := by
  obtain ⟨O, hO, hCO, hOU⟩ := mem_nhdsSetWithin.mp hU
  obtain ⟨R, N, hR, hRfin, hNR, hN, hNO, hNnhds⟩ :=
    hK.exists_isSubdivision_neighborhood hC hCK hO hCO
  let _ : Finite N.faces := (hRfin.subset hNR).to_subtype
  let _ : LocallyConnectedSpace N.space := locallyConnectedSpace_space N
  have hNK : N.space ⊆ K.space := hR.space_eq ▸ space_mono_of_faces_subset hNR
  have hCN : C ⊆ N.space := fun x hx => mem_of_mem_nhdsWithin (hCK hx) (hNnhds x hx)
  obtain ⟨p, hp⟩ := hconn.nonempty
  let L := restrict N (connectedComponentIn N.space p)
  have hLN : L.space = connectedComponentIn N.space p := restrict_connectedComponentIn_space N p
  have hCL : C ⊆ connectedComponentIn N.space p :=
    hconn.isPreconnected.subset_connectedComponentIn hp hCN
  have hLsub : L.space ⊆ N.space := hLN ▸ connectedComponentIn_subset N.space p
  have hopen : IsOpen (((↑) : N.space → E) ⁻¹' connectedComponentIn N.space p) := by
    rw [connectedComponentIn_eq_image (hCN hp), Set.preimage_image_eq _ Subtype.val_injective]
    exact isOpen_connectedComponent
  refine ⟨L, restrict_faces_finite N _, hN.restrict_connectedComponentIn p,
    hLN.symm ▸ (isConnected_connectedComponentIn_iff.mpr (hCN hp)), hLsub.trans hNK,
    fun x hx => hOU ⟨hNO (hLsub hx), hNK (hLsub hx)⟩, ?_⟩
  intro x hx
  have hrel : L.space ∈ 𝓝[N.space] x := by
    rw [hLN]
    exact preimage_coe_mem_nhds_subtype.mp (hopen.mem_nhds (show
      (⟨x, hCN hx⟩ : N.space) ∈ ((↑) : N.space → E) ⁻¹'
        connectedComponentIn N.space p from hCL hx))
  have hle : 𝓝[K.space] x ≤ 𝓝[N.space] x :=
    le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (hNnhds x hx))
  exact hle hrel

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]

private theorem closure_component_mem_nhdsWithin {a p : E}
    (hp : p ∈ closure (connectedComponentIn (K.space \ L.space) a))
    (hpK : p ∈ K.space) (hpL : p ∉ L.space) :
    closure (connectedComponentIn (K.space \ L.space) a) ∈ 𝓝[K.space] p := by
  let _ : LocallyConnectedSpace K.space := locallyConnectedSpace_space K
  have hpA := (closure_connectedComponentIn_inter (K.space \ L.space) a).subset
    ⟨hp, hpK, hpL⟩
  have hopen := Topology.isOpen_preimage_connectedComponentIn_sdiff
    (N := K.space) (isPolyhedron_space L).isClosed a
  have hnhds : connectedComponentIn (K.space \ L.space) a ∈ 𝓝[K.space] p :=
    preimage_coe_mem_nhds_subtype.mp
      (hopen.mem_nhds (show (⟨p, hpK⟩ : K.space) ∈ ((↑) : K.space → E) ⁻¹'
        connectedComponentIn (K.space \ L.space) a from hpA))
  exact Filter.mem_of_superset hnhds subset_closure

open Classical in
private theorem exists_ball_pair_in_component_closure
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    {a b p : E} (hp : p ∈ L.space)
    (hdis : Disjoint (connectedComponentIn (K.space \ L.space) a)
      (connectedComponentIn (K.space \ L.space) b))
    (hmeet : closure (connectedComponentIn (K.space \ L.space) a) ∩
      closure (connectedComponentIn (K.space \ L.space) b) = L.space) :
    ∃ C D : Set E, IsPLBall 3 C ∧ IsPLBall 3 D ∧
      C ⊆ closure (connectedComponentIn (K.space \ L.space) a) ∧
      C ∈ 𝓝[closure (connectedComponentIn (K.space \ L.space) a)] p ∧ D ⊆ K.space ∧
      p ∈ C ∩ D ∧ IsPLBall 2 (C ∩ D) := by
  obtain ⟨W, -, hW, hWnhds, htrace, x, -, y, -, -, hcover, hX, hY, hclcover, hclmeet⟩ :=
    hK.exists_isPLBall_neighborhood_pair_sdiff hL hLK hp
      (fun hpB => disjoint_left.mp hB hp hpB) Filter.univ_mem
  have hWK : W ⊆ K.space := hW.trans inter_subset_left
  have hpW : p ∈ W := mem_of_mem_nhdsWithin (hLK hp) hWnhds
  have hXK : closure (connectedComponentIn (W \ L.space) x) ⊆ K.space :=
    (subset_union_left.trans hclcover.subset).trans hWK
  have hYK : closure (connectedComponentIn (W \ L.space) y) ⊆ K.space :=
    (subset_union_right.trans hclcover.subset).trans hWK
  have hpI := hclmeet.symm.subset ⟨hpW, hp⟩
  have hI : IsPLBall 2 (closure (connectedComponentIn (W \ L.space) x) ∩
      closure (connectedComponentIn (W \ L.space) y)) := hclmeet.symm ▸ htrace
  rcases Topology.local_component_closure_neighborhood (isPolyhedron_space K).isClosed
    hWK hWnhds hp hdis hmeet hcover hclmeet with ⟨hsub, hnhds⟩ | ⟨hsub, hnhds⟩
  · exact ⟨_, _, hX, hY, hsub, hnhds, hYK, hpI, hI⟩
  · exact ⟨_, _, hY, hX, hsub, hnhds, hXK, ⟨hpI.2, hpI.1⟩, by rwa [inter_comm]⟩

open Classical in
theorem isCombinatorialManifoldWithBoundary_of_space_eq_closure_connectedComponentIn_sdiff
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    {a b : E} (hdis : Disjoint (connectedComponentIn (K.space \ L.space) a)
      (connectedComponentIn (K.space \ L.space) b))
    (hmeet : closure (connectedComponentIn (K.space \ L.space) a) ∩
      closure (connectedComponentIn (K.space \ L.space) b) = L.space)
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : R.space = closure (connectedComponentIn (K.space \ L.space) a)) :
    IsCombinatorialManifoldWithBoundary 3 R := by
  have hRK : R.space ⊆ K.space := by
    rw [hR]
    exact closure_minimal ((connectedComponentIn_subset _ _).trans sdiff_subset)
      (isPolyhedron_space K).isClosed
  apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods R
  intro p hp
  by_cases hpL : p ∈ L.space
  · obtain ⟨C, D, hC, -, hsub, hnhds, -, -, -⟩ :=
      exists_ball_pair_in_component_closure hK hL hLK hB hpL hdis hmeet
    exact ⟨C, hC, by rwa [hR], by rwa [hR]⟩
  · have hRnhds : R.space ∈ 𝓝[K.space] p := by
      rw [hR]
      exact closure_component_mem_nhdsWithin (hR.subset hp) (hRK hp) hpL
    obtain ⟨C, hC, hsub, hnhds⟩ :=
      hK.exists_isPLBall_subset_of_mem_nhdsWithin (hRK hp) hRnhds
    exact ⟨C, hC, hsub.trans inter_subset_right, nhdsWithin_mono p hRK hnhds⟩

open Classical in
theorem boundaryComplex_space_of_space_eq_closure_connectedComponentIn_sdiff
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    {a b : E} (hdis : Disjoint (connectedComponentIn (K.space \ L.space) a)
      (connectedComponentIn (K.space \ L.space) b))
    (hmeet : closure (connectedComponentIn (K.space \ L.space) a) ∩
      closure (connectedComponentIn (K.space \ L.space) b) = L.space)
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : R.space = closure (connectedComponentIn (K.space \ L.space) a)) :
    (boundaryComplex 3 R).space = L.space ∪ (R.space ∩ (boundaryComplex 3 K).space) := by
  have hman := isCombinatorialManifoldWithBoundary_of_space_eq_closure_connectedComponentIn_sdiff
    hK hL hLK hB hdis hmeet R hR
  have hRK : R.space ⊆ K.space := by
    rw [hR]
    exact closure_minimal ((connectedComponentIn_subset _ _).trans sdiff_subset)
      (isPolyhedron_space K).isClosed
  apply Subset.antisymm
  · intro p hp
    have hpR := boundaryComplex_space_subset 3 R hp
    by_cases hpL : p ∈ L.space
    · exact Or.inl hpL
    · have hRnhds : R.space ∈ 𝓝[K.space] p := by
        rw [hR]
        exact closure_component_mem_nhdsWithin (hR.subset hpR) (hRK hpR) hpL
      exact Or.inr ⟨hpR, (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin
        K R hK hman hRK hpR hRnhds).mp hp⟩
  · rintro p (hpL | hpB)
    · obtain ⟨C, D, hC, hD, hsub, hnhds, hDK, hpI, hI⟩ :=
        exists_ball_pair_in_component_closure hK hL hLK hB hpL hdis hmeet
      obtain ⟨Q, hQfin, hQC⟩ := hC.isPolyhedron.exists_simplicialComplex
      let _ : Finite Q.faces := hQfin.to_subtype
      have hQ : IsPLBall 3 Q.space := hQC.symm ▸ hC
      have hQR : Q.space ⊆ R.space := by rwa [hQC, hR]
      have hQnhds : Q.space ∈ 𝓝[R.space] p := by rwa [hQC, hR]
      have hpQ : p ∈ Q.space := hQC.symm.subset hpI.1
      have hpB : p ∈ (boundaryComplex 3 Q).space :=
        hK.inter_subset_boundaryComplex_of_isPLBall Q hQ (hQR.trans hRK) hD hDK
          (by rwa [hQC]) ⟨hpQ, hpI.2⟩
      exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin R Q hman
        hQ.isCombinatorialManifoldWithBoundary hQR hpQ hQnhds).mp hpB
    · exact inter_boundaryComplex_space_subset_of_subset K R hK hman hRK hpB

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
private theorem local_separation_of_surface
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space) :
    ∀ p ∈ L.space, ∃ C ∈ 𝓝[K.space] p, C ⊆ K.space ∧
      ∃ A B : Set E, IsConnected A ∧ IsConnected B ∧ A ∪ B = C \ L.space ∧
        C ∩ L.space ⊆ closure A ∧ C ∩ L.space ⊆ closure B := by
  intro p hp
  obtain ⟨C, -, hCsub, hCnhds, -, a, ha, b, hb, -, hunion, -, -, -, hinter⟩ :=
    hK.exists_isPLBall_neighborhood_pair_sdiff hL hLK hp
      (fun hpB => disjoint_left.mp hB hp hpB) Filter.univ_mem
  exact ⟨C, hCnhds, hCsub.trans inter_subset_left,
    connectedComponentIn (C \ L.space) a, connectedComponentIn (C \ L.space) b,
    isConnected_connectedComponentIn_iff.mpr ha, isConnected_connectedComponentIn_iff.mpr hb,
    hunion, hinter.symm.subset.trans inter_subset_left, hinter.symm.subset.trans inter_subset_right⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.subset_closure_connectedComponentIn_sdiff_of_surface
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hconn : IsPreconnected L.space) {x : E}
    (hx : (L.space ∩ closure (connectedComponentIn (K.space \ L.space) x)).Nonempty) :
    L.space ⊆ closure (connectedComponentIn (K.space \ L.space) x) :=
  Topology.subset_closure_connectedComponentIn_of_local_separation hLK hconn
    (local_separation_of_surface hK hL hLK hB) hx

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_connectedComponentIn_pair_adjacent_to_surface
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hconn : IsConnected L.space) :
    ∃ a ∈ K.space \ L.space, ∃ b ∈ K.space \ L.space, ∀ x : E,
      (L.space ∩ closure (connectedComponentIn (K.space \ L.space) x)).Nonempty →
        connectedComponentIn (K.space \ L.space) x = connectedComponentIn (K.space \ L.space) a ∨
        connectedComponentIn (K.space \ L.space) x = connectedComponentIn (K.space \ L.space) b :=
  Topology.exists_connectedComponentIn_pair_of_local_separation hLK hconn
    (local_separation_of_surface hK hL hLK hB)

open Classical in
theorem
    IsCombinatorialManifoldWithBoundary.exists_connectedComponentIn_pair_sdiff_of_separating_surface
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hconnK : IsPreconnected K.space) (hconnL : IsConnected L.space)
    (hsep : ¬IsPreconnected (K.space \ L.space)) :
    ∃ a ∈ K.space \ L.space, ∃ b ∈ K.space \ L.space,
      let A := connectedComponentIn (K.space \ L.space) a
      let B := connectedComponentIn (K.space \ L.space) b
      Disjoint A B ∧ A ∪ B = K.space \ L.space ∧
      closure A ∪ closure B = K.space ∧ closure A ∩ closure B = L.space := by
  let : LocallyConnectedSpace K.space := locallyConnectedSpace_space K
  exact Topology.exists_connectedComponentIn_pair_sdiff_of_local_separation hconnK
    (isPolyhedron_space K).isClosed hconnL (isPolyhedron_space L).isClosed hLK
    (local_separation_of_surface hK hL hLK hB) hsep

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifoldWithBoundary.exists_connected_neighborhood_sdiff_not_isPreconnected
    {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {C U : Set E}
    (hC : IsCompact C) (hconn : IsConnected C) (hCK : C ⊆ K.space)
    (htwo : Topology.IsTwoSided (((↑) : K.space → E) ⁻¹' C))
    (hU : U ∈ 𝓝ˢ[K.space] C) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) N ∧ IsConnected N.space ∧
      N.space ⊆ K.space ∧ N.space ⊆ U ∧
      (∀ x ∈ C, N.space ∈ 𝓝[K.space] x) ∧ ¬IsPreconnected (N.space \ C) := by
  let S := ((↑) : K.space → E) ⁻¹' C
  obtain ⟨p, hp⟩ := hconn.nonempty
  let q : K.space := ⟨p, hCK hp⟩
  have hSconn : IsPreconnected S := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hCK]
    exact hconn.isPreconnected
  have hcomp : connectedComponentIn S q = S :=
    Subset.antisymm (connectedComponentIn_subset S q)
      (hSconn.subset_connectedComponentIn (show q ∈ S from hp) subset_rfl)
  obtain ⟨V, hV, hsep⟩ := htwo q hp
  change V ∈ 𝓝ˢ (connectedComponentIn S q) at hV
  change ∀ W ∈ 𝓝ˢ (connectedComponentIn S q), W ⊆ V → IsConnected W →
    ¬IsPreconnected (W \ connectedComponentIn S q) at hsep
  rw [hcomp] at hV hsep
  have hV' : ((↑) : K.space → E) '' V ∈ 𝓝ˢ[K.space] C := by
    have h := mem_nhdsSet_subtype_iff_nhdsSetWithin.mp hV
    rwa [Subtype.image_preimage_coe, inter_eq_right.mpr hCK] at h
  obtain ⟨N, hNfin, hN, hNconn, hNK, hNU, hNnhds⟩ :=
    hK.exists_connected_neighborhood hC hconn hCK (Filter.inter_mem hV' hU)
  let W := ((↑) : K.space → E) ⁻¹' N.space
  have hWnhds : W ∈ 𝓝ˢ S := mem_nhdsSet_iff_forall.mpr fun x hx =>
    preimage_coe_mem_nhds_subtype.mpr (hNnhds x hx)
  have hWV : W ⊆ V := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := (hNU hx).1
    exact Subtype.val_injective hxy ▸ hy
  have hWconn : IsConnected W := by
    refine ⟨?_, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    · obtain ⟨x, hx⟩ := hNconn.nonempty
      exact ⟨⟨x, hNK hx⟩, hx⟩
    · rw [Subtype.image_preimage_coe, inter_eq_right.mpr hNK]
      exact hNconn.isPreconnected
  refine ⟨N, hNfin, hN, hNconn, hNK, hNU.trans inter_subset_right, hNnhds, ?_⟩
  intro hpre
  apply hsep W hWnhds hWV hWconn
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  change IsPreconnected (((↑) : K.space → E) ''
    (((↑) : K.space → E) ⁻¹' (N.space \ C)))
  rwa [Subtype.image_preimage_coe, inter_eq_right.mpr (sdiff_subset.trans hNK)]

namespace IsCombinatorialManifoldWithBoundary

open Classical in
theorem
    exists_neighborhood_connectedComponentIn_pair_sdiff_of_twoSided
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hconn : IsConnected L.space)
    (htwo : Topology.IsTwoSided (((↑) : K.space → E) ⁻¹' L.space))
    {U : Set E} (hU : U ∈ 𝓝ˢ[K.space] L.space) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 N ∧ IsConnected N.space ∧
      N.space ⊆ K.space ∧ N.space ⊆ U ∧ L.space ⊆ N.space ∧
      (∀ x ∈ L.space, N.space ∈ 𝓝[K.space] x) ∧
      Disjoint L.space (boundaryComplex 3 N).space ∧
      ∃ a ∈ N.space \ L.space, ∃ b ∈ N.space \ L.space,
        let A := connectedComponentIn (N.space \ L.space) a
        let B := connectedComponentIn (N.space \ L.space) b
        Disjoint A B ∧ A ∪ B = N.space \ L.space ∧
        closure A ∪ closure B = N.space ∧ closure A ∩ closure B = L.space := by
  obtain ⟨N, hNfin, hN, hNconn, hNK, hNU, hNnhds, hsep⟩ :=
    hK.exists_connected_neighborhood_sdiff_not_isPreconnected
      (isPolyhedron_space L).isCompact hconn hLK htwo hU
  let _ : Finite N.faces := hNfin.to_subtype
  have hLN : L.space ⊆ N.space := fun x hx => mem_of_mem_nhdsWithin (hLK hx) (hNnhds x hx)
  have hBN : Disjoint L.space (boundaryComplex 3 N).space := by
    apply disjoint_left.mpr
    intro x hx hxB
    exact disjoint_left.mp hB hx
      ((mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K N hK hN hNK
        (hLN hx) (hNnhds x hx)).mp hxB)
  exact ⟨N, hNfin, hN, hNconn, hNK, hNU, hLN, hNnhds, hBN,
    hN.exists_connectedComponentIn_pair_sdiff_of_separating_surface hL hLN hBN
      hNconn.isPreconnected hconn hsep⟩

end IsCombinatorialManifoldWithBoundary

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_neighborhood_manifold_pair_of_twoSided
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hconn : IsConnected L.space)
    (htwo : Topology.IsTwoSided (((↑) : K.space → E) ⁻¹' L.space))
    {U : Set E} (hU : U ∈ 𝓝ˢ[K.space] L.space) :
    ∃ N A B : Geometry.SimplicialComplex ℝ E,
      N.faces.Finite ∧ A.faces.Finite ∧ B.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 N ∧ IsCombinatorialManifoldWithBoundary 3 A ∧
      IsCombinatorialManifoldWithBoundary 3 B ∧
      IsConnected N.space ∧ IsConnected A.space ∧ IsConnected B.space ∧
      N.space ⊆ K.space ∧ N.space ⊆ U ∧
      (∀ x ∈ L.space, N.space ∈ 𝓝[K.space] x) ∧
      Disjoint L.space (boundaryComplex 3 N).space ∧
      A.space ∪ B.space = N.space ∧ A.space ∩ B.space = L.space ∧
      (boundaryComplex 3 A).space = L.space ∪ (A.space ∩ (boundaryComplex 3 N).space) ∧
      (boundaryComplex 3 B).space = L.space ∪ (B.space ∩ (boundaryComplex 3 N).space) := by
  obtain ⟨N, hNfin, hN, hNconn, hNK, hNU, hLN, hNnhds, hBN,
    a, ha, b, hb, hdis, hcover, hclcover, hclmeet⟩ :=
    hK.exists_neighborhood_connectedComponentIn_pair_sdiff_of_twoSided hL hLK hB hconn htwo hU
  let _ : Finite N.faces := hNfin.to_subtype
  obtain ⟨A, hAfin, hAspace⟩ :=
    (isPolyhedron_closure_connectedComponentIn_sdiff_of_subset N L hLN a).exists_simplicialComplex
  obtain ⟨B, hBfin, hBspace⟩ :=
    (isPolyhedron_closure_connectedComponentIn_sdiff_of_subset N L hLN b).exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hclmeet' : closure (connectedComponentIn (N.space \ L.space) b) ∩
      closure (connectedComponentIn (N.space \ L.space) a) = L.space := by
    rwa [inter_comm]
  have hA := isCombinatorialManifoldWithBoundary_of_space_eq_closure_connectedComponentIn_sdiff
    hN hL hLN hBN hdis hclmeet A hAspace
  have hB := isCombinatorialManifoldWithBoundary_of_space_eq_closure_connectedComponentIn_sdiff
    hN hL hLN hBN hdis.symm hclmeet' B hBspace
  refine ⟨N, A, B, hNfin, hAfin, hBfin, hN, hA, hB, hNconn,
    ?_, ?_, hNK, hNU, hNnhds, hBN, ?_, ?_, ?_, ?_⟩
  · rw [hAspace]
    exact (isConnected_connectedComponentIn_iff.mpr ha).closure
  · rw [hBspace]
    exact (isConnected_connectedComponentIn_iff.mpr hb).closure
  · rwa [hAspace, hBspace]
  · rwa [hAspace, hBspace]
  · exact boundaryComplex_space_of_space_eq_closure_connectedComponentIn_sdiff
      hN hL hLN hBN hdis hclmeet A hAspace
  · exact boundaryComplex_space_of_space_eq_closure_connectedComponentIn_sdiff
      hN hL hLN hBN hdis.symm hclmeet' B hBspace
end DifferentialGeometry.Topology.PiecewiseLinear
