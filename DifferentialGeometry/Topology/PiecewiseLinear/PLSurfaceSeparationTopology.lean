/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.TwoSidedNeighborhood
public import Mathlib.Data.Nat.Find
public import DifferentialGeometry.Topology.Connected.SeparatingComponent
public import DifferentialGeometry.Topology.Connected.SeparatorLocation
public import DifferentialGeometry.Topology.Homology.BettiNumber
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsAnnularSplitBall
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusDiskLocalization

public section

section EuclideanSurfaceOrientation

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.isOrientable_of_finrank_eq_three
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hdim : Module.finrank ℝ E = 3)
    (hconn : IsConnected L.space) : IsOrientable 2 L := by
  obtain ⟨T, hT, hTcard, hLT⟩ := exists_affineIndependent_openSimplex_superset 3 hdim
    (isPolyhedron_space L).isCompact.isBounded
  let K := simplexComplex T hT
  let _ : Finite K.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hKspace : K.space = convexHull ℝ (T : Set E) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hKball : IsPLBall 3 K.space := hKspace.symm ▸
    isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hK := hKball.isCombinatorialManifoldWithBoundary
  have hint : interior K.space = Analysis.Convex.openSimplex T := by
    rw [hKspace, interior_convexHull_eq_openSimplex hT (by omega)]
  have hLint : L.space ⊆ interior K.space := hLT.trans hint.symm.subset
  have hLK : L.space ⊆ K.space := hLint.trans interior_subset
  have hLB : Disjoint L.space (boundaryComplex 3 K).space := by
    apply disjoint_left.mpr
    intro x hxL hxB
    apply Set.disjoint_left.mp disjoint_interior_frontier (hLint hxL)
    rwa [frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK]
  have htwoAmbient : DifferentialGeometry.Topology.IsTwoSided L.space :=
    hL.isTwoSided L hdim hconn
  have htwo : DifferentialGeometry.Topology.IsTwoSided
      (((↑) : K.space → E) ⁻¹' L.space) :=
    htwoAmbient.preimage_of_isInducing Topology.IsEmbedding.subtypeVal.isInducing (by
      rw [Subtype.range_val]
      exact subset_interior_iff_mem_nhdsSet.mp hLint)
  obtain ⟨N, A, B, hNfin, hAfin, hBfin, hN, hA, hB, hNconn, hAconn, hBconn,
    hNK, hNU, hNnhds, hNB, hAB, hABinter, hboundaryA, hboundaryB⟩ :=
    hK.exists_neighborhood_manifold_pair_of_twoSided hL hLK hLB hconn htwo
      (U := univ) Filter.univ_mem
  let _ : Finite N.faces := hNfin.to_subtype
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hAN : A.space ⊆ N.space := by
    intro x hx
    rw [← hAB]
    exact Or.inl hx
  have hAT : A.space ⊆ convexHull ℝ (T : Set E) := by
    rw [← hKspace]
    exact hAN.trans hNK
  have hAo : IsOrientable 3 A :=
    isOrientable_of_space_subset_convexHull A hA T hTcard hAT
  let D := boundaryComplex 3 A
  let _ : Finite D.faces := (boundaryComplex_faces_finite 3 A).to_subtype
  have hD : IsCombinatorialManifold 2 D := isCombinatorialManifold_boundaryComplex A hA
  have hDo : IsOrientable 2 D := hAo.boundary A hA
  have hLD : L.space ⊆ D.space := by
    rw [show D.space = L.space ∪ (A.space ∩ (boundaryComplex 3 N).space) from hboundaryA]
    exact subset_union_left
  obtain ⟨R, hR, hRfin, hRL⟩ := exists_isSubdivision_restrict_isSubdivision D L hLD
  let _ : Finite R.faces := hRfin.to_subtype
  let C := restrict R L.space
  let _ : Finite C.faces := (restrict_faces_finite R L.space).to_subtype
  have hRman : IsCombinatorialManifold 2 R := hD.of_isSubdivision hR
  have hCman : IsCombinatorialManifold 2 C := hL.of_isSubdivision hRL
  have hRo : IsOrientable 2 R := hDo.subdivision hD.isCombinatorialManifoldWithBoundary hR
  have hCo : IsOrientable 2 C := IsOrientable.of_le R C (restrict_faces_subset R L.space)
    hRman.isCombinatorialManifoldWithBoundary hCman.isCombinatorialManifoldWithBoundary hRo
  exact hCo.of_isSubdivision hL.isCombinatorialManifoldWithBoundary hRL

open Classical in
theorem IsCombinatorialManifold.isOrientable_euclidean_three
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hconn : IsConnected L.space) :
    IsOrientable 2 L := by
  exact hL.isOrientable_of_finrank_eq_three L (by simp) hconn

end DifferentialGeometry.Topology.PiecewiseLinear
end EuclideanSurfaceOrientation

section SeparatingSurface

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isCombinatorialManifoldWithBoundary_neighborhood {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {C U : Set E}
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) N ∧
      C ⊆ interior N.space ∧ N.space ⊆ U := by
  obtain ⟨T, hT, hTcard, hCT⟩ :=
    exists_affineIndependent_openSimplex_superset (n + 1) hdim hC.isBounded
  let K := simplexComplex T hT
  let _ : Finite K.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hKspace : K.space = convexHull ℝ (T : Set E) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hKball : IsPLBall (n + 1) K.space := hKspace.symm ▸
    isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hint : interior K.space = Analysis.Convex.openSimplex T := by
    rw [hKspace, interior_convexHull_eq_openSimplex hT (by omega)]
  have hCK : C ⊆ interior K.space := hCT.trans hint.symm.subset
  obtain ⟨R, N, -, hRfin, hNR, hN, hNU, hnhds⟩ :=
    hKball.isCombinatorialManifoldWithBoundary.exists_isSubdivision_neighborhood
      hC (hCK.trans interior_subset) hU hCU
  refine ⟨N, hRfin.subset hNR, hN, ?_, hNU⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  have h := hnhds x hx
  rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (hCK hx))] at h

open Classical in
theorem exists_connected_separating_surface
    (hdim : Module.finrank ℝ E = 3) {A B U : Set E}
    (hA : IsCompact A) (hAc : IsConnected A) (hB : IsClosed B) (hBc : IsConnected B)
    (hAB : Disjoint A B) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ (L : Geometry.SimplicialComplex ℝ E) (hLfin : L.faces.Finite),
      letI := hLfin.to_subtype
      IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧
      IsOrientable 2 L ∧ IsTwoSided L.space ∧
      L.space ⊆ U ∧ Separates L.space A B := by
  obtain ⟨N, hNfin, hN, hAN, hNU⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim hA
      (hU.inter hB.isOpen_compl) (fun x hx => ⟨hAU hx, disjoint_left.mp hAB hx⟩)
  let _ : Finite N.faces := hNfin.to_subtype
  let D := boundaryComplex 3 N
  let _ : Finite D.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  let _ : Finite (ConnectedComponents D.space) := finite_connectedComponents_space D
  have hD : IsCombinatorialManifold 2 D := isCombinatorialManifold_boundaryComplex N hN
  have hfront : frontier N.space = D.space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN
  have hsep : Separates D.space A B := by
    rw [← hfront]
    apply separates_frontier hAN
    rw [(isPolyhedron_space N).isClosed.isOpen_compl.interior_eq]
    exact fun x hxB hxN => (hNU hxN).2 hxB
  obtain ⟨p, hp, hsep⟩ := exists_separating_component
    (isPolyhedron_space D).isClosed hAc hBc hsep
  let L := restrict D (connectedComponentIn D.space p)
  let _ : Finite L.faces := (restrict_faces_finite D _).to_subtype
  have hLspace : L.space = connectedComponentIn D.space p :=
    restrict_connectedComponentIn_space D p
  have hL : IsCombinatorialManifold 2 L := hD.restrict_connectedComponentIn p
  have hLc : IsConnected L.space :=
    hLspace.symm ▸ isConnected_connectedComponentIn_iff.mpr hp
  refine ⟨L, Set.toFinite _, hL, hLc, hL.isOrientable_of_finrank_eq_three L hdim hLc,
    hL.isTwoSided L hdim hLc, ?_, hLspace.symm ▸ hsep⟩
  intro x hx
  have hxD := connectedComponentIn_subset D.space p (hLspace ▸ hx)
  rw [← hfront] at hxD
  exact (hNU ((isPolyhedron_space N).isClosed.frontier_subset hxD)).1

open Classical in
theorem exists_connected_separating_surface_bettiOne_min
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ F = 3) {A B U : Set F}
    (hA : IsCompact A) (hAc : IsConnected A) (hB : IsClosed B) (hBc : IsConnected B)
    (hAB : Disjoint A B) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ (L : Geometry.SimplicialComplex ℝ F) (hLfin : L.faces.Finite),
      letI := hLfin.to_subtype
      IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧
      IsOrientable 2 L ∧ IsTwoSided L.space ∧ L.space ⊆ U ∧ Separates L.space A B ∧
      ∀ (M : Geometry.SimplicialComplex ℝ F), M.faces.Finite →
        IsCombinatorialManifold 2 M → IsConnected M.space → M.space ⊆ U →
        Separates M.space A B → Homology.bettiOne L.space ≤ Homology.bettiOne M.space := by
  let P : ℕ → Prop := fun n => ∃ L : Geometry.SimplicialComplex ℝ F,
    L.faces.Finite ∧ IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧
      L.space ⊆ U ∧ Separates L.space A B ∧ Homology.bettiOne L.space = n
  obtain ⟨L, hLfin, hL, hLc, -, -, hLU, hLsep⟩ :=
    exists_connected_separating_surface hdim hA hAc hB hBc hAB hU hAU
  have hP : ∃ n, P n := ⟨Homology.bettiOne L.space, L, hLfin, hL, hLc, hLU, hLsep, rfl⟩
  obtain ⟨N, hNfin, hN, hNc, hNU, hNsep, hNβ⟩ := Nat.find_spec hP
  let _ : Finite N.faces := hNfin.to_subtype
  refine ⟨N, hNfin, hN, hNc, hN.isOrientable_of_finrank_eq_three N hdim hNc,
    hN.isTwoSided N hdim hNc, hNU, hNsep, ?_⟩
  intro M hMfin hM hMc hMU hMsep
  rw [hNβ]
  exact Nat.find_min' hP ⟨M, hMfin, hM, hMc, hMU, hMsep, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end SeparatingSurface

section PrismLateralCircleSides

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem isPLSphere_stdSimplex_prism_boundary :
    IsPLSphere 2 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ∪
      stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  have h := IsPLBall.isPLSphere_prism_boundary (D := Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
    (r := id) (isPLBall_stdSimplex 2)
    (isPLHomeomorphOn_id_of_isHPolytope (isHPolytope_stdSimplex (Fin 3)))
    (by norm_num : (0 : ℝ) < 1)
  simpa using h

theorem exists_isPLHomeomorphOn_lateral_side_of_disk_decomposition
    {K D D' : Set ((Fin 3 → ℝ) × ℝ)} (hKA : K ⊆ stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)
    (hDD' : D ∪ D' = Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ∪
      stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
    (hDI : D ∩ D' = K) {f' : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ}
    (hf' : IsPLHomeomorphOn f' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D') (hf'b : f' '' stdSimplexBoundary 2 = K)
    {c c' : ℝ} (hcc : c = 0 ∧ c' = 1 ∨ c = 1 ∧ c' = 0)
    (hc : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c} : Set ℝ) ⊆ D)
    (hc' : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c'} : Set ℝ) ⊆ D') :
    ∃ ψ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ,
      IsPLHomeomorphOn ψ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (D ∩ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ stdSimplexBoundary 2, ψ (x, c) = (x, c)) ∧
      ψ '' (stdSimplexBoundary 2 ×ˢ {c'}) = K := by
  set A := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 with hAdef
  set Sg := Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ∪ A with hSgdef
  have hSig : IsPLSphere 2 Sg := isPLSphere_stdSimplex_prism_boundary
  have hΔ : IsPLBall 2 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) := isPLBall_stdSimplex 2
  have hΔpoly : IsPolyhedron (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) := hΔ.isPolyhedron
  let _ : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have hBpoly : IsPolyhedron (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPolyhedron_space _
  have hApoly : IsPolyhedron A := hBpoly.prod isHPolytope_Icc.isPolyhedron
  have hASg : A ⊆ Sg := subset_union_right
  have hpair : ({0, 1} : Set ℝ) = {c, c'} := by
    rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pair_comm 0 1
  have hcI : c ∈ Icc (0 : ℝ) 1 := by
    rcases hcc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hc'I : c' ∈ Icc (0 : ℝ) 1 := by
    rcases hcc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hcK : c ∉ Ioo (0 : ℝ) 1 := by
    rcases hcc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hcc' : c ≠ c' := by
    rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hEc : IsPLBall 2 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c} : Set ℝ)) :=
    hΔ.of_isPLHomeomorphOn (hΔpoly.isPLHomeomorphOn_prod_const c)
  have hιc' := hΔpoly.isPLHomeomorphOn_prod_const c'
  have hEc' : IsPLBall 2 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c'} : Set ℝ)) := hΔ.of_isPLHomeomorphOn hιc'
  have hEcSg : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c} : Set ℝ) ⊆ Sg := by
    intro y hy
    refine Or.inl ⟨hy.1, ?_⟩
    rw [hpair]
    exact Or.inl hy.2
  have hEc'Sg : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c'} : Set ℝ) ⊆ Sg := by
    intro y hy
    refine Or.inl ⟨hy.1, ?_⟩
    rw [hpair]
    exact Or.inr hy.2
  have hEcK : Disjoint (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c} : Set ℝ)) K := by
    refine disjoint_left.mpr fun y hy hyK => hcK ?_
    have h : y.2 = c := hy.2
    rw [← h]
    exact (hKA hyK).2
  have hEE : Disjoint (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c} : Set ℝ))
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c'} : Set ℝ)) := by
    refine disjoint_left.mpr fun y hy hy' => hcc' ?_
    have h : y.2 = c := hy.2
    have h' : y.2 = c' := hy'.2
    exact h.symm.trans h'
  have hD'Sg : D' ⊆ Sg := by
    rw [← hDD']
    exact subset_union_right
  have hKA' : K ⊆ A := fun y hy => ⟨(hKA hy).1, Ioo_subset_Icc_self (hKA hy).2⟩
  have hKSg : K ⊆ Sg := hKA'.trans hASg
  have hdis0 : Disjoint (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c} : Set ℝ)) D' := by
    refine disjoint_left.mpr fun y hy hyD' => disjoint_left.mp hEcK hy ?_
    rw [← hDI]
    exact ⟨hc hy, hyD'⟩
  obtain ⟨Φ, hΦ, hΦid, hΦD'⟩ := exists_isPLHomeomorphOn_map_disk_pair_eqOn_disk hSig hSig hEc
    hEcSg ⟨f', hf'⟩ hD'Sg hdis0 hEc' hEc'Sg hEE hEc.isPolyhedron.isPLHomeomorphOn_id hEcSg
  have hΦD'pl : IsPLHomeomorphOn Φ D' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c'} : Set ℝ)) := by
    have h := hΦ.restrict (IsPLBall.isPolyhedron ⟨f', hf'⟩) hD'Sg
    rwa [hΦD'] at h
  have hrim : Φ '' K = stdSimplexBoundary 2 ×ˢ ({c'} : Set ℝ) := by
    have h := IsPLHomeomorphOn.image_image_stdSimplexBoundary hf' hιc' hΦD'pl
    rw [hf'b] at h
    rw [h, prod_singleton]
  have hψ : IsPLHomeomorphOn (Function.invFunOn Φ Sg) Sg Sg := hΦ.symm
  have himg : Function.invFunOn Φ Sg '' A = D ∩ A := by
    apply Subset.antisymm
    · rintro _ ⟨z, hzA, rfl⟩
      have hySg : Function.invFunOn Φ Sg z ∈ Sg := hψ.bijOn.mapsTo (hASg hzA)
      have hΦy : Φ (Function.invFunOn Φ Sg z) = z := hΦ.bijOn.invOn_invFunOn.2 (hASg hzA)
      have hyD : Function.invFunOn Φ Sg z ∈ D := by
        by_contra hyD
        have hyD' : Function.invFunOn Φ Sg z ∈ D' := by
          have h : Function.invFunOn Φ Sg z ∈ D ∪ D' := by
            rw [hDD']
            exact hySg
          exact Or.resolve_left h hyD
        have hzE : z ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c'} : Set ℝ) := by
          rw [← hΦD', ← hΦy]
          exact mem_image_of_mem Φ hyD'
        have hzrim : z ∈ stdSimplexBoundary 2 ×ˢ ({c'} : Set ℝ) := ⟨hzA.1, hzE.2⟩
        rw [← hrim] at hzrim
        obtain ⟨k, hk, hkz⟩ := hzrim
        have hky := hΦ.bijOn.injOn (hKSg hk) hySg (hkz.trans hΦy.symm)
        have hkD : k ∈ D ∩ D' := by
          rw [hDI]
          exact hk
        exact hyD (hky ▸ hkD.1)
      refine ⟨hyD, ?_⟩
      rcases (show Function.invFunOn Φ Sg z ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ∪ A
          from hySg) with ⟨hyΔ, hy01⟩ | hyA
      · rw [hpair] at hy01
        rcases hy01 with h | h
        · have hfix := hΦid (show Function.invFunOn Φ Sg z ∈
            Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c} : Set ℝ) from ⟨hyΔ, h⟩)
          rw [id_eq, hΦy] at hfix
          rw [← hfix]
          exact hzA
        · have hyK : Function.invFunOn Φ Sg z ∈ D ∩ D' := ⟨hyD, hc' ⟨hyΔ, h⟩⟩
          rw [hDI] at hyK
          exact hKA' hyK
      · exact hyA
    · rintro y ⟨hyD, hyA⟩
      have hySg : y ∈ Sg := hASg hyA
      have hΦySg : Φ y ∈ Sg := hΦ.bijOn.mapsTo hySg
      refine ⟨Φ y, ?_, hΦ.bijOn.invOn_invFunOn.1 hySg⟩
      rcases (show Φ y ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ∪ A from hΦySg) with
        ⟨hΦyΔ, hΦy01⟩ | hΦyA
      · rw [hpair] at hΦy01
        rcases hΦy01 with h | h
        · have hfix := hΦid (show Φ y ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c} : Set ℝ) from ⟨hΦyΔ, h⟩)
          rw [id_eq] at hfix
          have hyy := hΦ.bijOn.injOn (hΦ.bijOn.mapsTo hySg) hySg hfix
          rw [hyy]
          exact hyA
        · have hmem : Φ y ∈ Φ '' D' := by
            rw [hΦD']
            exact ⟨hΦyΔ, h⟩
          obtain ⟨w, hw, hwy⟩ := hmem
          have hwy' := hΦ.bijOn.injOn (hD'Sg hw) hySg hwy
          have hyK : y ∈ D ∩ D' := ⟨hyD, hwy' ▸ hw⟩
          rw [hDI] at hyK
          have hΦK : Φ y ∈ Φ '' K := mem_image_of_mem Φ hyK
          rw [hrim] at hΦK
          exact ⟨hΦK.1, hΦK.2 ▸ hc'I⟩
      · exact hΦyA
  refine ⟨Function.invFunOn Φ Sg, himg ▸ hψ.restrict hApoly hASg, fun x hx => ?_, ?_⟩
  · have hxE : (x, c) ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({c} : Set ℝ) :=
      ⟨hx.1, rfl⟩
    have hfix := hΦid hxE
    rw [id_eq] at hfix
    calc Function.invFunOn Φ Sg (x, c) = Function.invFunOn Φ Sg (Φ (x, c)) := by rw [hfix]
      _ = (x, c) := hΦ.bijOn.invOn_invFunOn.1 (hEcSg hxE)
  · rw [← hrim]
    exact hΦ.bijOn.injOn.invFunOn_image hKSg

theorem IsPLSphere.exists_lateral_sides_of_subset_prism_lateral
    {K : Set ((Fin 3 → ℝ) × ℝ)} (hK : IsPLSphere 1 K)
    (hKA : K ⊆ stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)
    (hess : ¬ ∃ (D : Set ((Fin 3 → ℝ) × ℝ)) (r : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 ∧ r '' stdSimplexBoundary 2 = K) :
    ∃ ψ₀ ψ₁ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ,
      IsPLHomeomorphOn ψ₀ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (ψ₀ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      IsPLHomeomorphOn ψ₁ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (ψ₁ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      ψ₀ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪
        ψ₁ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 ∧
      ψ₀ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∩
        ψ₁ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = K ∧
      (∀ x ∈ stdSimplexBoundary 2, ψ₀ (x, 0) = (x, 0)) ∧
      (∀ x ∈ stdSimplexBoundary 2, ψ₁ (x, 1) = (x, 1)) ∧
      ψ₀ '' (stdSimplexBoundary 2 ×ˢ {1}) = K ∧ ψ₁ '' (stdSimplexBoundary 2 ×ˢ {0}) = K := by
  set A := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 with hAdef
  set Sg := Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ∪ A with hSgdef
  have hSig : IsPLSphere 2 Sg := isPLSphere_stdSimplex_prism_boundary
  have hASg : A ⊆ Sg := subset_union_right
  have hKA' : K ⊆ A := fun y hy => ⟨(hKA hy).1, Ioo_subset_Icc_self (hKA hy).2⟩
  have hE₀Sg : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0} : Set ℝ) ⊆ Sg :=
    fun y hy => Or.inl ⟨hy.1, Or.inl hy.2⟩
  have hE₁Sg : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({1} : Set ℝ) ⊆ Sg :=
    fun y hy => Or.inl ⟨hy.1, Or.inr hy.2⟩
  have hE₀K : Disjoint (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0} : Set ℝ)) K := by
    refine disjoint_left.mpr fun y hy hyK => ?_
    have h := (hKA hyK).2.1
    rw [mem_singleton_iff.mp hy.2] at h
    exact lt_irrefl _ h
  have hE₁K : Disjoint (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({1} : Set ℝ)) K := by
    refine disjoint_left.mpr fun y hy hyK => ?_
    have h := (hKA hyK).2.2
    rw [mem_singleton_iff.mp hy.2] at h
    exact lt_irrefl _ h
  obtain ⟨D₁, D₂, hU, hI, f₁, f₂, hf₁, hf₂, hf₁b, hf₂b⟩ :=
    exists_disk_decomposition_of_isPLSphere_one_subset_two hSig hK (hKA'.trans hASg)
  have hside : ∀ C, C ⊆ Sg → IsPreconnected C → Disjoint C K → C ⊆ D₁ ∨ C ⊆ D₂ := by
    intro C hCSg hC hCK
    refine isPreconnected_iff_subset_of_disjoint_closed.mp hC D₁ D₂
      (IsPLBall.isPolyhedron ⟨f₁, hf₁⟩).isClosed (IsPLBall.isPolyhedron ⟨f₂, hf₂⟩).isClosed
      (by rw [hU]; exact hCSg) ?_
    rw [hI]
    exact hCK.inter_eq
  have hΔ : IsPLBall 2 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) := isPLBall_stdSimplex 2
  have hE₀ : IsPLBall 2 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0} : Set ℝ)) :=
    hΔ.of_isPLHomeomorphOn (hΔ.isPolyhedron.isPLHomeomorphOn_prod_const 0)
  have hE₁ : IsPLBall 2 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({1} : Set ℝ)) :=
    hΔ.of_isPLHomeomorphOn (hΔ.isPolyhedron.isPLHomeomorphOn_prod_const 1)
  have hdisk : ∀ (D D' : Set ((Fin 3 → ℝ) × ℝ)) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ),
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D → f '' stdSimplexBoundary 2 = K →
      D ∪ D' = Sg → D ∩ D' = K →
      Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0} : Set ℝ) ⊆ D' →
      Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({1} : Set ℝ) ⊆ D' → False := by
    intro D D' f hf hfb hDD' hDI h0 h1
    refine hess ⟨D, f, hf, fun y hy => ?_, hfb⟩
    have hySg : y ∈ D ∪ D' := Or.inl hy
    rw [hDD'] at hySg
    rcases (show y ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ∪ A from hySg) with
      ⟨hyΔ, hy01⟩ | hyA
    · have hyD' : y ∈ D' := by
        rcases hy01 with hy0 | hy1
        · exact h0 ⟨hyΔ, hy0⟩
        · exact h1 ⟨hyΔ, hy1⟩
      have hyK : y ∈ D ∩ D' := ⟨hy, hyD'⟩
      rw [hDI] at hyK
      exact hKA' hyK
    · exact hyA
  have hann : ∀ (D D' : Set ((Fin 3 → ℝ) × ℝ)) (f f' : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ),
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D → f '' stdSimplexBoundary 2 = K →
      IsPLHomeomorphOn f' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D' → f' '' stdSimplexBoundary 2 = K →
      D ∪ D' = Sg → D ∩ D' = K →
      Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0} : Set ℝ) ⊆ D →
      Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({1} : Set ℝ) ⊆ D' →
      ∃ ψ₀ ψ₁ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ,
        IsPLHomeomorphOn ψ₀ A (ψ₀ '' A) ∧ IsPLHomeomorphOn ψ₁ A (ψ₁ '' A) ∧
        ψ₀ '' A ∪ ψ₁ '' A = A ∧ ψ₀ '' A ∩ ψ₁ '' A = K ∧
        (∀ x ∈ stdSimplexBoundary 2, ψ₀ (x, 0) = (x, 0)) ∧
        (∀ x ∈ stdSimplexBoundary 2, ψ₁ (x, 1) = (x, 1)) ∧
        ψ₀ '' (stdSimplexBoundary 2 ×ˢ {1}) = K ∧ ψ₁ '' (stdSimplexBoundary 2 ×ˢ {0}) = K := by
    intro D D' f f' hf hfb hf' hf'b hDD' hDI h0 h1
    obtain ⟨ψ₀, hψ₀, hψ₀0, hψ₀1⟩ := exists_isPLHomeomorphOn_lateral_side_of_disk_decomposition
      hKA hDD' hDI hf' hf'b (Or.inl ⟨rfl, rfl⟩) h0 h1
    obtain ⟨ψ₁, hψ₁, hψ₁1, hψ₁0⟩ := exists_isPLHomeomorphOn_lateral_side_of_disk_decomposition
      hKA (by rw [union_comm]; exact hDD') (by rw [inter_comm]; exact hDI) hf hfb
      (Or.inr ⟨rfl, rfl⟩) h1 h0
    have hi₀ : ψ₀ '' A = D ∩ A := hψ₀.image_eq
    have hi₁ : ψ₁ '' A = D' ∩ A := hψ₁.image_eq
    refine ⟨ψ₀, ψ₁, hi₀ ▸ hψ₀, hi₁ ▸ hψ₁, ?_, ?_, hψ₀0, hψ₁1, hψ₀1, hψ₁0⟩
    · rw [hi₀, hi₁, ← union_inter_distrib_right, hDD']
      exact inter_eq_right.mpr hASg
    · rw [hi₀, hi₁, ← inter_inter_distrib_right, hDI]
      exact inter_eq_left.mpr hKA'
  rcases hside _ hE₀Sg hE₀.isConnected.isPreconnected hE₀K with h0 | h0 <;>
    rcases hside _ hE₁Sg hE₁.isConnected.isPreconnected hE₁K with h1 | h1
  · exact (hdisk D₂ D₁ f₂ hf₂ hf₂b (by rw [union_comm]; exact hU)
      (by rw [inter_comm]; exact hI) h0 h1).elim
  · exact hann D₁ D₂ f₁ f₂ hf₁ hf₁b hf₂ hf₂b hU hI h0 h1
  · exact hann D₂ D₁ f₂ f₁ hf₂ hf₂b hf₁ hf₁b (by rw [union_comm]; exact hU)
      (by rw [inter_comm]; exact hI) h0 h1
  · exact (hdisk D₁ D₂ f₁ hf₁ hf₁b hU hI h0 h1).elim

end DifferentialGeometry.Topology.PiecewiseLinear
end PrismLateralCircleSides

section EssentialCirclePair

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem disk_chart_boundary_eq {D : Set E} {p q : (Fin 3 → ℝ) → E}
    (hp : IsPLHomeomorphOn p (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) :
    p '' stdSimplexBoundary 2 = q '' stdSimplexBoundary 2 := by
  classical
  obtain ⟨K, hKfin, hKspace⟩ := (IsPLBall.isPolyhedron ⟨p, hp⟩).exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  rw [hp.image_stdSimplexBoundary_eq_boundaryComplex K hKspace,
    hq.image_stdSimplexBoundary_eq_boundaryComplex K hKspace]

theorem exists_isPLHomeomorphOn_lateral_annulus_cover_of_disjoint_disks
    {S D₀ D₁ J₀ J₁ : Set E} (hS : IsPLSphere 2 S)
    {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hb₀ : r₀ '' stdSimplexBoundary 2 = J₀)
    (hb₁ : r₁ '' stdSimplexBoundary 2 = J₁)
    (hD₀S : D₀ ⊆ S) (hD₁S : D₁ ⊆ S) (hdis : Disjoint D₀ D₁) :
    ∃ φ : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ S ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {0}) = J₀ ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {1}) = J₁ ∧
      (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ D₀ = J₀ ∧
      (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ D₁ = J₁ ∧
      S ⊆ D₀ ∪ D₁ ∪ φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  let Δ := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
  let A := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1
  let P := Δ ×ˢ ({0, 1} : Set ℝ) ∪ A
  have hΔ : IsPolyhedron Δ := (isPLBall_stdSimplex 2).isPolyhedron
  have hι₀ := hΔ.isPLHomeomorphOn_prod_const (0 : ℝ)
  have hι₁ := hΔ.isPLHomeomorphOn_prod_const (1 : ℝ)
  have hE₀P : Δ ×ˢ ({0} : Set ℝ) ⊆ P := fun _ hx => Or.inl ⟨hx.1, Or.inl hx.2⟩
  have hE₁P : Δ ×ˢ ({1} : Set ℝ) ⊆ P := fun _ hx => Or.inl ⟨hx.1, Or.inr hx.2⟩
  have hEdis : Disjoint (Δ ×ˢ ({0} : Set ℝ)) (Δ ×ˢ ({1} : Set ℝ)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact zero_ne_one ((show x.2 = 0 from hx.2).symm.trans hy.2)
  obtain ⟨φ, hφ, hφ₀, hφ₁⟩ := exists_isPLHomeomorphOn_map_disk_pair_eqOn_disk
    isPLSphere_stdSimplex_prism_boundary hS
    ((isPLBall_stdSimplex 2).of_isPLHomeomorphOn hι₀) hE₀P
    ((isPLBall_stdSimplex 2).of_isPLHomeomorphOn hι₁) hE₁P hEdis
    ⟨r₁, hr₁⟩ hD₁S hdis (hι₀.symm.trans hr₀) hD₀S
  have hφD₀ : φ '' (Δ ×ˢ ({0} : Set ℝ)) = D₀ :=
    hφ₀.image_eq.trans (hι₀.symm.trans hr₀).image_eq
  have hφD₁ : φ '' (Δ ×ˢ ({1} : Set ℝ)) = D₁ := hφ₁
  have hApoly : IsPolyhedron A := by
    have hbd := (isPLSphere_simplexBoundary_std 1).isPolyhedron
    rw [simplexBoundary_stdVertices_space] at hbd
    exact hbd.prod isHPolytope_Icc.isPolyhedron
  have hAP : A ⊆ P := subset_union_right
  have h₀ : φ '' (stdSimplexBoundary 2 ×ˢ {0}) = J₀ := by
    have hmap := hφ.restrict
      ((isPLBall_stdSimplex 2).of_isPLHomeomorphOn hι₀).isPolyhedron hE₀P
    rw [hφD₀] at hmap
    have h := disk_chart_boundary_eq (hι₀.trans hmap) hr₀
    simpa only [image_comp, prod_singleton, hb₀] using h
  have h₁ : φ '' (stdSimplexBoundary 2 ×ˢ {1}) = J₁ := by
    have hmap := hφ.restrict
      ((isPLBall_stdSimplex 2).of_isPLHomeomorphOn hι₁).isPolyhedron hE₁P
    rw [hφD₁] at hmap
    have h := disk_chart_boundary_eq (hι₁.trans hmap) hr₁
    simpa only [image_comp, prod_singleton, hb₁] using h
  refine ⟨φ, hφ.restrict hApoly hAP, (image_mono hAP).trans hφ.image_eq.subset,
    h₀, h₁, ?_, ?_, ?_⟩
  · rw [← hφD₀, ← hφ.bijOn.injOn.image_inter hAP hE₀P, ← h₀]
    congr 1
    ext x
    change (x.1 ∈ stdSimplexBoundary 2 ∧ x.2 ∈ Icc (0 : ℝ) 1) ∧
      (x.1 ∈ Δ ∧ x.2 = 0) ↔ x.1 ∈ stdSimplexBoundary 2 ∧ x.2 = 0
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2.2⟩
    · rintro ⟨hx, hxt⟩
      exact ⟨⟨hx, by simp only [hxt, mem_Icc]; exact ⟨le_rfl, zero_le_one⟩⟩, hx.1, hxt⟩
  · rw [← hφD₁, ← hφ.bijOn.injOn.image_inter hAP hE₁P, ← h₁]
    congr 1
    ext x
    change (x.1 ∈ stdSimplexBoundary 2 ∧ x.2 ∈ Icc (0 : ℝ) 1) ∧
      (x.1 ∈ Δ ∧ x.2 = 1) ↔ x.1 ∈ stdSimplexBoundary 2 ∧ x.2 = 1
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2.2⟩
    · rintro ⟨hx, hxt⟩
      exact ⟨⟨hx, by simp only [hxt, mem_Icc]; exact ⟨zero_le_one, le_rfl⟩⟩, hx.1, hxt⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hφ.image_eq.symm ▸ hx
    rcases hy with ⟨hyΔ, hy₀ | hy₁⟩ | hyA
    · exact Or.inl (Or.inl (hφD₀ ▸ mem_image_of_mem φ ⟨hyΔ, hy₀⟩))
    · exact Or.inl (Or.inr (hφD₁ ▸ mem_image_of_mem φ ⟨hyΔ, hy₁⟩))
    · exact Or.inr (mem_image_of_mem φ hyA)

theorem exists_isPLHomeomorphOn_lateral_annulus_of_disjoint_disks
    {S D₀ D₁ J₀ J₁ : Set E} (hS : IsPLSphere 2 S)
    {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hb₀ : r₀ '' stdSimplexBoundary 2 = J₀)
    (hb₁ : r₁ '' stdSimplexBoundary 2 = J₁)
    (hD₀S : D₀ ⊆ S) (hD₁S : D₁ ⊆ S) (hdis : Disjoint D₀ D₁) :
    ∃ φ : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ S ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {0}) = J₀ ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {1}) = J₁ ∧
      (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ D₀ = J₀ ∧
      (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ D₁ = J₁ := by
  obtain ⟨φ, hφ, hφS, hφ₀, hφ₁, hB₀, hB₁, -⟩ :=
    exists_isPLHomeomorphOn_lateral_annulus_cover_of_disjoint_disks
      hS hr₀ hr₁ hb₀ hb₁ hD₀S hD₁S hdis
  exact ⟨φ, hφ, hφS, hφ₀, hφ₁, hB₀, hB₁⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem disjoint_outer_disks {S D D' R R' J L : Set E}
    (hDU : D ∪ D' = S) (hDI : D ∩ D' = J)
    (hRU : R ∪ R' = S) (hRI : R ∩ R' = L)
    (hD : IsPreconnected D) (hR : IsClosed R) (hR' : IsClosed R')
    (hLD' : L ⊆ D') (hJL : Disjoint J L)
    (hanchor : ((D ∩ R) ∩ Lᶜ).Nonempty) : Disjoint D R' := by
  have hDL : Disjoint D L := disjoint_left.mpr fun x hxD hxL =>
    disjoint_left.mp hJL (hDI ▸ ⟨hxD, hLD' hxL⟩) hxL
  have hDS : D ⊆ S := hDU ▸ subset_union_left
  have hDR : D ⊆ R := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hD R R' hR hR'
        (hRU ▸ hDS) (hRI ▸ hDL.inter_eq) with h | h
    · exact h
    · obtain ⟨x, ⟨hxD, hxR⟩, hxL⟩ := hanchor
      exact (hxL (hRI ▸ ⟨hxR, h hxD⟩)).elim
  exact disjoint_left.mpr fun x hxD hxR' =>
    disjoint_left.mp hDL hxD (hRI ▸ ⟨hDR hxD, hxR'⟩)

private theorem exists_annular_band_cover_of_end_disks
    {S A A₀ A₁ D₀ D₁ J₀ J₁ : Set E} (hS : IsPLSphere 2 S)
    (hA : IsAnnulusOn A A₀ A₁) (hAS : A ⊆ S)
    {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hb₀ : r₀ '' stdSimplexBoundary 2 = J₀)
    (hb₁ : r₁ '' stdSimplexBoundary 2 = J₁)
    (hD₀S : D₀ ⊆ S) (hD₁S : D₁ ⊆ S) (hdis : Disjoint D₀ D₁)
    (hJ₀A : J₀ ⊆ A) (hJ₀end : Disjoint J₀ (A₀ ∪ A₁))
    (hJ₁end : Disjoint J₁ (A₀ ∪ A₁)) (hends : A₀ ∪ A₁ ⊆ D₀ ∪ D₁) :
    ∃ φ : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {0}) = J₀ ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {1}) = J₁ ∧
      (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ D₀ = J₀ ∧
      (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ D₁ = J₁ ∧
      S ⊆ D₀ ∪ D₁ ∪ φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨φ, hφ, hφS, hφ₀, hφ₁, hB₀, hB₁, hcover⟩ :=
    exists_isPLHomeomorphOn_lateral_annulus_cover_of_disjoint_disks hS hr₀ hr₁ hb₀ hb₁
      hD₀S hD₁S hdis
  refine ⟨φ, hφ, ?_, hφ₀, hφ₁, hB₀, hB₁, hcover⟩
  have hconn := ((isConnected_stdSimplexBoundary 0).prod
    (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1))).image φ
      hφ.isPiecewiseAffineOn.continuousOn
  apply hS.subset_annulus_of_isPreconnected_of_disjoint_boundary hA hAS hφS
    hconn.isPreconnected
  · obtain ⟨x, hx⟩ := (hb₀ ▸ hr₀.isPLSphere_image_stdSimplexBoundary).nonempty
    refine ⟨x, ?_, hJ₀A hx⟩
    rw [← hφ₀] at hx
    exact image_mono (prod_mono_right (by simp)) hx
  · refine disjoint_left.mpr fun x hxB hxend => ?_
    rcases hends hxend with hxD | hxD
    · exact disjoint_left.mp hJ₀end (hB₀ ▸ ⟨hxB, hxD⟩) hxend
    · exact disjoint_left.mp hJ₁end (hB₁ ▸ ⟨hxB, hxD⟩) hxend

theorem IsPLSphere.exists_annular_band_with_end_caps
    {S A A₀ A₁ J L : Set E} (hS : IsPLSphere 2 S)
    (hA : IsAnnulusOn A A₀ A₁) (hAS : A ⊆ S)
    (hJ : IsPLSphere 1 J) (hL : IsPLSphere 1 L)
    (hJA : J ⊆ A) (hLA : L ⊆ A) (hJL : Disjoint J L)
    (hJend : Disjoint J (A₀ ∪ A₁)) (hLend : Disjoint L (A₀ ∪ A₁))
    (hJess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = J)
    (hLess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = L) :
    ∃ (D₀ D₁ : Set E) (r₀ r₁ : (Fin 3 → ℝ) → E) (φ : (Fin 3 → ℝ) × ℝ → E),
      IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀ ∧
      IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧
      r₀ '' stdSimplexBoundary 2 = J ∧ r₁ '' stdSimplexBoundary 2 = L ∧
      D₀ ⊆ S ∧ D₁ ⊆ S ∧ Disjoint D₀ D₁ ∧
      ((A₀ ⊆ D₀ ∧ A₁ ⊆ D₁) ∨ (A₁ ⊆ D₀ ∧ A₀ ⊆ D₁)) ∧
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {0}) = J ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {1}) = L ∧
      (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ D₀ = J ∧
      (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ D₁ = L ∧
      S ⊆ D₀ ∪ D₁ ∪ φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨D₀, D₁, r₀, r₁, hDU, hDI, hr₀, hr₁, hb₀, hb₁, hA₀D, hA₁D⟩ :=
    (hS.exists_disk_in_annulus_or_separating_ends hA hAS hJ hJA hJend).resolve_left hJess
  obtain ⟨R₀, R₁, q₀, q₁, hRU, hRI, hq₀, hq₁, hc₀, hc₁, hA₀R, hA₁R⟩ :=
    (hS.exists_disk_in_annulus_or_separating_ends hA hAS hL hLA hLend).resolve_left hLess
  have hD₀S : D₀ ⊆ S := hDU ▸ subset_union_left
  have hD₁S : D₁ ⊆ S := hDU ▸ subset_union_right
  have hR₀S : R₀ ⊆ S := hRU ▸ subset_union_left
  have hR₁S : R₁ ⊆ S := hRU ▸ subset_union_right
  have hAne : A₀.Nonempty ∧ A₁.Nonempty := by
    obtain ⟨ψ, rfl, rfl⟩ := hA
    obtain ⟨x, hx⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    constructor
    · exact ⟨ψ (⟨x, hx⟩, ⟨0, by norm_num⟩), ⟨_, ⟨_, rfl, rfl⟩, rfl⟩⟩
    · exact ⟨ψ (⟨x, hx⟩, ⟨1, by norm_num⟩), ⟨_, ⟨_, rfl, rfl⟩, rfl⟩⟩
  have hLside : L ⊆ D₀ ∨ L ⊆ D₁ :=
    isPreconnected_iff_subset_of_disjoint_closed.mp hL.isConnected.isPreconnected D₀ D₁
      (IsPLBall.isPolyhedron ⟨r₀, hr₀⟩).isClosed
      (IsPLBall.isPolyhedron ⟨r₁, hr₁⟩).isClosed
      (hDU ▸ hLA.trans hAS) (hDI ▸ hJL.symm.inter_eq)
  rcases hLside with hLD₀ | hLD₁
  · have hdis : Disjoint D₁ R₀ := by
      apply disjoint_outer_disks (by rwa [union_comm] : D₁ ∪ D₀ = S)
        (by rwa [inter_comm] : D₁ ∩ D₀ = J)
        (by rwa [union_comm] : R₁ ∪ R₀ = S)
        (by rwa [inter_comm] : R₁ ∩ R₀ = L)
        (IsPLBall.isConnected ⟨r₁, hr₁⟩).isPreconnected
        (IsPLBall.isPolyhedron ⟨q₁, hq₁⟩).isClosed
        (IsPLBall.isPolyhedron ⟨q₀, hq₀⟩).isClosed hLD₀ hJL
      obtain ⟨x, hx⟩ := hAne.2
      exact ⟨x, ⟨hA₁D hx, hA₁R hx⟩,
        fun hxL => disjoint_left.mp hLend hxL (Or.inr hx)⟩
    obtain ⟨φ, hφ, hφA, hzero, hone, hB₀, hB₁, hcover⟩ :=
      exists_annular_band_cover_of_end_disks hS hA hAS hr₁ hq₀ hb₁ hc₀
        hD₁S hR₀S hdis hJA hJend hLend
        (union_subset (hA₀R.trans subset_union_right) (hA₁D.trans subset_union_left))
    exact ⟨D₁, R₀, r₁, q₀, φ, hr₁, hq₀, hb₁, hc₀, hD₁S, hR₀S, hdis,
      Or.inr ⟨hA₁D, hA₀R⟩, hφ, hφA, hzero, hone, hB₀, hB₁, hcover⟩
  · have hdis : Disjoint D₀ R₁ := by
      apply disjoint_outer_disks hDU hDI hRU hRI
        (IsPLBall.isConnected ⟨r₀, hr₀⟩).isPreconnected
        (IsPLBall.isPolyhedron ⟨q₀, hq₀⟩).isClosed
        (IsPLBall.isPolyhedron ⟨q₁, hq₁⟩).isClosed hLD₁ hJL
      obtain ⟨x, hx⟩ := hAne.1
      exact ⟨x, ⟨hA₀D hx, hA₀R hx⟩,
        fun hxL => disjoint_left.mp hLend hxL (Or.inl hx)⟩
    obtain ⟨φ, hφ, hφA, hzero, hone, hB₀, hB₁, hcover⟩ :=
      exists_annular_band_cover_of_end_disks hS hA hAS hr₀ hq₁ hb₀ hc₁
        hD₀S hR₁S hdis hJA hJend hLend
        (union_subset (hA₀D.trans subset_union_left) (hA₁R.trans subset_union_right))
    exact ⟨D₀, R₁, r₀, q₁, φ, hr₀, hq₁, hb₀, hc₁, hD₀S, hR₁S, hdis,
      Or.inl ⟨hA₀D, hA₁R⟩, hφ, hφA, hzero, hone, hB₀, hB₁, hcover⟩

theorem IsPLSphere.exists_annular_band_of_essential_pair
    {S A A₀ A₁ J L : Set E} (hS : IsPLSphere 2 S)
    (hA : IsAnnulusOn A A₀ A₁) (hAS : A ⊆ S)
    (hJ : IsPLSphere 1 J) (hL : IsPLSphere 1 L)
    (hJA : J ⊆ A) (hLA : L ⊆ A) (hJL : Disjoint J L)
    (hJend : Disjoint J (A₀ ∪ A₁)) (hLend : Disjoint L (A₀ ∪ A₁))
    (hJess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = J)
    (hLess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = L) :
    ∃ φ : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {0}) = J ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {1}) = L := by
  obtain ⟨-, -, -, -, φ, -, -, -, -, -, -, -, -, hφ, hφA, hzero, hone, -⟩ :=
    hS.exists_annular_band_with_end_caps hA hAS hJ hL hJA hLA hJL hJend hLend hJess hLess
  exact ⟨φ, hφ, hφA, hzero, hone⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end EssentialCirclePair
