/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ConvexCone
public import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularGeneralPosition

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLBall_subset_inter_frontier {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) {C D : Set E}
    (hC : IsPLBall (n + 1) C) (hD : IsPLBall n D) (hDC : D ⊆ frontier C) :
    ∃ Q : Set E, IsPLBall (n + 1) Q ∧ Q ⊆ C ∧ Q ∩ frontier C = D ∧ D ⊆ frontier Q := by
  classical
  obtain ⟨T, hT, hcard, -, -, hRn⟩ :=
    exists_affineIndependent_openSimplex_subset hn (0 : E) Filter.univ_mem
  let R := convexHull ℝ (T : Set E)
  have hR : IsPLBall (n + 1) R := isPLBall_convexHull_of_affineIndependent T hT hcard
  have hRi : (0 : E) ∈ interior R := mem_interior_iff_mem_nhds.mpr hRn
  have hRc : IsClosed R := hR.isPolyhedron.isClosed
  have hCc : IsClosed C := hC.isPolyhedron.isClosed
  obtain ⟨u, hu⟩ := hR
  obtain ⟨v, hv⟩ := hC
  let f := v ∘ Function.invFunOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)))
  have hf : IsPLHomeomorphOn f R C := hu.symm.trans hv
  let g := Function.invFunOn f R
  have hD0 : IsPLBall n (g '' D) :=
    hD.of_isPLHomeomorphOn (hf.symm.restrict hD.isPolyhedron (hDC.trans hCc.frontier_subset))
  have hgfront : g '' frontier C = frontier R := IsPLHomeomorphOn.image_frontier hf.symm rfl hCc hRc
  have hD0R : g '' D ⊆ frontier R := hgfront ▸ image_mono hDC
  obtain ⟨L, hLfin, hLspace⟩ := hD0.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hLR : L.space ⊆ frontier R := hLspace ▸ hD0R
  let hpL := isConeBase_of_space_subset_frontier_convex (convex_convexHull ℝ _) hRc hRi L hLR
  have hcone : IsPLBall (n + 1) (coneComplex hpL).space :=
    hpL.isPLBall_of_isPLBall (hLspace.symm ▸ hD0)
  have hconeR : (coneComplex hpL).space ⊆ R :=
    coneComplex_space_subset_convex (convex_convexHull ℝ _) (interior_subset hRi) hpL
      (hLR.trans hRc.frontier_subset)
  have hconefront : (coneComplex hpL).space ∩ frontier R = L.space :=
    coneComplex_space_inter_frontier (convex_convexHull ℝ _) hRc hRi hpL hLR
  let Q := f '' (coneComplex hpL).space
  have hQ : IsPLBall (n + 1) Q :=
    hcone.of_isPLHomeomorphOn (hf.restrict hcone.isPolyhedron hconeR)
  have hQC : Q ⊆ C := (image_mono hconeR).trans hf.image_eq.le
  have hmeet : Q ∩ frontier C = D := by
    rw [← IsPLHomeomorphOn.image_frontier hf rfl hRc hCc,
      ← hf.bijOn.injOn.image_inter hconeR hRc.frontier_subset, hconefront, hLspace, image_image]
    have hfix : EqOn (f ∘ g) id D :=
      fun x hx => hf.bijOn.invOn_invFunOn.2 (hCc.frontier_subset (hDC hx))
    exact hfix.image_eq.trans (image_id _)
  refine ⟨Q, hQ, hQC, hmeet, ?_⟩
  intro x hx
  have hxQ : x ∈ Q := (hmeet.symm ▸ hx).1
  have hxC : x ∈ frontier C := hDC hx
  exact ⟨subset_closure hxQ, fun h => hxC.2 (interior_mono hQC h)⟩

theorem exists_isPLBall_inter_frontier_eq_of_subset {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) {M C D : Set E}
    (hC : IsPLBall (n + 1) C) (hCM : C ⊆ M) (hD : IsPLBall n D)
    (hDC : D ⊆ C) (hDM : D ⊆ frontier M) :
    ∃ Q : Set E, IsPLBall (n + 1) Q ∧ Q ⊆ M ∧ Q ∩ frontier M = D ∧ D ⊆ frontier Q := by
  have hfront : C ∩ frontier M ⊆ frontier C := by
    rintro x ⟨hxC, hxM⟩
    exact ⟨subset_closure hxC, fun hx => hxM.2 (interior_mono hCM hx)⟩
  obtain ⟨Q, hQ, hQC, hQD, hDQ⟩ := exists_isPLBall_subset_inter_frontier hn hC hD
    (fun x hx => hfront ⟨hDC hx, hDM hx⟩)
  refine ⟨Q, hQ, hQC.trans hCM, ?_, hDQ⟩
  apply Subset.antisymm
  · rintro x ⟨hxQ, hxM⟩
    exact hQD ▸ ⟨hxQ, hfront ⟨hQC hxQ, hxM⟩⟩
  · intro x hx
    exact ⟨(hQD.symm ▸ hx).1, hDM hx⟩

open Classical in
theorem exists_nhdsWithin_boundary_disk_balls {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1)))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier K.space) :
    ∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))), U ∈ 𝓝[K.space] x ∧
      ∀ D : Set (EuclideanSpace ℝ (Fin (n + 1))), IsPLBall n D → D ⊆ U →
        D ⊆ frontier K.space →
        ∃ Q : Set (EuclideanSpace ℝ (Fin (n + 1))), IsPLBall (n + 1) Q ∧ Q ⊆ K.space ∧
          Q ∩ frontier K.space = D ∧ D ⊆ frontier Q := by
  have hxB : x ∈ (@boundaryComplex _ _ _ (Classical.decEq _) (n + 1) K).space :=
    frontier_space_eq_boundaryComplex_space hK ▸ hx
  obtain ⟨C, hC, hCK, hCn, -⟩ := exists_isPLBall_subset_inter_boundary K hK x hxB
  exact ⟨C, hCn, fun D hD hDC hDK =>
    exists_isPLBall_inter_frontier_eq_of_subset (by simp) hC hCK hD hDC hDK⟩

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_isSubdivision_boundary_subcomplex_in_ball_neighborhoods {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1)))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hP : IsPolyhedron P)
    (hPK : P ⊆ frontier K.space) :
    ∃ R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      IsSubdivision R K ∧ R.faces.Finite ∧ (restrict R P).space = P ∧
      ∀ s ∈ (restrict R P).faces,
        ∃ C U : Set (EuclideanSpace ℝ (Fin (n + 1))),
          IsPLBall (n + 1) C ∧ C ⊆ K.space ∧ IsPLBall n (C ∩ frontier K.space) ∧
          IsOpen U ∧ (⋃ v ∈ s, closedStar R v) ⊆ U ∧ U ∩ K.space ⊆ C := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin (n + 1))) := Classical.decEq _
  have hfront := frontier_space_eq_boundaryComplex_space hK
  have hclosed : IsClosed K.space := (isPolyhedron_space K).isClosed
  have hpatch (z : P) : ∃ C U : Set (EuclideanSpace ℝ (Fin (n + 1))),
      IsPLBall (n + 1) C ∧ C ⊆ K.space ∧ IsPLBall n (C ∩ frontier K.space) ∧
        IsOpen U ∧ (z : EuclideanSpace ℝ (Fin (n + 1))) ∈ U ∧ U ∩ K.space ⊆ C := by
    obtain ⟨C, hC, hCK, hCn, hCB⟩ :=
      exists_isPLBall_subset_inter_boundary K hK z (hfront ▸ hPK z.property)
    obtain ⟨V, hV, hVC⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hCn
    obtain ⟨U, hUV, hU, hzU⟩ := mem_nhds_iff.mp hV
    refine ⟨C, U, hC, hCK, ?_, hU, hzU, ?_⟩
    · rwa [hfront]
    · exact (inter_subset_inter_left K.space hUV).trans hVC
  choose C U hC hCK hCB hU hzU hUC using hpatch
  let V : Option P → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun i => match i with
      | none => Pᶜ
      | some z => U z
  have hVo : ∀ i, IsOpen (((↑) : K.space → EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' V i) := by
    intro i
    cases i with
    | none => exact hP.isClosed.isOpen_compl.preimage continuous_subtype_val
    | some z => exact (hU z).preimage continuous_subtype_val
  have hcover : K.space ⊆ ⋃ i, V i := by
    intro x _
    by_cases hxP : x ∈ P
    · exact mem_iUnion.mpr ⟨some ⟨x, hxP⟩, hzU ⟨x, hxP⟩⟩
    · exact mem_iUnion.mpr ⟨none, hxP⟩
  obtain ⟨R, hR, hRfin, hRP, hstars⟩ :=
    exists_isSubdivision_subcomplexes_closedStars_subset_cover K (fun _ : Unit => P)
      (fun _ => hP) (fun _ => hPK.trans hclosed.frontier_subset) V hVo hcover
  refine ⟨R, hR, hRfin, hRP (), ?_⟩
  intro s hs
  obtain ⟨i, hi⟩ := hstars s hs.1
  cases i with
  | none =>
      obtain ⟨v, hv⟩ := R.nonempty_of_mem_faces hs.1
      have hvS : v ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
        subset_convexHull ℝ _ hv
      have hvstar : v ∈ closedStar R v := mem_iUnion₂.mpr ⟨s, ⟨hs.1, hvS⟩, hvS⟩
      exact False.elim (hi (mem_iUnion₂.mpr ⟨v, hv, hvstar⟩) (hs.2 hvS))
  | some z => exact ⟨C z, U z, hC z, hCK z, hCB z, hU z, hi, hUC z⟩

open Classical in
theorem exists_isSubdivision_boundary_ball_stars {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 2)))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K)
    {P : Set (EuclideanSpace ℝ (Fin (n + 2)))} (hP : IsPLBall (n + 1) P)
    (hPK : P ⊆ frontier K.space) :
    ∃ R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 2))),
      IsSubdivision R K ∧ R.faces.Finite ∧ (restrict R P).space = P ∧
      ∀ s ∈ (restrict R P).faces,
        ∃ C : Set (EuclideanSpace ℝ (Fin (n + 2))),
          IsPLBall (n + 2) C ∧ C ⊆ K.space ∧
          C ∩ frontier K.space = (faceStarComplex (restrict R P) s).space ∧
          (faceStarComplex (restrict R P) s).space ⊆ frontier C := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin (n + 2))) := Classical.decEq _
  obtain ⟨R, hR, hRfin, hRP, hlocal⟩ :=
    exists_isSubdivision_boundary_subcomplex_in_ball_neighborhoods K hK hP.isPolyhedron hPK
  let _ : Finite R.faces := hRfin.to_subtype
  let A := restrict R P
  let _ : Finite A.faces := (restrict_faces_finite R P).to_subtype
  have hA : IsPLBall (n + 1) A.space := hRP.symm ▸ hP
  refine ⟨R, hR, hRfin, hRP, ?_⟩
  intro s hs
  obtain ⟨C, U, hC, hCK, -, -, hstars, hUC⟩ := hlocal s hs
  have hS : IsPLBall (n + 1) (faceStarComplex A s).space :=
    hA.isCombinatorialManifoldWithBoundary.isPLBall_faceStarComplex A hs
  have hSP : (faceStarComplex A s).space ⊆ P :=
    (space_mono_of_faces_subset (faceStarComplex_faces_subset A s)).trans hRP.le
  have hSC : (faceStarComplex A s).space ⊆ C := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := (faceStarComplex A s).mem_space_iff.mp hx
    obtain ⟨v, hv⟩ := A.nonempty_of_mem_faces hs
    have hxus : x ∈ convexHull ℝ ((u ∪ s : Finset _) : Set _) :=
      convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hxu
    have hvus : v ∈ convexHull ℝ ((u ∪ s : Finset _) : Set _) :=
      subset_convexHull ℝ _ (Finset.mem_union_right u hv)
    have hxstar : x ∈ closedStar R v := mem_iUnion₂.mpr ⟨u ∪ s, ⟨hu.2.1, hvus⟩, hxus⟩
    exact hUC ⟨hstars (mem_iUnion₂.mpr ⟨v, hv, hxstar⟩),
      hR.space_eq ▸ closedStar_subset_space R v hxstar⟩
  exact exists_isPLBall_inter_frontier_eq_of_subset (by simp) hC hCK hS hSC (hSP.trans hPK)

end DifferentialGeometry.Topology.PiecewiseLinear
end
