/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CanonicalTowerDiskPair
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSeamPolyhedral
public import DifferentialGeometry.Topology.PiecewiseLinear.TubePairInterior

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {u v : E3}

open Classical in
theorem exists_polyhedral_initialSurface_split (dt : TubeData)
    (hfacesFinite : dt.facesFinite) (honeDimensional : dt.oneDimensional)
    (hhasEdge : dt.hasEdge) (hisNeighborhood : dt.isNeighborhood)
    (hderivedModel : dt.derivedModel) (hdualBall : dt.dualBall)
    (hsplitCell : dt.splitCell) (hunionEq : dt.unionEq)
    (hsplitProper : dt.splitProper) (hsplitSeparates : dt.splitSeparates)
    (hfreeFaceConnected : dt.freeFaceConnected) (hisEmbedding : dt.isEmbedding)
    (himageEq : dt.imageEq)
    (hu : u ∈ dt.K.vertices) (hv : v ∈ dt.K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ dt.K.faces)
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart)
    (hannuliEq : d.annuliEq) (hsubsetW : d.subsetW) (hsubsetInterior : d.subsetInterior)
    (hcenterMemInterior : d.centerMemInterior) (hclosureLower : d.closureLower)
    (hclosureUpper : d.closureUpper) (hlocallyFinite : d.locallyFinite)
    (hI : d.I = interior (dt.h '' dt.C u ∪ dt.h '' dt.C v))
    (havoid : ∀ k : ℤ, Disjoint (d.φ '' d.S k) ({dt.h u, dt.h v} : Set E3))
    (hcl : IsClosed (((↑) : interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) → E3) ⁻¹'
      initialSurface d.S'' d.T'' d.P'))
    (hsep : Separates (((↑) : interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) → E3) ⁻¹'
        initialSurface d.S'' d.T'' d.P')
      (((↑) : interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) → E3) ⁻¹' {dt.h u})
      (((↑) : interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) → E3) ⁻¹' {dt.h v}))
    (h303 : SeparationPreservingAnnularSplit) (i : ℤ)
    (hnull : ∃ G ∈ evenTorusSeams d.T'' i, boundsDiskIn G (d.T'' (2 * i))) :
    ∃ (j : ℤ) (G M L' U : Set E3), (j = i - 1 ∨ j = i) ∧
      G ∈ traceCircles (canonicalOddPiece d.S'' d.T'' j) (d.T'' (2 * i)) ∧
      IsOpen U ∧ U ⊆ interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) ∧
      IsSeparatorIn (interior (dt.h '' dt.C u ∪ dt.h '' dt.C v)) M {dt.h u} {dt.h v} ∧
      d.P' ∈ M ∧ M ⊆ interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) ∧
      M \ U = initialSurface d.S'' d.T'' d.P' \ U ∧
      M = (initialSurface d.S'' d.T'' d.P' \ (d.T'' (2 * i) ∪ canonicalOddPiece d.S'' d.T'' j)) ∪
        (d.T'' (2 * i) ∪ L') ∧
      L' ⊆ d.φ '' d.S (2 * i) ∪ d.φ '' d.S (2 * j + 1) ∧
      L' \ U = canonicalOddPiece d.S'' d.T'' j \ U ∧
      traceCircles L' (d.T'' (2 * i)) =
        traceCircles (canonicalOddPiece d.S'' d.T'' j) (d.T'' (2 * i)) \ {G} ∧
      nullTraceCount L' (d.T'' (2 * i)) <
        nullTraceCount (canonicalOddPiece d.S'' d.T'' j) (d.T'' (2 * i)) ∧ IsPolyhedron L'  := by
  let ht : IsTube dt.K dt.N dt.C dt.D dt.Dbd dt.h dt.N' :=
    TubeData.toIsTube dt hfacesFinite honeDimensional hhasEdge hisNeighborhood hderivedModel
      hdualBall hsplitCell hunionEq hsplitProper hsplitSeparates hfreeFaceConnected hisEmbedding
      himageEq
  have hboundary_outer : ∀ n : ℤ, d.T'' n ⊆ d.φ '' d.S n := fun n =>
    (IsCanonicalTower.boundary_subset_solid d hconfig n).trans
      (IsCanonicalTower.solid_subset_outer d hconfig n)
  let I := interior (dt.h '' dt.C u ∪ dt.h '' dt.C v)
  let M₀ := initialSurface d.S'' d.T'' d.P'
  obtain ⟨j, Δ, U, D₁, D₂, r, r₁, r₂, hj, hG, hr, hΔT, hU, hΔU, hUI_d, hUouter,
      hUavoid, hRU, hr₁, hr₂, hΔ₁, hΔ₂, hpair, hD₁T, hD₂T, hsub, hnear, hisolated⟩ :=
    IsCanonicalTower.exists_innermost_disk_pair_with_trace d hconfig hapart hannuliEq hsubsetW
      hsubsetInterior hcenterMemInterior hclosureLower hclosureUpper hlocallyFinite i
      (havoid (2 * i)) hnull
  have hUI : U ⊆ I := by
    rw [show I = d.I from hI.symm]
    exact hUI_d
  let L := canonicalOddPiece d.S'' d.T'' j
  let R := M₀ \ (d.T'' (2 * i) ∪ L)
  have hTL : d.T'' (2 * i) ∪ L ⊆ M₀ := by
    rw [show M₀ = initialSurface d.S'' d.T'' d.P' from rfl, IsCanonicalTower.initialSurface_eq_iUnion d hconfig hapart]
    exact (union_subset
        (subset_union_left.trans (subset_iUnion (fun l => d.T'' (2 * l) ∪ canonicalOddPiece d.S'' d.T'' l) i))
        (subset_union_right.trans
          (subset_iUnion (fun l => d.T'' (2 * l) ∪ canonicalOddPiece d.S'' d.T'' l) j))).trans
      subset_union_left
  have hCeq : R ∪ (d.T'' (2 * i) ∪ L) = M₀ := sdiff_union_of_subset hTL
  have hM₀I : M₀ ⊆ I := by
    rw [show I = d.I from hI.symm]
    rw [show M₀ = initialSurface d.S'' d.T'' d.P' from rfl, IsCanonicalTower.initialSurface_eq_iUnion d hconfig hapart]
    exact union_subset (iUnion_subset fun l => union_subset
        ((hboundary_outer _).trans (hsubsetInterior _))
        (fun x hx => hsubsetInterior _ (hboundary_outer _ hx.1)))
      (singleton_subset_iff.mpr hcenterMemInterior)
  have hP₀ : d.P' ∈ M₀ := Or.inr rfl
  have huv' : dt.h u ≠ dt.h v := fun heq => huv (ht.injOn
    (ht.dualCell_subset hu (interior_subset (ht.mem_interior_dualCell hu)))
    (ht.dualCell_subset hv (interior_subset (ht.mem_interior_dualCell hv))) heq)
  have hfin : (traceCircles L (d.T'' (2 * i))).Finite := by
    rcases hj with hj | hj
    · dsimp [L]
      rw [hj]
      simpa only [sub_add_cancel] using IsCanonicalTower.finite_oddPiece_traceCircles_upper d hconfig hapart (i - 1)
    · dsimp [L]
      rw [hj]
      exact IsCanonicalTower.finite_oddPiece_traceCircles_lower d hconfig hapart i
  have htrace : traceCircles (canonicalOddPiece d.S'' d.T'' j) (d.T'' (2 * i)) =
      traceCircles (d.T'' (2 * j + 1)) (d.T'' (2 * i)) := by
    unfold traceCircles
    rw [IsCanonicalTower.oddPiece_inter_even d hconfig hapart j i]
  have hcover : L ∩ d.T'' (2 * i) = ⋃ G ∈ traceCircles L (d.T'' (2 * i)), G := by
    dsimp [L]
    rw [IsCanonicalTower.oddPiece_inter_even d hconfig hapart j i, htrace]
    rcases hj with hj | hj
    · rw [hj, show 2 * (i - 1) + 1 = 2 * i - 1 by omega]
      simpa only [sub_add_cancel] using IsCanonicalTower.traceCircles_cover d hconfig (2 * i - 1)
    · rw [hj]
      simpa only [traceCircles, inter_comm] using IsCanonicalTower.traceCircles_cover d hconfig (2 * i)
  have hUHK : Disjoint U (({dt.h u} : Set E3) ∪ {dt.h v}) := by
    apply disjoint_left.mpr
    intro x hxU hxHK
    exact disjoint_left.mp hUavoid hxU (Or.inr (by simpa only [mem_union, mem_singleton_iff,
      mem_insert_iff] using hxHK))
  have hFU : Disjoint ({d.P'} : Set E3) U := disjoint_left.mpr fun x hxP hxU =>
    disjoint_left.mp hUavoid hxU (Or.inl hxP)
  obtain ⟨M, L', hMsep, hprot, hMeq, -, hseams, hdecrease, hL'out, hL'poly⟩ :=
    exists_polyhedral_disk_split_reducing_seams h303 I {dt.h u} {dt.h v} R (d.T'' (2 * i)) L Δ D₁ D₂ U {d.P'}
      r r₁ r₂ isOpen_interior (ht.isConnected_interior_image_pair hu hv huv he)
      (singleton_subset_iff.mpr (interior_mono subset_union_left (ht.mem_interior_image_dualCell hu)))
      (singleton_subset_iff.mpr (interior_mono subset_union_right (ht.mem_interior_image_dualCell hv)))
      (by simpa only [disjoint_singleton_left, mem_singleton_iff] using huv')
      (isClosed_singleton.preimage continuous_subtype_val)
      (isClosed_singleton.preimage continuous_subtype_val)
      (hCeq.symm ▸ hM₀I)
      (hCeq.symm ▸ (show IsSeparatorIn I M₀ {dt.h u} {dt.h v} from ⟨hcl, hsep⟩))
      hr hΔT hr₁ hr₂ hpair hD₁T
      (hCeq.symm ▸ hsub.trans inter_subset_left)
      (hCeq.symm ▸ hnear) hΔ₁ hΔ₂ hU hΔU hUI hUHK hRU hFU hfin hcover hG
      (IsCanonicalTower.oddPiece_isPolyhedron d hconfig j) hD₂T hisolated
  have hout : M \ U = M₀ \ U := hprot.1.trans (congrArg (fun s : Set E3 => s \ U) hCeq)
  have hP : d.P' ∈ M := (hprot.2.symm.subset ⟨hCeq.symm ▸ hP₀, mem_singleton _⟩).1
  have hMI : M ⊆ I := by
    intro x hxM
    by_cases hxU : x ∈ U
    · exact hUI hxU
    · exact hM₀I (hout.subset ⟨hxM, hxU⟩).1
  have hL'carrier : L' ⊆ d.φ '' d.S (2 * i) ∪ d.φ '' d.S (2 * j + 1) := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl (hUouter hxU)
    · have hxL : x ∈ L := (hL'out.subset ⟨hx, hxU⟩).1
      exact Or.inr (hboundary_outer _ hxL.1)
  exact ⟨j, r '' stdSimplexBoundary 2, M, L', U, hj, hG, hU, hUI, hMsep, hP, hMI,
    hout, hMeq, hL'carrier, hL'out, hseams, hdecrease, hL'poly⟩

open Classical in
theorem exists_initialSurface_split (dt : TubeData)
    (hfacesFinite : dt.facesFinite) (honeDimensional : dt.oneDimensional)
    (hhasEdge : dt.hasEdge) (hisNeighborhood : dt.isNeighborhood)
    (hderivedModel : dt.derivedModel) (hdualBall : dt.dualBall)
    (hsplitCell : dt.splitCell) (hunionEq : dt.unionEq)
    (hsplitProper : dt.splitProper) (hsplitSeparates : dt.splitSeparates)
    (hfreeFaceConnected : dt.freeFaceConnected) (hisEmbedding : dt.isEmbedding)
    (himageEq : dt.imageEq)
    (hu : u ∈ dt.K.vertices) (hv : v ∈ dt.K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ dt.K.faces)
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart)
    (hannuliEq : d.annuliEq) (hsubsetW : d.subsetW) (hsubsetInterior : d.subsetInterior)
    (hcenterMemInterior : d.centerMemInterior) (hclosureLower : d.closureLower)
    (hclosureUpper : d.closureUpper) (hlocallyFinite : d.locallyFinite)
    (hI : d.I = interior (dt.h '' dt.C u ∪ dt.h '' dt.C v))
    (havoid : ∀ k : ℤ, Disjoint (d.φ '' d.S k) ({dt.h u, dt.h v} : Set E3))
    (hcl : IsClosed (((↑) : interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) → E3) ⁻¹'
      initialSurface d.S'' d.T'' d.P'))
    (hsep : Separates (((↑) : interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) → E3) ⁻¹'
        initialSurface d.S'' d.T'' d.P')
      (((↑) : interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) → E3) ⁻¹' {dt.h u})
      (((↑) : interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) → E3) ⁻¹' {dt.h v}))
    (h303 : SeparationPreservingAnnularSplit) (i : ℤ)
    (hnull : ∃ G ∈ evenTorusSeams d.T'' i, boundsDiskIn G (d.T'' (2 * i))) :
    ∃ (j : ℤ) (G M L' U : Set E3), (j = i - 1 ∨ j = i) ∧
      G ∈ traceCircles (canonicalOddPiece d.S'' d.T'' j) (d.T'' (2 * i)) ∧
      IsOpen U ∧ U ⊆ interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) ∧
      IsSeparatorIn (interior (dt.h '' dt.C u ∪ dt.h '' dt.C v)) M {dt.h u} {dt.h v} ∧
      d.P' ∈ M ∧ M ⊆ interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) ∧
      M \ U = initialSurface d.S'' d.T'' d.P' \ U ∧
      M = (initialSurface d.S'' d.T'' d.P' \ (d.T'' (2 * i) ∪ canonicalOddPiece d.S'' d.T'' j)) ∪
        (d.T'' (2 * i) ∪ L') ∧
      L' ⊆ d.φ '' d.S (2 * i) ∪ d.φ '' d.S (2 * j + 1) ∧
      L' \ U = canonicalOddPiece d.S'' d.T'' j \ U ∧
      traceCircles L' (d.T'' (2 * i)) =
        traceCircles (canonicalOddPiece d.S'' d.T'' j) (d.T'' (2 * i)) \ {G} ∧
      nullTraceCount L' (d.T'' (2 * i)) <
        nullTraceCount (canonicalOddPiece d.S'' d.T'' j) (d.T'' (2 * i))  := by
  obtain ⟨j, G, M, L', U, hj, hG, hU, hUI, hMsep, hP, hMI, hout, heq,
      hcarrier, hL'out, hseams, hdecrease, -⟩ :=
    exists_polyhedral_initialSurface_split dt hfacesFinite honeDimensional hhasEdge hisNeighborhood
      hderivedModel hdualBall hsplitCell hunionEq hsplitProper hsplitSeparates hfreeFaceConnected
      hisEmbedding himageEq hu hv huv he d hconfig hapart hannuliEq hsubsetW hsubsetInterior
      hcenterMemInterior hclosureLower hclosureUpper hlocallyFinite hI havoid hcl hsep h303 i hnull
  exact ⟨j, G, M, L', U, hj, hG, hU, hUI, hMsep, hP, hMI, hout, heq,
    hcarrier, hL'out, hseams, hdecrease⟩

end DifferentialGeometry.Topology.PiecewiseLinear
