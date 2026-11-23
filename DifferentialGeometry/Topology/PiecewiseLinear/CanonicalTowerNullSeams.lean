/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CanonicalTowerInnermostSeam
public import DifferentialGeometry.Topology.PiecewiseLinear.CanonicalTowerWindowSurface
public import DifferentialGeometry.Topology.PiecewiseLinear.CollaredTraceUnion
public import DifferentialGeometry.Topology.PiecewiseLinear.SeparatingSurfaceNullSeams
public import DifferentialGeometry.Topology.PiecewiseLinear.TubePairInterior

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {u v : E3}

open Classical in
theorem exists_initialSurface_orientable_nullTraceCount_eq_zero
    [inst : DecidableEq E3] (dt : TubeData)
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
    (h303 : SeparationPreservingAnnularSplit) (i : ℤ) :
    ∃ (M : Set E3) (Q : Geometry.SimplicialComplex ℝ E3) (hQfin : Q.faces.Finite),
      letI := hQfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 Q ∧ IsOrientable 2 Q ∧
      HasFiniteCollaredTrace Q.space (d.T'' (2 * i)) ∧
      nullTraceCount Q.space (d.T'' (2 * i)) = 0 ∧
      IsSeparatorIn (interior (dt.h '' dt.C u ∪ dt.h '' dt.C v)) M {dt.h u} {dt.h v} ∧
      d.P' ∈ M ∧ M ⊆ interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) ∧
      M \ interior (d.φ '' d.S (2 * i)) = initialSurface d.S'' d.T'' d.P' \ interior (d.φ '' d.S (2 * i)) ∧
      M = (initialSurface d.S'' d.T'' d.P' \ (d.T'' (2 * i) ∪
        (canonicalOddPiece d.S'' d.T'' (i - 1) ∪ canonicalOddPiece d.S'' d.T'' i))) ∪
          (d.T'' (2 * i) ∪ Q.space) ∧
      Q.space ⊆ (d.φ '' d.S (2 * i - 1) ∪ d.φ '' d.S (2 * i)) ∪ d.φ '' d.S (2 * i + 1) ∧
      Q.space \ interior (d.φ '' d.S (2 * i)) =
        (canonicalOddPiece d.S'' d.T'' (i - 1) ∪ canonicalOddPiece d.S'' d.T'' i) \
          interior (d.φ '' d.S (2 * i)) ∧
      traceCircles Q.space (d.T'' (2 * i)) ⊆ evenTorusSeams d.T'' i ∧
      (boundaryComplex 2 Q).space ∩ interior (d.φ '' d.S (2 * i)) ⊆ d.T'' (2 * i) ∧
      (boundaryComplex 2 Q).space ⊆
        (canonicalOddPiece d.S'' d.T'' (i - 1) ∩ (d.T'' (2 * i - 2) ∪ d.T'' (2 * i))) ∪
          (canonicalOddPiece d.S'' d.T'' i ∩ (d.T'' (2 * i) ∪ d.T'' (2 * i + 2))) ∧
      (boundaryComplex 2 Q).space \ interior (d.φ '' d.S (2 * i)) =
        ((canonicalOddPiece d.S'' d.T'' (i - 1) ∩ (d.T'' (2 * i - 2) ∪ d.T'' (2 * i))) ∪
          (canonicalOddPiece d.S'' d.T'' i ∩ (d.T'' (2 * i) ∪ d.T'' (2 * i + 2)))) \
            interior (d.φ '' d.S (2 * i))  := by
  have hd : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst inst
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let ht : IsTube dt.K dt.N dt.C dt.D dt.Dbd dt.h dt.N' :=
    TubeData.toIsTube dt hfacesFinite honeDimensional hhasEdge hisNeighborhood hderivedModel
      hdualBall hsplitCell hunionEq hsplitProper hsplitSeparates hfreeFaceConnected hisEmbedding
      himageEq
  let tw : IsCanonicalTower d.φ d.Pt d.Dp d.Dpint d.J d.A d.S d.T d.S'' d.T'' d.Dimg d.Dbdimg
      d.W d.I d.P' :=
    CanonicalTowerData.toIsCanonicalTower d hconfig hapart hannuliEq hsubsetW hsubsetInterior
      hcenterMemInterior hclosureLower hclosureUpper hlocallyFinite
  have hboundary_outer : ∀ n : ℤ, d.T'' n ⊆ d.φ '' d.S n := fun n =>
    (IsCanonicalTower.boundary_subset_solid d hconfig n).trans
      (IsCanonicalTower.solid_subset_outer d hconfig n)
  let I := interior (dt.h '' dt.C u ∪ dt.h '' dt.C v)
  have hsubsetInteriorI : ∀ n : ℤ, d.φ '' d.S n ⊆ I := by
    intro n
    rw [show I = d.I from hI.symm]
    exact hsubsetInterior n
  let M₀ := initialSurface d.S'' d.T'' d.P'
  let L := canonicalOddPiece d.S'' d.T'' (i - 1) ∪ canonicalOddPiece d.S'' d.T'' i
  let R := M₀ \ (d.T'' (2 * i) ∪ L)
  let O := interior (d.φ '' d.S (2 * i))
  have hleft := tw.hasFiniteCollaredTrace_oddPiece i (i - 1) (Or.inl rfl)
  have hright := tw.hasFiniteCollaredTrace_oddPiece i i (Or.inr rfl)
  have hdis : Disjoint (canonicalOddPiece d.S'' d.T'' (i - 1)) (canonicalOddPiece d.S'' d.T'' i) :=
    (hapart (2 * (i - 1) + 1) (2 * i + 1) (by rw [le_abs]; omega)).mono
      (fun x hx => hboundary_outer _ hx.1)
      (fun x hx => hboundary_outer _ hx.1)
  have hstate : HasFiniteCollaredTrace L (d.T'' (2 * i)) := hleft.union_of_disjoint hright hdis
  obtain ⟨X, hXfin, hX, hXo, hXspace, hXb, hBoundary⟩ := tw.exists_adjacentOdd_surface i
  let _ : Finite X.faces := hXfin.to_subtype
  have hstateX : HasFiniteCollaredTrace X.space (d.T'' (2 * i)) := hXspace.symm ▸ hstate
  have hTL : d.T'' (2 * i) ∪ L ⊆ M₀ := by
    rw [show M₀ = initialSurface d.S'' d.T'' d.P' from rfl, IsCanonicalTower.initialSurface_eq_iUnion d hconfig hapart]
    rintro x (hx | hx | hx)
    · exact Or.inl (mem_iUnion.mpr ⟨i, Or.inl hx⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨i - 1, Or.inr hx⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨i, Or.inr hx⟩)
  have hCeq : R ∪ (d.T'' (2 * i) ∪ L) = M₀ := by
    refine Subset.antisymm (union_subset sdiff_subset hTL) ?_
    intro x hx
    by_cases hxTL : x ∈ d.T'' (2 * i) ∪ L
    · exact Or.inr hxTL
    · exact Or.inl ⟨hx, hxTL⟩
  have hM₀I : M₀ ⊆ I := by
    rw [show I = d.I from hI.symm]
    rw [show M₀ = initialSurface d.S'' d.T'' d.P' from rfl, IsCanonicalTower.initialSurface_eq_iUnion d hconfig hapart]
    refine union_subset (iUnion_subset fun k => union_subset ?_ ?_)
      (singleton_subset_iff.mpr hcenterMemInterior)
    · exact (hboundary_outer _).trans (hsubsetInterior _)
    · exact fun x hx => hsubsetInterior _ (hboundary_outer _ hx.1)
  have hTO : d.T'' (2 * i) ⊆ O := by
    have hinner : d.S'' (2 * i) ⊆ O := by
      simpa [O] using (hconfig (2 * i)).innerSubset 0
    exact (IsCanonicalTower.boundary_subset_solid d hconfig _).trans hinner
  have hRO : Disjoint R O := by
    apply disjoint_left.mpr
    rintro x ⟨hxM, hxTL⟩ hxO
    rw [show M₀ = initialSurface d.S'' d.T'' d.P' from rfl, IsCanonicalTower.initialSurface_eq_iUnion d hconfig hapart] at hxM
    rcases hxM with hxM | hxP
    · obtain ⟨k, hxT | hxL⟩ := mem_iUnion.mp hxM
      · have hki : k = i := by
          by_contra hne
          exact disjoint_left.mp (hapart (2 * i) (2 * k) (by rw [le_abs]; omega))
            (interior_subset hxO) (hboundary_outer _ hxT)
        exact hxTL (Or.inl (hki ▸ hxT))
      · have hki : k = i - 1 ∨ k = i := by
          by_contra hne
          push Not at hne
          exact disjoint_left.mp (hapart (2 * i) (2 * k + 1) (by rw [le_abs]; omega))
            (interior_subset hxO) (hboundary_outer _ hxL.1)
        exact hxTL (Or.inr (hki.elim (fun he => Or.inl (he ▸ hxL))
          (fun he => Or.inr (he ▸ hxL))))
    · exact tw.center_notMem_interior_outer _ (hxP ▸ hxO)
  have hFO : Disjoint ({d.P'} : Set E3) O := disjoint_left.mpr fun x hx hxO =>
    tw.center_notMem_interior_outer _ (hx ▸ hxO)
  have hOHK : Disjoint O (({dt.h u} : Set E3) ∪ {dt.h v}) := by
    apply disjoint_left.mpr
    intro x hxO hxV
    exact disjoint_left.mp (havoid (2 * i)) (interior_subset hxO)
      (by simpa only [mem_union, mem_insert_iff, mem_singleton_iff] using hxV)
  have huI : dt.h u ∈ I := interior_mono subset_union_left (ht.mem_interior_image_dualCell hu)
  have hvI : dt.h v ∈ I := interior_mono subset_union_right (ht.mem_interior_image_dualCell hv)
  have huv' : dt.h u ≠ dt.h v := fun heq => huv (ht.injOn
    (ht.dualCell_subset hu (interior_subset (ht.mem_interior_dualCell hu)))
    (ht.dualCell_subset hv (interior_subset (ht.mem_interior_dualCell hv))) heq)
  obtain ⟨Q, hQfin, -, hQ, hQo, hstate', hsep', hMI, hprot, hout, hsub, hzero,
      hQboundary, hBsub, hBout, -, -⟩ :=
    hX.exists_separating_nullTraceCount_eq_zero X hXo hstateX
      (tw.boundary_isPLTorus (2 * i)) h303 isOpen_interior
      (ht.isConnected_interior_image_pair hu hv huv (by
        exact (congrArg (fun d : DecidableEq E3 =>
          @insert E3 (Finset E3) (@Finset.instInsert E3 d) u {v} ∈ dt.K.faces)
            (Subsingleton.elim _ _)).mp he))
      (singleton_subset_iff.mpr huI) (singleton_subset_iff.mpr hvI)
      (by simpa only [disjoint_singleton_left, mem_singleton_iff] using huv')
      (isClosed_singleton.preimage continuous_subtype_val)
      (isClosed_singleton.preimage continuous_subtype_val)
      (by rw [hXspace, hCeq]; exact hM₀I) (by rw [hXspace, hCeq]; exact ⟨hcl, hsep⟩)
      isOpen_interior hTO (interior_subset.trans (hsubsetInteriorI _)) hOHK hRO hFO hBoundary
  let _ : Finite Q.faces := hQfin.to_subtype
  let L' := Q.space
  rw [hXspace] at hprot hout hsub
  have hP : d.P' ∈ R ∪ (d.T'' (2 * i) ∪ L') :=
    (hprot.2.symm.subset ⟨hCeq.symm ▸ (show d.P' ∈ M₀ from Or.inr rfl), rfl⟩).1
  refine ⟨R ∪ (d.T'' (2 * i) ∪ L'), Q, hQfin, hQ, hQo, hstate', hzero, hsep', hP, hMI,
    hprot.1.trans (congrArg (fun Z : Set E3 => Z \ O) hCeq), rfl, ?_, hout, ?_, hQboundary,
    hBsub.trans hXb.subset, ?_⟩
  · intro x hxL'
    by_cases hxO : x ∈ O
    · exact Or.inl (Or.inr (interior_subset hxO))
    · have hxL : x ∈ L := (hout.subset ⟨hxL', hxO⟩).1
      rcases hxL with hxL | hxL
      · exact Or.inl (Or.inl (by
          simpa only [show 2 * (i - 1) + 1 = 2 * i - 1 by omega] using
            hboundary_outer _ hxL.1))
      · exact Or.inr (hboundary_outer _ hxL.1)
  · have heq := traceCircles_eq_union_of_disjoint hleft.finiteTrace hright.finiteTrace
      hleft.traceCover hright.traceCover hdis
    intro G hG
    rcases heq.subset (hsub hG) with hG | hG
    · left
      simpa only [traceCircles, IsCanonicalTower.oddPiece_inter_even d hconfig hapart,
        show 2 * (i - 1) + 1 = 2 * i - 1 by omega] using hG
    · right
      simpa only [traceCircles, IsCanonicalTower.oddPiece_inter_even d hconfig hapart, inter_comm] using hG
  · rw [hXb] at hBout
    exact hBout

open Classical in
theorem exists_initialSurface_nullTraceCount_eq_zero (dt : TubeData)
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
    (h303 : SeparationPreservingAnnularSplit) (i : ℤ) :
    ∃ M L' : Set E3, HasFiniteCollaredTrace L' (d.T'' (2 * i)) ∧
      nullTraceCount L' (d.T'' (2 * i)) = 0 ∧
      IsSeparatorIn (interior (dt.h '' dt.C u ∪ dt.h '' dt.C v)) M {dt.h u} {dt.h v} ∧
      d.P' ∈ M ∧ M ⊆ interior (dt.h '' dt.C u ∪ dt.h '' dt.C v) ∧
      M \ interior (d.φ '' d.S (2 * i)) = initialSurface d.S'' d.T'' d.P' \ interior (d.φ '' d.S (2 * i)) ∧
      M = (initialSurface d.S'' d.T'' d.P' \ (d.T'' (2 * i) ∪
        (canonicalOddPiece d.S'' d.T'' (i - 1) ∪ canonicalOddPiece d.S'' d.T'' i))) ∪
          (d.T'' (2 * i) ∪ L') ∧
      L' ⊆ (d.φ '' d.S (2 * i - 1) ∪ d.φ '' d.S (2 * i)) ∪ d.φ '' d.S (2 * i + 1) ∧
      L' \ interior (d.φ '' d.S (2 * i)) =
        (canonicalOddPiece d.S'' d.T'' (i - 1) ∪ canonicalOddPiece d.S'' d.T'' i) \
          interior (d.φ '' d.S (2 * i)) ∧
      traceCircles L' (d.T'' (2 * i)) ⊆ evenTorusSeams d.T'' i  := by
  obtain ⟨M, Q, -, -, -, hstate, hzero, hsep', hP, hMI, hout, heq,
      hcarrier, hLout, htrace, -, -, -⟩ :=
    exists_initialSurface_orientable_nullTraceCount_eq_zero dt hfacesFinite honeDimensional
      hhasEdge hisNeighborhood hderivedModel hdualBall hsplitCell hunionEq hsplitProper
      hsplitSeparates hfreeFaceConnected hisEmbedding himageEq hu hv huv he d hconfig hapart
      hannuliEq hsubsetW hsubsetInterior hcenterMemInterior hclosureLower hclosureUpper
      hlocallyFinite hI havoid hcl hsep h303 i
  exact ⟨M, Q.space, hstate, hzero, hsep', hP, hMI, hout, heq, hcarrier, hLout, htrace⟩

end DifferentialGeometry.Topology.PiecewiseLinear
