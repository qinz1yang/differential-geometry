/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Covering.SheetTrace
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedIntervalLink
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarSides
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneCollar.Defs

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem eq_of_apply_eq_of_components
    (d : TwoSidedBranchCollarData) (hCint : d.subsetInterior D)
    (hpl : d.isPLHomeomorphOn) (hfix : d.fixesZero)
    (hdpp : d.doublePointPreimageInter D)
    {w w' : EuclideanSpace ℝ (Fin 2)} {v v' : ℝ}
    (hw : w ∈ d.J) (hv : v ∈ Icc (-1 : ℝ) 1) (hv0 : v ≠ 0) (hw' : w' ∈ d.J)
    (hv' : v' ∈ Icc (-1 : ℝ) 1) (heq : D (d.ρ (w, v)) = D (d.ρ (w', v'))) :
    w = w' ∧ v = v' := by
  have hx : d.ρ (w, v) ∈ d.C := hpl.bijOn.mapsTo ⟨hw, hv⟩
  have hy : d.ρ (w', v') ∈ d.C := hpl.bijOn.mapsTo ⟨hw', hv'⟩
  have hxd : d.ρ (w, v) ∈ D.domain := interior_subset (hCint hx)
  have hyd : d.ρ (w', v') ∈ D.domain := interior_subset (hCint hy)
  have hsame : d.ρ (w, v) = d.ρ (w', v') := by
    by_contra hne
    have hmem : d.ρ (w, v) ∈ doublePointPreimage (⇑D) D.domain :=
      ⟨hxd, d.ρ (w, v), hxd, d.ρ (w', v'), hyd, hne, rfl, heq.symm⟩
    have hJmem : d.ρ (w, v) ∈ d.J := hdpp.subset ⟨hmem, hx⟩
    have hpair : ((d.ρ (w, v), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) = (w, v) :=
      hpl.bijOn.injOn ⟨hJmem, by constructor <;> norm_num⟩ ⟨hw, hv⟩ (hfix _ hJmem)
    exact hv0 (congrArg Prod.snd hpair).symm
  have hpair : ((w, v) : EuclideanSpace ℝ (Fin 2) × ℝ) = (w', v') :=
    hpl.bijOn.injOn ⟨hw, hv⟩ ⟨hw', hv'⟩ hsame
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

private theorem mem_branchCarrier_collarFiber_iff_of_components
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    (d : TwoSidedBranchCollarData) (hpre : d.branchPreimage hD c)
    (hCint : d.subsetInterior D) (hpl : d.isPLHomeomorphOn)
    (hfix : d.fixesZero) (hdpp : d.doublePointPreimageInter D)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ d.J) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    D (d.ρ (a, t)) ∈ hD.singularSet.branchCarrier c ↔ t = 0 := by
  constructor
  · intro hmem
    have hxC : d.ρ (a, t) ∈ d.C := hpl.bijOn.mapsTo ⟨ha, ht⟩
    have hxD : d.ρ (a, t) ∈ D.domain := interior_subset (hCint hxC)
    have hxJ : d.ρ (a, t) ∈ d.J := hdpp.subset
      ⟨⟨hxD, hD.singularSet.branchCarrier_subset_doublePointSet c hmem⟩, hxC⟩
    have heq : (d.ρ (a, t), (0 : ℝ)) = (a, t) :=
      hpl.bijOn.injOn ⟨hxJ, by constructor <;> norm_num⟩ ⟨ha, ht⟩ (hfix _ hxJ)
    exact (congrArg Prod.snd heq).symm
  · rintro rfl
    rw [hfix a ha]
    exact (hpre.symm ▸ ha).2

private theorem isPLHomeomorphOn_collarFiber_of_components
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    (d : TwoSidedBranchCollarData) {ι : M → E} (hι : Function.Injective ι)
    (hPL : IsPiecewiseAffineOn (ι ∘ D) D.domain)
    (hpre : d.branchPreimage hD c) (hCint : d.subsetInterior D)
    (hpl : d.isPLHomeomorphOn) (hfix : d.fixesZero)
    (hdpp : d.doublePointPreimageInter D)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ d.J) :
    IsPLHomeomorphOn (fun t : ℝ => ι (D (d.ρ (a, t)))) (Icc (-1 : ℝ) 1)
      ((fun t : ℝ => ι (D (d.ρ (a, t)))) '' Icc (-1 : ℝ) 1) := by
  let A : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    (AffineMap.const ℝ ℝ a).prod (AffineMap.id ℝ ℝ)
  have hA : IsPiecewiseAffineOn A (Icc (-1 : ℝ) 1) :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope A isHPolytope_Icc
  have hAmaps : MapsTo A (Icc (-1 : ℝ) 1) (d.J ×ˢ Icc (-1 : ℝ) 1) :=
    fun t ht => ⟨ha, ht⟩
  have hρA : IsPiecewiseAffineOn (fun t => d.ρ (a, t)) (Icc (-1 : ℝ) 1) := by
    exact (hpl.isPiecewiseAffineOn.comp hA).mono_of_isPolyhedron
      isHPolytope_Icc.isPolyhedron (fun t ht => ⟨ht, hAmaps ht⟩)
  have hmaps : MapsTo (fun t => d.ρ (a, t)) (Icc (-1 : ℝ) 1) D.domain :=
    fun t ht => interior_subset (hCint (hpl.bijOn.mapsTo ⟨ha, ht⟩))
  have hf : IsPiecewiseAffineOn (fun t => ι (D (d.ρ (a, t)))) (Icc (-1 : ℝ) 1) := by
    exact (hPL.comp hρA).mono_of_isPolyhedron
      isHPolytope_Icc.isPolyhedron (fun t ht => ⟨ht, hmaps ht⟩)
  have hinj : InjOn (fun t => ι (D (d.ρ (a, t)))) (Icc (-1 : ℝ) 1) := by
    intro t ht s hs heq
    have hDeq : D (d.ρ (a, t)) = D (d.ρ (a, s)) := hι heq
    by_cases ht0 : t = 0
    · have hmem : D (d.ρ (a, s)) ∈ hD.singularSet.branchCarrier c := by
        rw [← hDeq, ht0, hfix a ha]
        exact (hpre.symm ▸ ha).2
      have hs0 : s = 0 :=
        (mem_branchCarrier_collarFiber_iff_of_components hD d hpre hCint hpl hfix hdpp ha hs).mp hmem
      exact ht0.trans hs0.symm
    · exact (eq_of_apply_eq_of_components d hCint hpl hfix hdpp ha ht ht0 ha hs hDeq).2
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron hf
    hinj.bijOn_image

open Classical in
theorem exists_derived_collar_ray_in_source_sheet (hD : NormalSingularCellData D BdM B)
    {ι : M → E} (hι : Function.Injective ι) (hPL : IsPiecewiseAffineOn (ι ∘ D) D.domain)
    {c : hD.singularSet.Branch} (d : TwoSidedBranchCollarData)
    (hpreBranch : d.branchPreimage hD c) (hCint : d.subsetInterior D)
    (hpl : d.isPLHomeomorphOn) (hfix : d.fixesZero)
    (hdpp : d.doublePointPreimageInter D)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ d.J)
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (haR : {ι (D a)} ∈ R.faces) (positive : Bool)
    (harm : (PiecewiseLinear.restrict R
      ((fun t : ℝ => ι (D (d.ρ (a, t)))) ''
        (if positive then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0))).space =
      (fun t : ℝ => ι (D (d.ρ (a, t)))) ''
        (if positive then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0))
    {A B : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (haA : a ∈ A)
    (hpre : ∀ x ∈ D.domain, ι (D x) ∈ (derivedNeighborhoodCell R {ι (D a)}).space → x ∈ A ∪ B) :
    ∃ v ∈ Icc (-1 : ℝ) 1, (if positive then 0 < v else v < 0) ∧
      d.ρ (a, v) ∈ A ∩ collarHalf d.J d.ρ positive ∧
      (derivedNeighborhoodCellBase R {ι (D a)}).space ∩
        ((fun t : ℝ => ι (D (d.ρ (a, t)))) ''
          (if positive then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0)) = {ι (D (d.ρ (a, v)))} := by
  let F : ℝ → E := fun t => ι (D (d.ρ (a, t)))
  let l : ℝ := if positive then 0 else -1
  let u : ℝ := if positive then 1 else 0
  have hlu : l < u := by cases positive <;> norm_num [l, u]
  have hI : Icc l u = (if positive then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0) := by
    cases positive <;> rfl
  have hIsub : Icc l u ⊆ Icc (-1 : ℝ) 1 := by
    cases positive <;> intro t ht <;> constructor <;> dsimp [l, u] at ht ⊢ <;>
      linarith [ht.1, ht.2]
  have h0 : (0 : ℝ) ∈ Icc l u := by cases positive <;> constructor <;> norm_num [l, u]
  have hFfull := isPLHomeomorphOn_collarFiber_of_components hD d hι hPL hpreBranch hCint hpl hfix hdpp ha
  have hF := hFfull.restrict (isHPolytope_Icc (a := l) (b := u)).isPolyhedron hIsub
  have hF0 : F 0 = ι (D a) := congrArg (ι ∘ D) (hfix a ha)
  let K := PiecewiseLinear.restrict R (F '' Icc l u)
  let _ : Finite K.faces := (restrict_faces_finite R _).to_subtype
  have hKspace : K.space = F '' Icc l u := by simpa only [K, hI, F] using harm
  have hFK : IsPLHomeomorphOn F (Icc l u) K.space := hKspace.symm ▸ hF
  have hpEnd : ι (D a) = F l ∨ ι (D a) = F u := by
    cases positive
    · exact Or.inr hF0.symm
    · exact Or.inl hF0.symm
  obtain ⟨v, hv, hne, hbase⟩ := exists_derived_interval_link_parameter R K
    (restrict_faces_subset R _) hlu hFK haR hpEnd
  have hcenterK : ι (D a) ∈ K.space := hF0 ▸ hFK.bijOn.mapsTo h0
  have hpK : {ι (D a)} ∈ K.faces := mem_faces_of_mem_openSimplex_of_mem_space
    (restrict_faces_subset R _) haR
    (by simpa only [Finset.centroid_singleton, id_eq] using
      centroid_mem_openSimplex (Finset.singleton_nonempty (ι (D a))))
    hcenterK
  have hsegment : (derivedNeighborhoodCell R {ι (D a)}).space ∩ K.space =
      segment ℝ (ι (D a)) (F v) := by
    simpa only [Finset.centroid_singleton, id_eq] using
      derivedNeighborhoodCell_inter_eq_segment_of_base_inter_singleton R K
        (restrict_faces_subset R _) hpK hbase
  have hρc : ContinuousOn (fun t : ℝ => d.ρ (a, t)) (Icc l u) :=
    hpl.isPiecewiseAffineOn.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨ha, hIsub ht⟩)
  have hTsub : segment ℝ (ι (D a)) (F v) ⊆ F '' Icc l u := by
    rw [← hKspace, ← hsegment]
    exact inter_subset_right
  have hTcell : segment ℝ (ι (D a)) (F v) ⊆
      (derivedNeighborhoodCell R {ι (D a)}).space := by
    rw [← hsegment]
    exact inter_subset_left
  have hvA : d.ρ (a, v) ∈ A := Covering.source_label_of_preconnected_image isCompact_Icc
    hF.isPiecewiseAffineOn.continuousOn hF.bijOn.injOn hρc hA hB hAB
    (convex_segment _ _).isPreconnected hTsub
    (fun t ht hFt => hpre _ (interior_subset (hCint
      (hpl.bijOn.mapsTo ⟨ha, hIsub ht⟩))) (hTcell hFt)) h0
    (by rwa [hfix a ha])
    (hF0.symm ▸ left_mem_segment ℝ (ι (D a)) (F v)) v hv (right_mem_segment ℝ _ _)
  have hv0 : v ≠ 0 := fun h => hne ((congrArg F h).trans hF0)
  have hvsign : if positive then 0 < v else v < 0 := by
    cases positive
    · exact lt_of_le_of_ne hv.2 hv0
    · exact lt_of_le_of_ne hv.1 hv0.symm
  refine ⟨v, hIsub hv, hvsign, ⟨hvA, ?_⟩, ?_⟩
  · refine ⟨(a, v), ⟨ha, ?_⟩, rfl⟩
    cases positive
    · have hvneg : v < 0 := by simpa using hvsign
      exact ⟨hv.1, hvneg.le⟩
    · have hvpos : 0 < v := by simpa using hvsign
      exact ⟨hvpos.le, hv.2⟩
  · rwa [hKspace, hI] at hbase

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData
