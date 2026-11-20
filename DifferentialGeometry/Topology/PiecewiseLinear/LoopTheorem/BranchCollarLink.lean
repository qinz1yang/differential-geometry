/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedIntervalLink
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarFibers
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneCollar.Defs

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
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
theorem exists_derived_collar_arm_parameters (hD : NormalSingularCellData D BdM B)
    {ι : M → E} (hι : Function.Injective ι) (hPL : IsPiecewiseAffineOn (ι ∘ D) D.domain)
    {c : hD.singularSet.Branch} (d : TwoSidedBranchCollarData)
    (hpre : d.branchPreimage hD c) (hCint : d.subsetInterior D)
    (hpl : d.isPLHomeomorphOn) (hfix : d.fixesZero)
    (hdpp : d.doublePointPreimageInter D)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ d.J)
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (haR : {ι (D a)} ∈ R.faces)
    (hpos : (PiecewiseLinear.restrict R
      ((fun t : ℝ => ι (D (d.ρ (a, t)))) '' Icc 0 1)).space =
        (fun t : ℝ => ι (D (d.ρ (a, t)))) '' Icc 0 1)
    (hneg : (PiecewiseLinear.restrict R
      ((fun t : ℝ => ι (D (d.ρ (a, t)))) '' Icc (-1) 0)).space =
        (fun t : ℝ => ι (D (d.ρ (a, t)))) '' Icc (-1) 0) :
    ∃ vP ∈ Ioc (0 : ℝ) 1, ∃ vM ∈ Ico (-1 : ℝ) 0,
      (derivedNeighborhoodCellBase R {ι (D a)}).space ∩
        ((fun t : ℝ => ι (D (d.ρ (a, t)))) '' Icc 0 1) = {ι (D (d.ρ (a, vP)))} ∧
      (derivedNeighborhoodCellBase R {ι (D a)}).space ∩
        ((fun t : ℝ => ι (D (d.ρ (a, t)))) '' Icc (-1) 0) = {ι (D (d.ρ (a, vM)))} := by
  let F : ℝ → E := fun t => ι (D (d.ρ (a, t)))
  have hF := isPLHomeomorphOn_collarFiber_of_components hD d hι hPL hpre hCint hpl hfix hdpp ha
  have hF0 : F 0 = ι (D a) := congrArg (ι ∘ D) (hfix a ha)
  let AP := PiecewiseLinear.restrict R (F '' Icc 0 1)
  let AM := PiecewiseLinear.restrict R (F '' Icc (-1) 0)
  let _ : Finite AP.faces := (restrict_faces_finite R _).to_subtype
  let _ : Finite AM.faces := (restrict_faces_finite R _).to_subtype
  have hFP : IsPLHomeomorphOn F (Icc 0 1) AP.space := by
    rw [show AP.space = F '' Icc 0 1 from hpos]
    exact hF.restrict isHPolytope_Icc.isPolyhedron
      (Icc_subset_Icc (by norm_num) le_rfl)
  have hFM : IsPLHomeomorphOn F (Icc (-1) 0) AM.space := by
    rw [show AM.space = F '' Icc (-1) 0 from hneg]
    exact hF.restrict isHPolytope_Icc.isPolyhedron
      (Icc_subset_Icc le_rfl (by norm_num))
  obtain ⟨vP, hvP, hneP, hlinkP⟩ := exists_derived_interval_link_parameter R AP
    (restrict_faces_subset R _) (by norm_num : (0 : ℝ) < 1) hFP haR (Or.inl hF0.symm)
  obtain ⟨vM, hvM, hneM, hlinkM⟩ := exists_derived_interval_link_parameter R AM
    (restrict_faces_subset R _) (by norm_num : (-1 : ℝ) < 0) hFM haR (Or.inr hF0.symm)
  have hP : 0 < vP := lt_of_le_of_ne hvP.1 fun h => hneP ((congrArg F h.symm).trans hF0)
  have hM : vM < 0 := lt_of_le_of_ne hvM.2 fun h => hneM ((congrArg F h).trans hF0)
  exact ⟨vP, ⟨hP, hvP.2⟩, vM, ⟨hvM.1, hM⟩, by rwa [hpos] at hlinkP, by rwa [hneg] at hlinkM⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem collar_arm_inter_branchCarrier (hD : NormalSingularCellData D BdM B)
    {ι : M → E} (hι : Function.Injective ι)
    {c : hD.singularSet.Branch} (d : TwoSidedBranchCollarData)
    (hpre : d.branchPreimage hD c) (hCint : d.subsetInterior D)
    (hpl : d.isPLHomeomorphOn) (hfix : d.fixesZero)
    (hdpp : d.doublePointPreimageInter D)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ d.J) {I : Set ℝ}
    (hI : I ⊆ Icc (-1 : ℝ) 1) (h0 : (0 : ℝ) ∈ I) :
    ((fun t : ℝ => ι (D (d.ρ (a, t)))) '' I) ∩ ι '' hD.singularSet.branchCarrier c =
      {ι (D a)} := by
  have hρ0 : d.ρ (a, 0) = a := hfix a ha
  ext y
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, z, hz, hzy⟩
    have heq : z = D (d.ρ (a, t)) := hι hzy
    have ht0 : t = 0 := (mem_branchCarrier_collarFiber_iff_of_components hD d hpre hCint hpl hfix hdpp ha (hI ht)).mp (heq ▸ hz)
    change ι (D (d.ρ (a, t))) = ι (D a)
    rw [ht0, hρ0]
  · rintro rfl
    refine ⟨⟨0, h0, congrArg (ι ∘ D) hρ0⟩, D a, ?_, rfl⟩
    exact (show a ∈ hD.branchPreimage c from hpre.symm ▸ ha).2

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData
