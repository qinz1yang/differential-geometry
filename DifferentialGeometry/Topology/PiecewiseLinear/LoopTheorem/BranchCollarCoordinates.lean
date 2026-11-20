/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarFibers
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneCollar.Defs
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamTubePages

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {D : SingularTwoCell M} {BdM B : Set M}

omit [T2Space M] in
private theorem mem_branchCarrier_collarFiber_iff_of_components
    (hD : NormalSingularCellData D BdM B) (c : hD.singularSet.Branch)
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

omit [T2Space M] in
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

theorem exists_open_branchCarrier_preimage_subset_collar (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (d : TwoSidedBranchCollarData)
    (hpre : d.branchPreimage hD c) (hnhds : d.mem_nhds) :
    ∃ U : Set M, IsOpen U ∧ hD.singularSet.branchCarrier c ⊆ U ∧
      D.domain ∩ D ⁻¹' U ⊆ interior d.C := by
  have hclosed : IsClosed (D '' (D.domain \ interior d.C)) :=
    ((D.isPLBall_domain.isPolyhedron.isCompact.diff isOpen_interior).image_of_continuousOn
      (D.continuousOn.mono sdiff_subset)).isClosed
  refine ⟨(D '' (D.domain \ interior d.C))ᶜ, hclosed.isOpen_compl, ?_, ?_⟩
  · intro y hy
    rintro ⟨x, ⟨hxD, hxC⟩, hxy⟩
    have hxpre : x ∈ hD.branchPreimage c := ⟨hxD, by
      change D x ∈ hD.singularSet.branchCarrier c
      rwa [hxy]⟩
    have hxJ : x ∈ d.J := hpre ▸ hxpre
    exact hxC (mem_interior_iff_mem_nhds.mpr (hnhds x hxJ))
  · rintro x ⟨hxD, hxU⟩
    by_contra hxC
    exact hxU ⟨x, ⟨hxD, hxC⟩, rfl⟩

omit [T2Space M] in
theorem invFunOn_branchCollar_apply (d : TwoSidedBranchCollarData)
    (hCint : d.subsetInterior D) (hpl : d.isPLHomeomorphOn)
    (hfix : d.fixesZero) (hdpp : d.doublePointPreimageInter D)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ d.J) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (ht0 : t ≠ 0) :
    Function.invFunOn (D ∘ d.ρ) (d.J ×ˢ Icc (-1 : ℝ) 1) (D (d.ρ (a, t))) = (a, t) := by
  have hex : ∃ p ∈ d.J ×ˢ Icc (-1 : ℝ) 1, (D ∘ d.ρ) p = D (d.ρ (a, t)) :=
    ⟨(a, t), ⟨ha, ht⟩, rfl⟩
  have hmem := Function.invFunOn_mem hex
  have heq := Function.invFunOn_eq hex
  have h := eq_of_apply_eq_of_components d hCint hpl hfix hdpp ha ht ht0
    hmem.1 hmem.2 heq.symm
  exact Prod.ext h.1.symm h.2.symm

theorem continuousOn_invFunOn_branchCollar (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (d : TwoSidedBranchCollarData)
    (hJ : IsCompact d.J) (hpre : d.branchPreimage hD c)
    (hCint : d.subsetInterior D) (hpl : d.isPLHomeomorphOn)
    (hfix : d.fixesZero) (hdpp : d.doublePointPreimageInter D) :
    ContinuousOn (Function.invFunOn (D ∘ d.ρ) (d.J ×ˢ Icc (-1 : ℝ) 1))
      (D '' d.C \ hD.singularSet.branchCarrier c) := by
  have hCdom : d.C ⊆ D.domain := hCint.trans interior_subset
  have hf : ContinuousOn (D ∘ d.ρ) (d.J ×ˢ Icc (-1 : ℝ) 1) :=
    D.continuousOn.comp hpl.isPiecewiseAffineOn.continuousOn
      (fun p hp => hCdom (hpl.bijOn.mapsTo hp))
  apply continuousOn_invFunOn_of_isCompact_of_forall_eq (hJ.prod isCompact_Icc) hf
  · intro y hy
    obtain ⟨x, hxC, hxy⟩ := hy.1
    obtain ⟨p, hp, hpx⟩ := hpl.bijOn.surjOn hxC
    exact ⟨p, hp, (congrArg D hpx).trans hxy⟩
  · intro p hp q hq hpq hpW
    have hp0 : p.2 ≠ 0 := by
      intro hp0
      exact hpW.2 ((mem_branchCarrier_collarFiber_iff_of_components hD c d hpre hCint hpl
        hfix hdpp hp.1 hp.2).mpr hp0)
    have heq := eq_of_apply_eq_of_components d hCint hpl hfix hdpp hp.1 hp.2 hp0 hq.1 hq.2 hpq
    exact Prod.ext heq.1 heq.2

omit [T2Space M] in
theorem invFunOn_branchCollar_mem (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (d : TwoSidedBranchCollarData)
    (hpre : d.branchPreimage hD c) (hCint : d.subsetInterior D)
    (hpl : d.isPLHomeomorphOn) (hfix : d.fixesZero)
    (hdpp : d.doublePointPreimageInter D) {y : M}
    (hy : y ∈ D '' d.C \ hD.singularSet.branchCarrier c) :
    let p := Function.invFunOn (D ∘ d.ρ) (d.J ×ˢ Icc (-1 : ℝ) 1) y
    p ∈ d.J ×ˢ Icc (-1 : ℝ) 1 ∧ p.2 ≠ 0 ∧ D (d.ρ p) = y := by
  dsimp only
  obtain ⟨x, hxC, hxy⟩ := hy.1
  obtain ⟨p, hp, hpx⟩ := hpl.bijOn.surjOn hxC
  have hf : (D ∘ d.ρ) p = y := (congrArg D hpx).trans hxy
  have hp0 : p.2 ≠ 0 := by
    intro hp0
    exact hy.2 (hf ▸ (mem_branchCarrier_collarFiber_iff_of_components hD c d hpre hCint hpl
      hfix hdpp hp.1 hp.2).mpr hp0)
  have hinv : Function.invFunOn (D ∘ d.ρ) (d.J ×ˢ Icc (-1 : ℝ) 1) y = p := by
    rw [← hf]
    exact invFunOn_branchCollar_apply d hCint hpl hfix hdpp hp.1 hp.2 hp0
  rw [hinv]
  exact ⟨hp, hp0, hf⟩

theorem collar_side_eq_of_isPreconnected (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (d : TwoSidedBranchCollarData)
    (hJ : IsCompact d.J) (hpre : d.branchPreimage hD c)
    (hCint : d.subsetInterior D) (hpl : d.isPLHomeomorphOn)
    (hfix : d.fixesZero) (hdpp : d.doublePointPreimageInter D)
    {U : Set M} (hU : U ⊆ D '' d.C \ hD.singularSet.branchCarrier c)
    (hconn : IsPreconnected U) {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ d.J) (hb : b ∈ d.J)
    {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1)
    (hsa : D (d.ρ (a, s)) ∈ U) (htb : D (d.ρ (b, t)) ∈ U) :
    (0 < s ↔ 0 < t) := by
  let v : M → ℝ := fun y => (Function.invFunOn (D ∘ d.ρ) (d.J ×ˢ Icc (-1 : ℝ) 1) y).2
  have hvc : ContinuousOn v U :=
    (continuousOn_invFunOn_branchCollar hD d hJ hpre hCint hpl hfix hdpp).snd.mono hU
  have hv0 : ∀ y ∈ U, v y ≠ 0 := fun y hy =>
    (invFunOn_branchCollar_mem hD d hpre hCint hpl hfix hdpp (hU hy)).2.1
  have hs0 : s ≠ 0 := fun h => (hU hsa).2
    ((mem_branchCarrier_collarFiber_iff_of_components hD c d hpre hCint hpl hfix hdpp ha hs).mpr h)
  have ht0 : t ≠ 0 := fun h => (hU htb).2
    ((mem_branchCarrier_collarFiber_iff_of_components hD c d hpre hCint hpl hfix hdpp hb ht).mpr h)
  have hvs : v (D (d.ρ (a, s))) = s :=
    congrArg Prod.snd (invFunOn_branchCollar_apply d hCint hpl hfix hdpp ha hs hs0)
  have hvt : v (D (d.ρ (b, t))) = t :=
    congrArg Prod.snd (invFunOn_branchCollar_apply d hCint hpl hfix hdpp hb ht ht0)
  constructor
  · intro hspos
    exact hvt ▸ hconn.lt_of_ne hvc hv0 ⟨D (d.ρ (a, s)), hsa, hvs.symm ▸ hspos⟩ htb
  · intro htpos
    exact hvs ▸ hconn.lt_of_ne hvc hv0 ⟨D (d.ρ (b, t)), htb, hvt.symm ▸ htpos⟩ hsa

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData
