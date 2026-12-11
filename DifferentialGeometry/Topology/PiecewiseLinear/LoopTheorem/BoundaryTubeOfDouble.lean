/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.FourSpokeDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleFourPoints
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Topology.PiecewiseLinear.ConicalGermExtension
public import DifferentialGeometry.Topology.Compactness.UniformInjectivity
public import DifferentialGeometry.Topology.PiecewiseLinear.PLArcTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossQuarterLink
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDouble
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamResolvedCell
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscut
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryCrossing
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheoremLocalModels
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryHalfSpace
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBoundaryTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchTubeCharts
public import DifferentialGeometry.Analysis.FiniteDimensional.LinearFunctional
public import Mathlib.LinearAlgebra.Pi
public import DifferentialGeometry.Topology.PiecewiseLinear.ArcStraighteningEnds
public import DifferentialGeometry.Topology.PiecewiseLinear.ArcStraighteningStep
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchCrosscut
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchDeletion

public section

section FourSpokeAbstract

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open _root_.Schoenflies

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_of_fourSpokeChart
    {D : Set E} {D' : Set F} {D₀ D₀' A₁ A₂ : Set Plane} {c₀ c₀' : Plane}
    {T₀ T₀' : Fin 4 → Set Plane} {v₀ v₀' : Fin 4 → Plane}
    (hD₀ : IsPLBall 2 D₀) (hD₀' : IsPLBall 2 D₀')
    (hT₀ : ∀ i, IsPLBall 1 (T₀ i)) (hT₀' : ∀ i, IsPLBall 1 (T₀' i))
    (harc : ∀ i, IsArcBetween (T₀ i) c₀ (v₀ i))
    (harc' : ∀ i, IsArcBetween (T₀' i) c₀' (v₀' i))
    (hTD : ∀ i, T₀ i ⊆ D₀) (hTD' : ∀ i, T₀' i ⊆ D₀')
    (hTf : ∀ i, T₀ i ∩ frontier D₀ = {v₀ i}) (hTf' : ∀ i, T₀' i ∩ frontier D₀' = {v₀' i})
    (hTT : ∀ i j, i ≠ j → T₀ i ∩ T₀ j = {c₀}) (hTT' : ∀ i j, i ≠ j → T₀' i ∩ T₀' j = {c₀'})
    (hcut : IsCutPair (frontier D₀) (v₀ 0) (v₀ 2) A₁ A₂)
    (hv1 : v₀ 1 ∈ A₁) (hv3 : v₀ 3 ∈ A₂)
    {u : Plane → E} (hu : IsPLHomeomorphOn u D₀ D)
    {u' : Plane → F} (hu' : IsPLHomeomorphOn u' D₀' D')
    {π : Equiv.Perm (Fin 4)} {γ : E → F}
    (hγ : IsPLHomeomorphOn γ (u '' frontier D₀) (u' '' frontier D₀'))
    (hγv : ∀ i, γ (u (v₀ i)) = u' (v₀' (π i)))
    {Q : Fin 4 → E → F} (hQ : ∀ i, IsPLHomeomorphOn (Q i) (u '' T₀ i) (u' '' T₀' (π i)))
    (hQc : ∀ i, Q i (u c₀) = u' c₀') (hQv : ∀ i, Q i (u (v₀ i)) = γ (u (v₀ i))) :
    ∃ Φ : E → F, IsPLHomeomorphOn Φ D D' ∧ EqOn Φ γ (u '' frontier D₀) ∧
      (∀ i, EqOn Φ (Q i) (u '' T₀ i)) ∧ ∀ i, Φ '' (u '' T₀ i) = u' '' T₀' (π i) := by
  classical
  have hfrsub : frontier D₀ ⊆ D₀ := hD₀.isPolyhedron.isCompact.isClosed.frontier_subset
  have hfrsub' : frontier D₀' ⊆ D₀' := hD₀'.isPolyhedron.isCompact.isClosed.frontier_subset
  have hufr : IsPLHomeomorphOn u (frontier D₀) (u '' frontier D₀) :=
    hu.restrict hD₀.isPLSphere_frontier.isPolyhedron hfrsub
  have hu'fr : IsPLHomeomorphOn u' (frontier D₀') (u' '' frontier D₀') :=
    hu'.restrict hD₀'.isPLSphere_frontier.isPolyhedron hfrsub'
  have huT : ∀ i, IsPLHomeomorphOn u (T₀ i) (u '' T₀ i) :=
    fun i => hu.restrict (hT₀ i).isPolyhedron (hTD i)
  have hu'T : ∀ i, IsPLHomeomorphOn u' (T₀' i) (u' '' T₀' i) :=
    fun i => hu'.restrict (hT₀' i).isPolyhedron (hTD' i)
  have hvfr' : ∀ i, v₀' i ∈ frontier D₀' := fun i => ((hTf' i).symm.subset rfl).2
  have hg : IsPLHomeomorphOn (Function.invFunOn u' (frontier D₀') ∘ (γ ∘ u))
      (frontier D₀) (frontier D₀') := (hufr.trans hγ).trans hu'fr.symm
  have hgv : ∀ i, (Function.invFunOn u' (frontier D₀') ∘ (γ ∘ u)) (v₀ i) = v₀' (π i) := by
    intro i
    simp only [Function.comp_apply, hγv i]
    exact hu'fr.bijOn.invOn_invFunOn.1 (hvfr' (π i))
  have hq : ∀ i, IsPLHomeomorphOn (Function.invFunOn u' (T₀' (π i)) ∘ (Q i ∘ u))
      (T₀ i) (T₀' (π i)) := fun i => ((huT i).trans (hQ i)).trans (hu'T (π i)).symm
  have hqc : ∀ i, (Function.invFunOn u' (T₀' (π i)) ∘ (Q i ∘ u)) c₀ = c₀' := by
    intro i
    simp only [Function.comp_apply, hQc i]
    exact (hu'T (π i)).bijOn.invOn_invFunOn.1 (harc' (π i)).left_mem
  have hqv : ∀ i, (Function.invFunOn u' (T₀' (π i)) ∘ (Q i ∘ u)) (v₀ i) =
      (Function.invFunOn u' (frontier D₀') ∘ (γ ∘ u)) (v₀ i) := by
    intro i
    rw [hgv i]
    simp only [Function.comp_apply, hQv i, hγv i]
    exact (hu'T (π i)).bijOn.invOn_invFunOn.1 (harc' (π i)).right_mem
  obtain ⟨Φ₀, hΦ₀, hΦ₀g, hΦ₀q⟩ := exists_isPLHomeomorphOn_of_fourSpokeDisk hD₀ hD₀' hT₀ hT₀'
    harc harc' hTD hTD' hTf hTf' hTT hTT' hcut hv1 hv3 hg hgv
    (q := fun i => Function.invFunOn u' (T₀' (π i)) ∘ (Q i ∘ u)) hq hqc hqv
  have hΦeq : EqOn (u' ∘ Φ₀ ∘ Function.invFunOn u D₀) γ (u '' frontier D₀) := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [Function.comp_apply, hu.bijOn.invOn_invFunOn.1 (hfrsub hy), hΦ₀g hy]
    exact hu'fr.bijOn.invOn_invFunOn.2 (hγ.bijOn.mapsTo ⟨y, hy, rfl⟩)
  have hΦspoke : ∀ i, EqOn (u' ∘ Φ₀ ∘ Function.invFunOn u D₀) (Q i) (u '' T₀ i) := by
    rintro i _ ⟨y, hy, rfl⟩
    simp only [Function.comp_apply, hu.bijOn.invOn_invFunOn.1 (hTD i hy), hΦ₀q i hy]
    exact (hu'T (π i)).bijOn.invOn_invFunOn.2 ((hQ i).bijOn.mapsTo ⟨y, hy, rfl⟩)
  exact ⟨_, (hu.symm.trans hΦ₀).trans hu', hΦeq, hΦspoke,
    fun i => ((hΦspoke i).image_eq).trans (hQ i).image_eq⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end FourSpokeAbstract

section FourSpokeSphere

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_fourSpokeSphere {Λ : Set E} {Λ' : Set F} {t : E → ℝ}
    {t' : F → ℝ} {ℓ : E → ℝ} (hℓ : Continuous ℓ) {uP uN : (Fin 3 → ℝ) → E}
    {u'P u'N : (Fin 3 → ℝ) → F}
    (huP : IsPLHomeomorphOn uP (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (Λ ∩ {x | 0 ≤ t x}))
    (huN : IsPLHomeomorphOn uN (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (Λ ∩ {x | t x ≤ 0}))
    (hbP : uP '' stdSimplexBoundary 2 = Λ ∩ {x | t x = 0})
    (hbN : uN '' stdSimplexBoundary 2 = Λ ∩ {x | t x = 0})
    (hu'P : IsPLHomeomorphOn u'P (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (Λ' ∩ {x | 0 ≤ t' x}))
    (hu'N : IsPLHomeomorphOn u'N (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (Λ' ∩ {x | t' x ≤ 0}))
    (hb'P : u'P '' stdSimplexBoundary 2 = Λ' ∩ {x | t' x = 0})
    (hb'N : u'N '' stdSimplexBoundary 2 = Λ' ∩ {x | t' x = 0})
    {m : Fin 4 → Set E} {β : Fin 4 → ℝ → E} {c : E}
    (hβ : ∀ i, IsPLHomeomorphOn (β i) (Icc 0 1) (m i)) (hβc : ∀ i, β i 0 = c)
    (hm : ∀ i, m i ⊆ Λ ∩ {x | 0 ≤ t x}) (hmC : ∀ i, m i ∩ {x | t x = 0} = {β i 1})
    (hmm : ∀ i j, i ≠ j → m i ∩ m j = {c})
    (hsep : Λ ∩ {x | t x = 0} ∩ {x | ℓ x = 0} = {β 0 1, β 2 1})
    (hpos : 0 < ℓ (β 1 1)) (hneg : ℓ (β 3 1) < 0)
    {m' : Fin 4 → Set F} {β' : Fin 4 → ℝ → F} {c' : F}
    (hβ' : ∀ i, IsPLHomeomorphOn (β' i) (Icc 0 1) (m' i)) (hβ'c : ∀ i, β' i 0 = c')
    (hm' : ∀ i, m' i ⊆ Λ' ∩ {x | 0 ≤ t' x}) (hm'C : ∀ i, m' i ∩ {x | t' x = 0} = {β' i 1})
    (hm'm : ∀ i j, i ≠ j → m' i ∩ m' j = {c'}) :
    ∃ φ : E → F, IsPLHomeomorphOn φ Λ Λ' ∧
      φ '' (Λ ∩ {x | 0 ≤ t x}) = Λ' ∩ {x | 0 ≤ t' x} ∧
      φ '' (Λ ∩ {x | t x = 0}) = Λ' ∩ {x | t' x = 0} ∧
      φ '' (⋃ i, m i) = ⋃ i, m' i ∧ φ c = c' := by
  classical
  have hI : IsPLBall 1 (Icc (0 : ℝ) 1) := isPLBall_Icc zero_lt_one
  have hC : IsPLSphere 1 (Λ ∩ {x | t x = 0}) := hbP ▸ huP.isPLSphere_image_stdSimplexBoundary
  have hC' : IsPLSphere 1 (Λ' ∩ {x | t' x = 0}) :=
    hb'P ▸ hu'P.isPLSphere_image_stdSimplexBoundary
  have hCsub : Λ ∩ {x | t x = 0} ⊆ Λ ∩ {x | 0 ≤ t x} := fun x hx => ⟨hx.1, hx.2.symm.le⟩
  have hC'sub : Λ' ∩ {x | t' x = 0} ⊆ Λ' ∩ {x | 0 ≤ t' x} := fun x hx => ⟨hx.1, hx.2.symm.le⟩
  have hvm : ∀ i, β i 1 ∈ m i ∩ {x | t x = 0} := fun i => (hmC i).symm ▸ mem_singleton _
  have hwm : ∀ i, β' i 1 ∈ m' i ∩ {x | t' x = 0} := fun i => (hm'C i).symm ▸ mem_singleton _
  have hvC : ∀ i, β i 1 ∈ Λ ∩ {x | t x = 0} := fun i => ⟨(hm i (hvm i).1).1, (hvm i).2⟩
  have hwC : ∀ i, β' i 1 ∈ Λ' ∩ {x | t' x = 0} := fun i => ⟨(hm' i (hwm i).1).1, (hwm i).2⟩
  have hcm : ∀ i, c ∈ m i := fun i => hβc i ▸ (hβ i).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hc'm : ∀ i, c' ∈ m' i := fun i => hβ'c i ▸ (hβ' i).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hcC : c ∉ Λ ∩ {x | t x = 0} := by
    intro hc
    have h : c ∈ m 0 ∩ {x | t x = 0} := ⟨hcm 0, hc.2⟩
    rw [hmC 0] at h
    exact zero_ne_one ((hβ 0).bijOn.injOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ((hβc 0).trans h))
  have hc'C : c' ∉ Λ' ∩ {x | t' x = 0} := by
    intro hc
    have h : c' ∈ m' 0 ∩ {x | t' x = 0} := ⟨hc'm 0, hc.2⟩
    rw [hm'C 0] at h
    exact zero_ne_one ((hβ' 0).bijOn.injOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ((hβ'c 0).trans h))
  have hvinj : Function.Injective fun i => β i 1 := by
    intro i j hij
    by_contra hne
    have h : β i 1 ∈ m i ∩ m j := ⟨(hvm i).1, (show β i 1 = β j 1 from hij) ▸ (hvm j).1⟩
    rw [hmm i j hne] at h
    exact hcC ((mem_singleton_iff.mp h) ▸ hvC i)
  have hwinj : Function.Injective fun i => β' i 1 := by
    intro i j hij
    by_contra hne
    have h : β' i 1 ∈ m' i ∩ m' j := ⟨(hwm i).1, (show β' i 1 = β' j 1 from hij) ▸ (hwm j).1⟩
    rw [hm'm i j hne] at h
    exact hc'C ((mem_singleton_iff.mp h) ▸ hwC i)
  obtain ⟨α, δ, hα, hδ, hα0, hα1, hδ0, hδ1⟩ := exists_isPLHomeomorphOn_Icc_inter_of_fiber_pair
    hC hℓ.continuousOn (r := 0) hsep (hvinj.ne (by decide)) ⟨β 1 1, hvC 1, hpos⟩
    ⟨β 3 1, hvC 3, hneg⟩
  have hAB : (Λ ∩ {x | t x = 0} ∩ {x | 0 ≤ ℓ x}) ∩ (Λ ∩ {x | t x = 0} ∩ {x | ℓ x ≤ 0}) =
      {α 0, α 1} := by
    rw [hα0, hα1, ← hsep]
    ext x
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.2.2 h.1.2⟩, fun h => ⟨⟨h.1, h.2.ge⟩, h.1, h.2.le⟩⟩
  have hABu : (Λ ∩ {x | t x = 0} ∩ {x | 0 ≤ ℓ x}) ∪ (Λ ∩ {x | t x = 0} ∩ {x | ℓ x ≤ 0}) =
      Λ ∩ {x | t x = 0} := by
    ext x
    exact ⟨fun h => h.elim (·.1) (·.1), fun h => (le_total 0 (ℓ x)).elim
      (fun h' => Or.inl ⟨h, h'⟩) (fun h' => Or.inr ⟨h, h'⟩)⟩
  have hv1 : β 1 1 ∈ (Λ ∩ {x | t x = 0} ∩ {x | 0 ≤ ℓ x}) \ {α 0, α 1} := by
    refine ⟨⟨hvC 1, hpos.le⟩, ?_⟩
    rw [hα0, hα1]
    rintro (h | h)
    · exact absurd (hvinj h) (by decide)
    · exact absurd (hvinj h) (by decide)
  have hv3 : β 3 1 ∈ (Λ ∩ {x | t x = 0} ∩ {x | ℓ x ≤ 0}) \ {δ 0, δ 1} := by
    refine ⟨⟨hvC 3, hneg.le⟩, ?_⟩
    rw [hδ0, hδ1]
    rintro (h | h)
    · exact absurd (hvinj h) (by decide)
    · exact absurd (hvinj h) (by decide)
  rw [← hα.image_Ioo_eq_sdiff_endpoints zero_lt_one] at hv1
  rw [← hδ.image_Ioo_eq_sdiff_endpoints zero_lt_one] at hv3
  obtain ⟨s, hs, hαs⟩ := hv1
  obtain ⟨r, hr, hδr⟩ := hv3
  obtain ⟨π, γ, hγ, hγ0, hγ1, hγ2, hγ3⟩ := exists_isPLHomeomorphOn_circle_four_points hα hδ
    (hδ0.trans hα0.symm) (hδ1.trans hα1.symm) hAB hs hr hC' (w := fun i => β' i 1) hwC hwinj
  rw [hABu] at hγ
  have hγv : ∀ i, γ (β i 1) = β' (π i) 1 := by
    intro i
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with
      rfl | rfl | rfl | rfl
    · rw [← hα0]
      exact hγ0
    · rw [← hαs]
      exact hγ1
    · rw [← hα1]
      exact hγ2
    · rw [← hδr]
      exact hγ3
  have hDP : IsPLBall 2 (Λ ∩ {x | 0 ≤ t x}) := ⟨uP, huP⟩
  have hDN : IsPLBall 2 (Λ ∩ {x | t x ≤ 0}) := ⟨uN, huN⟩
  have hD'P : IsPLBall 2 (Λ' ∩ {x | 0 ≤ t' x}) := ⟨u'P, hu'P⟩
  obtain ⟨J, σ, hJ, hσ⟩ := exists_planar_disk_coordinates hDP
  obtain ⟨J', σ', hJ', hσ'⟩ := exists_planar_disk_coordinates hD'P
  have hσC : σ '' (Λ ∩ {x | t x = 0}) = J := by
    have h := (huP.trans hσ).image_stdSimplexBoundary
    rwa [frontier_closure_inside_of_isPLSphere_one hJ, image_comp, hbP] at h
  have hσ'C : σ' '' (Λ' ∩ {x | t' x = 0}) = J' := by
    have h := (hu'P.trans hσ').image_stdSimplexBoundary
    rwa [frontier_closure_inside_of_isPLSphere_one hJ', image_comp, hb'P] at h
  have huσ : ∀ x ∈ Λ ∩ {x | 0 ≤ t x}, Function.invFunOn σ (Λ ∩ {x | 0 ≤ t x}) (σ x) = x :=
    fun x hx => hσ.bijOn.invOn_invFunOn.1 hx
  have hu'σ' : ∀ x ∈ Λ' ∩ {x | 0 ≤ t' x},
      Function.invFunOn σ' (Λ' ∩ {x | 0 ≤ t' x}) (σ' x) = x :=
    fun x hx => hσ'.bijOn.invOn_invFunOn.1 hx
  have huimg : ∀ S ⊆ Λ ∩ {x | 0 ≤ t x},
      Function.invFunOn σ (Λ ∩ {x | 0 ≤ t x}) '' (σ '' S) = S := by
    intro S hS
    rw [image_image]
    exact (show EqOn (fun x => Function.invFunOn σ (Λ ∩ {x | 0 ≤ t x}) (σ x)) id S from
      fun x hx => huσ x (hS hx)).image_eq.trans (image_id S)
  have hu'img : ∀ S ⊆ Λ' ∩ {x | 0 ≤ t' x},
      Function.invFunOn σ' (Λ' ∩ {x | 0 ≤ t' x}) '' (σ' '' S) = S := by
    intro S hS
    rw [image_image]
    exact (show EqOn (fun x => Function.invFunOn σ' (Λ' ∩ {x | 0 ≤ t' x}) (σ' x)) id S from
      fun x hx => hu'σ' x (hS hx)).image_eq.trans (image_id S)
  have hfr := frontier_closure_inside_of_isPLSphere_one hJ
  have hfr' := frontier_closure_inside_of_isPLSphere_one hJ'
  have hmpoly : ∀ i, IsPolyhedron (m i) := fun i => (hI.of_isPLHomeomorphOn (hβ i)).isPolyhedron
  have hm'poly : ∀ i, IsPolyhedron (m' i) :=
    fun i => (hI.of_isPLHomeomorphOn (hβ' i)).isPolyhedron
  have hσβ : ∀ i, IsPLHomeomorphOn (σ ∘ β i) (Icc 0 1) (σ '' m i) :=
    fun i => (hβ i).trans (hσ.restrict (hmpoly i) (hm i))
  have hσ'β' : ∀ i, IsPLHomeomorphOn (σ' ∘ β' i) (Icc 0 1) (σ' '' m' i) :=
    fun i => (hβ' i).trans (hσ'.restrict (hm'poly i) (hm' i))
  have hmCeq : ∀ i, m i ∩ (Λ ∩ {x | t x = 0}) = {β i 1} := by
    intro i
    rw [← hmC i]
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hm i h.1).1, h.2⟩⟩
  have hm'Ceq : ∀ i, m' i ∩ (Λ' ∩ {x | t' x = 0}) = {β' i 1} := by
    intro i
    rw [← hm'C i]
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hm' i h.1).1, h.2⟩⟩
  have hApoly : IsPolyhedron (Λ ∩ {x | t x = 0} ∩ {x | 0 ≤ ℓ x}) :=
    (hI.of_isPLHomeomorphOn hα).isPolyhedron
  have hBpoly : IsPolyhedron (Λ ∩ {x | t x = 0} ∩ {x | ℓ x ≤ 0}) :=
    (hI.of_isPLHomeomorphOn hδ).isPolyhedron
  have hσα := hα.trans (hσ.restrict hApoly (fun x hx => hCsub hx.1))
  have hσδ := hδ.trans (hσ.restrict hBpoly (fun x hx => hCsub hx.1))
  have hcut : Schoenflies.IsCutPair (frontier (closure (Schoenflies.inside J))) (σ (β 0 1))
      (σ (β 2 1)) (σ '' (Λ ∩ {x | t x = 0} ∩ {x | 0 ≤ ℓ x}))
      (σ '' (Λ ∩ {x | t x = 0} ∩ {x | ℓ x ≤ 0})) := by
    refine ⟨⟨σ ∘ α, hσα.isPiecewiseAffineOn.continuousOn, hσα.bijOn.injOn, hσα.image_eq, ?_, ?_⟩,
      ⟨σ ∘ δ, hσδ.isPiecewiseAffineOn.continuousOn, hσδ.bijOn.injOn, hσδ.image_eq, ?_, ?_⟩, ?_,
      ?_⟩
    · simp only [Function.comp_apply, hα0]
    · simp only [Function.comp_apply, hα1]
    · simp only [Function.comp_apply, hδ0]
    · simp only [Function.comp_apply, hδ1]
    · rw [← image_union, hABu, hσC, hfr]
    · rw [← hσ.bijOn.injOn.image_inter (fun x hx => by exact hCsub hx.1) (fun x hx => by exact hCsub hx.1), hAB,
        image_pair, hα0, hα1]
  obtain ⟨ΦP, hΦP, hΦPγ, hΦPQ, hΦPm⟩ := exists_isPLHomeomorphOn_of_fourSpokeChart
    (T₀ := fun i => σ '' m i) (T₀' := fun i => σ' '' m' i) (v₀ := fun i => σ (β i 1))
    (v₀' := fun i => σ' (β' i 1)) (c₀ := σ c) (c₀' := σ' c')
    (isPLBall_closure_inside_of_isPLSphere_one hJ) (isPLBall_closure_inside_of_isPLSphere_one hJ')
    (fun i => hI.of_isPLHomeomorphOn (hσβ i)) (fun i => hI.of_isPLHomeomorphOn (hσ'β' i))
    (fun i => ⟨σ ∘ β i, (hσβ i).isPiecewiseAffineOn.continuousOn, (hσβ i).bijOn.injOn,
      (hσβ i).image_eq, by simp only [Function.comp_apply, hβc], rfl⟩)
    (fun i => ⟨σ' ∘ β' i, (hσ'β' i).isPiecewiseAffineOn.continuousOn, (hσ'β' i).bijOn.injOn,
      (hσ'β' i).image_eq, by simp only [Function.comp_apply, hβ'c], rfl⟩)
    (fun i => (image_mono (hm i)).trans hσ.image_eq.subset)
    (fun i => (image_mono (hm' i)).trans hσ'.image_eq.subset)
    (fun i => by
      change σ '' m i ∩ _ = {σ (β i 1)}
      rw [hfr, ← hσC, ← hσ.bijOn.injOn.image_inter (hm i) hCsub, hmCeq i, image_singleton])
    (fun i => by
      change σ' '' m' i ∩ _ = {σ' (β' i 1)}
      rw [hfr', ← hσ'C, ← hσ'.bijOn.injOn.image_inter (hm' i) hC'sub, hm'Ceq i,
        image_singleton])
    (fun i j hij => by
      change σ '' m i ∩ σ '' m j = {σ c}
      rw [← hσ.bijOn.injOn.image_inter (hm i) (hm j), hmm i j hij, image_singleton])
    (fun i j hij => by
      change σ' '' m' i ∩ σ' '' m' j = {σ' c'}
      rw [← hσ'.bijOn.injOn.image_inter (hm' i) (hm' j), hm'm i j hij, image_singleton])
    hcut ⟨β 1 1, ⟨hvC 1, hpos.le⟩, rfl⟩ ⟨β 3 1, ⟨hvC 3, hneg.le⟩, rfl⟩ hσ.symm hσ'.symm
    (π := π) (γ := γ)
    (by rw [hfr, hfr', ← hσC, ← hσ'C, huimg _ hCsub, hu'img _ hC'sub]; exact hγ)
    (fun i => by
      rw [huσ _ (hCsub (hvC i)), hu'σ' _ (hC'sub (hwC (π i)))]
      exact hγv i)
    (Q := fun i => β' (π i) ∘ Function.invFunOn (β i) (Icc 0 1))
    (fun i => by
      change IsPLHomeomorphOn _ (Function.invFunOn σ _ '' (σ '' m i))
        (Function.invFunOn σ' _ '' (σ' '' m' (π i)))
      rw [huimg _ (hm i), hu'img _ (hm' (π i))]
      exact (hβ i).symm.trans (hβ' (π i)))
    (fun i => by
      change β' (π i) (Function.invFunOn (β i) (Icc 0 1) (Function.invFunOn σ _ (σ c))) =
        Function.invFunOn σ' _ (σ' c')
      rw [huσ _ (hm 0 (hcm 0)), hu'σ' _ (hm' 0 (hc'm 0)), ← hβc i,
        (hβ i).bijOn.invOn_invFunOn.1 ⟨le_rfl, zero_le_one⟩, hβ'c])
    (fun i => by
      change β' (π i) (Function.invFunOn (β i) (Icc 0 1)
          (Function.invFunOn σ _ (σ (β i 1)))) = γ (Function.invFunOn σ _ (σ (β i 1)))
      rw [huσ _ (hCsub (hvC i)), (hβ i).bijOn.invOn_invFunOn.1 ⟨zero_le_one, le_rfl⟩, hγv i])
  rw [hfr, ← hσC, huimg _ hCsub] at hΦPγ
  have hΦPm' : ∀ i, ΦP '' m i = m' (π i) := by
    intro i
    have h := hΦPm i
    rwa [huimg _ (hm i), hu'img _ (hm' (π i))] at h
  have hΦPc : ΦP c = c' := by
    have h := hΦPQ 0 (show c ∈ Function.invFunOn σ _ '' (σ '' m 0) by
      rw [huimg _ (hm 0)]
      exact hcm 0)
    rw [h]
    change β' (π 0) (Function.invFunOn (β 0) (Icc 0 1) c) = c'
    rw [← hβc 0, (hβ 0).bijOn.invOn_invFunOn.1 ⟨le_rfl, zero_le_one⟩, hβ'c]
  obtain ⟨ΦN, hΦN, hΦNγ⟩ := exists_isPLHomeomorphOn_of_stdSimplexBoundary (n := 1) huN hu'N
    (g := γ) (by rw [hbN, hb'N]; exact hγ)
  rw [hbN] at hΦNγ
  have hinter : (Λ ∩ {x | 0 ≤ t x}) ∩ (Λ ∩ {x | t x ≤ 0}) = Λ ∩ {x | t x = 0} := by
    ext x
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.2.2 h.1.2⟩, fun h => ⟨⟨h.1, h.2.ge⟩, h.1, h.2.le⟩⟩
  have hinter' : (Λ' ∩ {x | 0 ≤ t' x}) ∩ (Λ' ∩ {x | t' x ≤ 0}) = Λ' ∩ {x | t' x = 0} := by
    ext x
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.2.2 h.1.2⟩, fun h => ⟨⟨h.1, h.2.ge⟩, h.1, h.2.le⟩⟩
  have hunion : (Λ ∩ {x | 0 ≤ t x}) ∪ (Λ ∩ {x | t x ≤ 0}) = Λ := by
    ext x
    exact ⟨fun h => h.elim (·.1) (·.1), fun h => (le_total 0 (t x)).elim
      (fun h' => Or.inl ⟨h, h'⟩) (fun h' => Or.inr ⟨h, h'⟩)⟩
  have hunion' : (Λ' ∩ {x | 0 ≤ t' x}) ∪ (Λ' ∩ {x | t' x ≤ 0}) = Λ' := by
    ext x
    exact ⟨fun h => h.elim (·.1) (·.1), fun h => (le_total 0 (t' x)).elim
      (fun h' => Or.inl ⟨h, h'⟩) (fun h' => Or.inr ⟨h, h'⟩)⟩
  obtain ⟨φ, hφ, hφP, hφN⟩ := exists_isPLHomeomorphOn_union hDP.isPolyhedron hDN.isPolyhedron
    hΦP hΦN (by
      rw [hinter]
      exact hΦPγ.trans hΦNγ.symm)
    (by
      rw [hinter, hinter']
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hγ.bijOn.surjOn hy
      exact ⟨x, hx, hΦPγ hx⟩)
  rw [hunion, hunion'] at hφ
  refine ⟨φ, hφ, hφP.image_eq.trans hΦP.image_eq, ?_, ?_, ?_⟩
  · rw [(hφP.mono hCsub).image_eq, hΦPγ.image_eq, hγ.image_eq]
  · rw [image_iUnion]
    calc ⋃ i, φ '' m i = ⋃ i, m' (π i) :=
          iUnion_congr fun i => ((hφP.mono (hm i)).image_eq).trans (hΦPm' i)
      _ = ⋃ i, m' i := Equiv.iSup_comp π
  · rw [hφP (hm 0 (hcm 0)), hΦPc]

end DifferentialGeometry.Topology.PiecewiseLinear

end FourSpokeSphere

section CrossHalfSpaceNormalForm

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem fourSpokeModelLeaf_dot_nonpos {i j : Fin 4} (hij : i ≠ j) :
    (fourSpokeModelLeaf i).1 * (fourSpokeModelLeaf j).1 +
      (fourSpokeModelLeaf i).2 * (fourSpokeModelLeaf j).2 ≤ 0 := by
  rcases fourSpokeIndexCases i with rfl | rfl | rfl | rfl <;>
    rcases fourSpokeIndexCases j with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hij
        | norm_num [fourSpokeModelLeaf]

theorem iUnion_crossQuarter :
    ⋃ i, crossQuarter i = {p : (ℝ × ℝ) × ℝ | p ∈ crossPlanes ∧ 0 ≤ p.2} := by
  ext p
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨i, a, b, ha, hb, rfl⟩
    refine ⟨?_, hb⟩
    change (a • fourSpokeModelLeaf i).1 = 0 ∨ (a • fourSpokeModelLeaf i).2 = 0
    rcases fourSpokeIndexCases i with rfl | rfl | rfl | rfl <;> simp [fourSpokeModelLeaf]
  · rintro ⟨hp | hp, hp2⟩
    · rcases le_total 0 p.1.2 with h | h
      · refine ⟨1, p.1.2, p.2, h, hp2, ?_⟩
        ext <;> simp [fourSpokeModelLeaf, hp]
      · refine ⟨3, -p.1.2, p.2, by linarith, hp2, ?_⟩
        ext <;> simp [fourSpokeModelLeaf, hp]
    · rcases le_total 0 p.1.1 with h | h
      · refine ⟨0, p.1.1, p.2, h, hp2, ?_⟩
        ext <;> simp [fourSpokeModelLeaf, hp]
      · refine ⟨2, -p.1.1, p.2, by linarith, hp2, ?_⟩
        ext <;> simp [fourSpokeModelLeaf, hp]

theorem crossQuarter_inter_crossQuarter {i j : Fin 4} (hij : i ≠ j) :
    crossQuarter i ∩ crossQuarter j = {p : (ℝ × ℝ) × ℝ | p.1 = 0 ∧ 0 ≤ p.2} := by
  ext p
  constructor
  · rintro ⟨⟨a, b, ha, hb, rfl⟩, ⟨a', b', ha', hb', h⟩⟩
    have h1 : a • fourSpokeModelLeaf i = a' • fourSpokeModelLeaf j := congrArg Prod.fst h
    have hdot := congrArg (fun x : ℝ × ℝ =>
      (fourSpokeModelLeaf i).1 * x.1 + (fourSpokeModelLeaf i).2 * x.2) h1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hdot
    have hii := fourSpokeModelLeaf_norm i
    have hij' := fourSpokeModelLeaf_dot_nonpos hij
    have ha0 : a = 0 := by nlinarith
    refine ⟨?_, hb⟩
    change a • fourSpokeModelLeaf i = 0
    rw [ha0, zero_smul]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨0, p.2, le_rfl, h2, ?_⟩, ⟨0, p.2, le_rfl, h2, ?_⟩⟩ <;>
      exact Prod.ext (by rw [h1, zero_smul]) rfl

theorem coneSet_geometricLink_eq_closedStar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {p : E}
    (hp : {p} ∈ K.faces) :
    coneSet p (SimplicialComplex.geometricLink K {p}).space = closedStar K p := by
  rw [closedStar_eq_coneComplex_space K hp, coneComplex_space_eq_coneSet]

theorem exists_quarterLink_sphere {G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hG : IsPLHomeomorphOn G univ univ)
    (hhom : ∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 ≤ s → G (s • v) = s • G v)
    (hpos : ∀ p ∈ crossPlanes, 0 ≤ p.2 → 0 ≤ (G p).2)
    (hzero : ∀ p ∈ crossPlanes, 0 ≤ p.2 → ((G p).2 = 0 ↔ p.2 = 0)) :
    ∃ (K : Geometry.SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (m : Fin 4 → Set ((ℝ × ℝ) × ℝ))
      (β : Fin 4 → ℝ → (ℝ × ℝ) × ℝ) (c : (ℝ × ℝ) × ℝ) (uP uN : (Fin 3 → ℝ) → (ℝ × ℝ) × ℝ)
      (ρ : ℝ),
      K.faces.Finite ∧ ({0} : Finset ((ℝ × ℝ) × ℝ)) ∈ K.faces ∧ K.space ∈ 𝓝 0 ∧
      IsPLHomeomorphOn uP (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        ((SimplicialComplex.geometricLink K {0}).space ∩ {x | 0 ≤ x.2}) ∧
      IsPLHomeomorphOn uN (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        ((SimplicialComplex.geometricLink K {0}).space ∩ {x | x.2 ≤ 0}) ∧
      uP '' stdSimplexBoundary 2 =
        (SimplicialComplex.geometricLink K {0}).space ∩ {x | x.2 = 0} ∧
      uN '' stdSimplexBoundary 2 =
        (SimplicialComplex.geometricLink K {0}).space ∩ {x | x.2 = 0} ∧
      (∀ i, IsPLHomeomorphOn (β i) (Icc 0 1) (m i)) ∧ (∀ i, β i 0 = c) ∧
      (∀ i, m i ⊆ (SimplicialComplex.geometricLink K {0}).space ∩ {x | 0 ≤ x.2}) ∧
      (∀ i, m i ∩ {x | x.2 = 0} = {β i 1}) ∧ (∀ i j, i ≠ j → m i ∩ m j = {c}) ∧
      (∀ i, β i 1 ∈ G '' {p | ∃ a : ℝ, 0 < a ∧ p = (a • fourSpokeModelLeaf i, 0)}) ∧ 0 < ρ ∧
      (∀ z ∈ ball (0 : (ℝ × ℝ) × ℝ) ρ,
        z ∈ coneSet 0 (⋃ i, m i) ↔ z ∈ G '' {q | q ∈ crossPlanes ∧ 0 ≤ q.2}) ∧
      ∀ z ∈ ball (0 : (ℝ × ℝ) × ℝ) ρ,
        z ∈ coneSet 0 {c} ↔ z ∈ G '' {q | q.1 = 0 ∧ 0 ≤ q.2} := by
  classical
  obtain ⟨K, M, ρ₀, hKfin, h0K, hKn, hside, hMK, h0M, hMsub, hρ₀, hgerm, hβex⟩ :=
    exists_quarterLink_complex hG hhom
  choose β hβ hβ0 hβ1 using hβex
  have : Finite K.faces := hKfin.to_subtype
  have hMfin : ∀ i, Finite (M i).faces := fun i => (hKfin.subset (hMK i)).to_subtype
  have hG0 : G 0 = 0 := by simpa using hhom 0 0 le_rfl
  have hGinj : Function.Injective G := fun x y h => hG.bijOn.injOn (mem_univ x) (mem_univ y) h
  have hQX : ∀ i, crossQuarter i ⊆ {p | p ∈ crossPlanes ∧ 0 ≤ p.2} := fun i =>
    (subset_iUnion crossQuarter i).trans iUnion_crossQuarter.subset
  set Λ := (SimplicialComplex.geometricLink K {0}).space with hΛdef
  have hray : ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ s : ℝ, 0 < s → y = s • x → y = x := by
    intro x hx y hy s hs h
    exact isRadiallyInjective_geometricLink K x hx y hy s hs (by rw [h, zero_add, sub_zero])
  have hmΛ : ∀ i, (SimplicialComplex.geometricLink (M i) {0}).space ⊆ Λ := by
    intro i
    apply space_mono_of_faces_subset
    intro t ht
    obtain ⟨hne, h0t, hins⟩ := (SimplicialComplex.mem_geometricLink_singleton (M i) 0 t).mp ht
    exact (SimplicialComplex.mem_geometricLink_singleton K 0 t).mpr ⟨hne, h0t, hMK i hins⟩
  have hmQ : ∀ i, (SimplicialComplex.geometricLink (M i) {0}).space ⊆ G '' crossQuarter i :=
    fun i => (space_mono_of_faces_subset (SimplicialComplex.geometricLink_le (M i) {0})).trans
      (hMsub i)
  have hm0 : ∀ i, (0 : (ℝ × ℝ) × ℝ) ∉ (SimplicialComplex.geometricLink (M i) {0}).space :=
    fun i => notMem_geometricLink_space (M i)
  have hβmem : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1,
      β i x ∈ (SimplicialComplex.geometricLink (M i) {0}).space :=
    fun i x hx => (hβ i).bijOn.mapsTo hx
  have hsameray : ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ q q' : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 < s → q' = s • q →
      x = G q → y = G q' → y = x := by
    intro x hx y hy q q' s hs hq' hx' hy'
    refine hray x hx y hy s hs ?_
    rw [hy', hq', hhom _ _ hs.le, hx']
  have hc : ∀ i, β i 0 = β 0 0 := by
    intro i
    obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := hβ0 0
    obtain ⟨q', ⟨hq1', hq2'⟩, hq'⟩ := hβ0 i
    refine hsameray _ (hmΛ 0 (hβmem 0 0 ⟨le_rfl, zero_le_one⟩)) _
      (hmΛ i (hβmem i 0 ⟨le_rfl, zero_le_one⟩)) q q' (q'.2 / q.2) (div_pos hq2' hq2) ?_
      hq.symm hq'.symm
    refine Prod.ext ?_ ?_
    · rw [hq1', Prod.smul_fst, hq1, smul_zero]
    · rw [Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ hq2.ne']
  have hm2 : ∀ i, ∀ x ∈ (SimplicialComplex.geometricLink (M i) {0}).space, 0 ≤ x.2 := by
    intro i x hx
    obtain ⟨q, hq, rfl⟩ := hmQ i hx
    exact hpos q (hQX i hq).1 (hQX i hq).2
  have hmC : ∀ i, (SimplicialComplex.geometricLink (M i) {0}).space ∩ {x | x.2 = 0} =
      {β i 1} := by
    intro i
    obtain ⟨q₁, ⟨a₁, ha₁, hq₁⟩, hβq₁⟩ := hβ1 i
    have hq₁X : q₁ ∈ {p | p ∈ crossPlanes ∧ 0 ≤ p.2} :=
      hQX i ⟨a₁, 0, ha₁.le, le_rfl, hq₁⟩
    ext x
    constructor
    · rintro ⟨hx, hx2⟩
      obtain ⟨q, ⟨a, b, ha, hb, rfl⟩, rfl⟩ := hmQ i hx
      have hqX := hQX i ⟨a, b, ha, hb, rfl⟩
      have hb0 : b = 0 := (hzero _ hqX.1 hqX.2).mp hx2
      subst hb0
      have ha0 : 0 < a := by
        rcases ha.lt_or_eq with h | h
        · exact h
        · exfalso
          apply hm0 i
          rw [← h, zero_smul, Prod.mk_zero_zero, hG0] at hx
          exact hx
      refine mem_singleton_iff.mpr (hsameray _ (hmΛ i (hβmem i 1 ⟨zero_le_one, le_rfl⟩)) _
        (hmΛ i hx) q₁ _ (a / a₁) (div_pos ha0 ha₁) ?_ hβq₁.symm rfl)
      rw [hq₁]
      refine Prod.ext ?_ ?_
      · rw [Prod.smul_fst, smul_smul, div_mul_cancel₀ _ ha₁.ne']
      · rw [Prod.smul_snd, smul_zero]
    · rintro rfl
      refine ⟨hβmem i 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
      change (β i 1).2 = 0
      rw [← hβq₁]
      exact (hzero _ hq₁X.1 hq₁X.2).mpr (by rw [hq₁])
  have hmm : ∀ i j, i ≠ j → (SimplicialComplex.geometricLink (M i) {0}).space ∩
      (SimplicialComplex.geometricLink (M j) {0}).space = {β 0 0} := by
    intro i j hij
    obtain ⟨qc, ⟨hqc1, hqc2⟩, hqc⟩ := hβ0 0
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨q, hq, rfl⟩ := hmQ i hx
      obtain ⟨q', hq', hqq'⟩ := hmQ j hx'
      have hqq : q' = q := hGinj hqq'
      rw [hqq] at hq'
      have hax : q ∈ crossQuarter i ∩ crossQuarter j := ⟨hq, hq'⟩
      rw [crossQuarter_inter_crossQuarter hij] at hax
      have hq2 : 0 < q.2 := by
        rcases hax.2.lt_or_eq with h | h
        · exact h
        · exfalso
          apply hm0 i
          have hq0 : q = 0 := Prod.ext hax.1 h.symm
          rw [hq0, hG0] at hx
          exact hx
      refine mem_singleton_iff.mpr (hsameray _ (hmΛ 0 (hβmem 0 0 ⟨le_rfl, zero_le_one⟩)) _
        (hmΛ i hx) qc q (q.2 / qc.2) (div_pos hq2 hqc2) ?_ hqc.symm rfl)
      refine Prod.ext ?_ ?_
      · rw [hax.1, Prod.smul_fst, hqc1, smul_zero]
      · rw [Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ hqc2.ne']
    · rintro rfl
      exact ⟨hc i ▸ hβmem i 0 ⟨le_rfl, zero_le_one⟩, hc j ▸ hβmem j 0 ⟨le_rfl, zero_le_one⟩⟩
  have hℓ : ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ ≠ 0 := by
    intro h
    have := congrArg (fun f : (ℝ × ℝ) × ℝ →L[ℝ] ℝ => f ((0, 0), 1)) h
    simp at this
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 1 + 2 := by simp
  obtain ⟨uP, huP, hbP⟩ := exists_isPLHomeomorphOn_geometricLink_halfSpace hdim K h0K hKn
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) hℓ (by simp) hside
  obtain ⟨uN, huN, hbN⟩ := exists_isPLHomeomorphOn_geometricLink_halfSpace hdim K h0K hKn
    (-ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) (neg_ne_zero.mpr hℓ) (by simp) (fun s hs =>
      (hside s hs).symm.imp (fun h x hx => by simpa using h hx) (fun h x hx => by simpa using h hx))
  have eN : Λ ∩ {x | 0 ≤ (-ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) x} = Λ ∩ {x | x.2 ≤ 0} := by
    ext x
    simp
  have eNb : Λ ∩ {x | (-ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) x = 0} = Λ ∩ {x | x.2 = 0} := by
    ext x
    simp
  rw [eN] at huN
  rw [eNb] at hbN
  have hcs : ∀ i, coneSet 0 (SimplicialComplex.geometricLink (M i) {0}).space =
      closedStar (M i) 0 := fun i => coneSet_geometricLink_eq_closedStar (M i) (h0M i)
  have hstar : ∀ i, ∃ O ∈ 𝓝 (0 : (ℝ × ℝ) × ℝ), O ∩ (M i).space ⊆ closedStar (M i) 0 := by
    intro i
    obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (closedStar_mem_nhdsWithin (M i) 0)
    exact ⟨O, hO, hOs⟩
  choose O hO hOs using hstar
  obtain ⟨ρ₁, hρ₁, hρ₁O⟩ := Metric.mem_nhds_iff.mp (Filter.iInter_mem.mpr hO)
  obtain ⟨qc, ⟨hqc1, hqc2⟩, hqc⟩ := hβ0 0
  have hc0 : β 0 0 ≠ 0 := fun h => hm0 0 (h ▸ hβmem 0 0 ⟨le_rfl, zero_le_one⟩)
  have hcn : 0 < ‖β 0 0‖ := norm_pos_iff.mpr hc0
  refine ⟨K, fun i => (SimplicialComplex.geometricLink (M i) {0}).space, β, β 0 0, uP, uN,
    min (min ρ₀ ρ₁) ‖β 0 0‖, hKfin, h0K, hKn, huP, huN, hbP, hbN, hβ, hc,
    fun i x hx => ⟨hmΛ i hx, hm2 i x hx⟩, hmC, hmm, fun i => (hβ1 i).imp fun q hq =>
      ⟨hq.1, hq.2⟩, lt_min (lt_min hρ₀ hρ₁) hcn, ?_, ?_⟩
  · intro z hz
    have hz₀ : z ∈ ball (0 : (ℝ × ℝ) × ℝ) ρ₀ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz
    have hz₁ : z ∈ ball (0 : (ℝ × ℝ) × ℝ) ρ₁ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz
    constructor
    · intro hzc
      rcases mem_coneSet_iff.mp hzc with rfl | ⟨x, hx, s, hs, -, rfl⟩
      · exact ⟨0, ⟨Or.inl rfl, le_rfl⟩, hG0⟩
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
        obtain ⟨q, hq, rfl⟩ := hmQ i hxi
        refine ⟨s • q, hQX i (smul_mem_crossQuarter hq hs.le), ?_⟩
        rw [hhom _ _ hs.le, zero_add, sub_zero]
    · rintro ⟨q, hqX, rfl⟩
      rw [← iUnion_crossQuarter] at hqX
      obtain ⟨i, hqi⟩ := mem_iUnion.mp hqX
      have hzM := hgerm i _ hz₀ ⟨q, hqi, rfl⟩
      have hzO : G q ∈ O i := mem_iInter.mp (hρ₁O hz₁) i
      have hzs := hOs i ⟨hzO, hzM⟩
      rw [← hcs i] at hzs
      exact coneSet_mono 0 (subset_iUnion
        (fun i => (SimplicialComplex.geometricLink (M i) {0}).space) i) hzs
  · intro z hz
    have hzc : ‖z‖ < ‖β 0 0‖ := by
      have := mem_ball_zero_iff.mp hz
      exact this.trans_le (min_le_right _ _)
    constructor
    · intro hzc'
      rcases mem_coneSet_iff.mp hzc' with rfl | ⟨x, hx, s, hs, -, rfl⟩
      · exact ⟨0, ⟨rfl, le_rfl⟩, hG0⟩
      · rw [mem_singleton_iff.mp hx, ← hqc]
        refine ⟨s • qc, ⟨by rw [Prod.smul_fst, hqc1, smul_zero], ?_⟩, ?_⟩
        · rw [Prod.smul_snd, smul_eq_mul]
          exact mul_nonneg hs.le hqc2.le
        · rw [hhom _ _ hs.le, zero_add, sub_zero]
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      rcases hq2.lt_or_eq with hq2 | hq2
      · have hGq : G q = (q.2 / qc.2) • β 0 0 := by
          rw [← hqc, ← hhom _ _ (div_pos hq2 hqc2).le]
          congr 1
          refine Prod.ext ?_ ?_
          · rw [hq1, Prod.smul_fst, hqc1, smul_zero]
          · rw [Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ hqc2.ne']
        have hs1 : q.2 / qc.2 ≤ 1 := by
          rw [hGq, norm_smul, Real.norm_of_nonneg (div_pos hq2 hqc2).le] at hzc
          have := (mul_lt_iff_lt_one_left hcn).mp hzc
          exact this.le
        exact Or.inr ⟨β 0 0, rfl, q.2 / qc.2, div_pos hq2 hqc2, hs1, by
          rw [hGq, zero_add, sub_zero]⟩
      · have hq0 : q = 0 := Prod.ext hq1 hq2.symm
        rw [hq0, hG0]
        exact apex_mem_coneSet 0 _

theorem isPLHomeomorphOn_id_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : IsPLHomeomorphOn (id : E → E) univ univ := by
  refine ⟨bijOn_id univ, (isPiecewiseAffineOn_of_affine (AffineMap.id ℝ E) isOpen_univ).congr
    fun x _ => rfl, (isPiecewiseAffineOn_of_affine (AffineMap.id ℝ E) isOpen_univ).congr
    fun x hx => ?_⟩
  change Function.invFunOn id univ x = x
  exact (bijOn_id univ).invOn_invFunOn.2 hx

theorem mem_coneSet_inter_snd_iff {S : Set ((ℝ × ℝ) × ℝ)} {z : (ℝ × ℝ) × ℝ}
    (hz : z ∈ coneSet 0 S) :
    (z ∈ coneSet 0 (S ∩ {x | 0 ≤ x.2}) ↔ 0 ≤ z.2) ∧
      (z ∈ coneSet 0 (S ∩ {x | x.2 = 0}) ↔ z.2 = 0) := by
  rcases mem_coneSet_iff.mp hz with rfl | ⟨x, hx, s, hs, hs1, rfl⟩
  · exact ⟨iff_of_true (apex_mem_coneSet 0 _) le_rfl,
      iff_of_true (apex_mem_coneSet 0 _) rfl⟩
  · have hz2 : (0 + s • (x - 0)).2 = s * x.2 := by
      rw [zero_add, sub_zero, Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases mem_coneSet_iff.mp h with h0 | ⟨y, hy, t, ht, -, hyt⟩
      · rw [h0]
        simp
      · rw [hyt, zero_add, sub_zero, Prod.smul_snd, smul_eq_mul]
        exact mul_nonneg ht.le hy.2
    · rw [hz2] at h
      exact Or.inr ⟨x, ⟨hx, nonneg_of_mul_nonneg_right h hs⟩, s, hs, hs1, rfl⟩
    · rcases mem_coneSet_iff.mp h with h0 | ⟨y, hy, t, ht, -, hyt⟩
      · rw [h0]
        rfl
      · rw [hyt, zero_add, sub_zero, Prod.smul_snd, smul_eq_mul, hy.2, mul_zero]
    · rw [hz2] at h
      exact Or.inr ⟨x, ⟨hx, (mul_eq_zero.mp h).resolve_left hs.ne'⟩, s, hs, hs1, rfl⟩

theorem image_smul_mem_iff {G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hhom : ∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 ≤ s → G (s • v) = s • G v) {S : Set ((ℝ × ℝ) × ℝ)}
    (hS : ∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 < s → (s • v ∈ S ↔ v ∈ S)) (w : (ℝ × ℝ) × ℝ) {s : ℝ}
    (hs : 0 < s) : s • w ∈ G '' S ↔ w ∈ G '' S := by
  constructor
  · rintro ⟨q, hq, hqw⟩
    refine ⟨s⁻¹ • q, (hS q s⁻¹ (inv_pos.mpr hs)).mpr hq, ?_⟩
    rw [hhom _ _ (inv_pos.mpr hs).le, hqw, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨s • q, (hS q s hs).mpr hq, hhom _ _ hs.le⟩

theorem exists_homogeneous_normalForm_crossHalfSpace {G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hG : IsPLHomeomorphOn G univ univ)
    (hhom : ∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 ≤ s → G (s • v) = s • G v)
    (hpos : ∀ p ∈ crossPlanes, 0 ≤ p.2 → 0 ≤ (G p).2)
    (hzero : ∀ p ∈ crossPlanes, 0 ≤ p.2 → ((G p).2 = 0 ↔ p.2 = 0)) :
    ∃ Θ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ, IsPLHomeomorphOn Θ univ univ ∧ Θ 0 = 0 ∧
      (∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 ≤ s → Θ (s • v) = s • Θ v) ∧
      (∀ p, Θ p ∈ G '' {q | q ∈ crossPlanes ∧ 0 ≤ q.2} ↔ p ∈ crossPlanes ∧ 0 ≤ p.2) ∧
      (∀ p, Θ p ∈ G '' {q | q.1 = 0 ∧ 0 ≤ q.2} ↔ p.1 = 0 ∧ 0 ≤ p.2) ∧
      (∀ p, 0 ≤ (Θ p).2 ↔ 0 ≤ p.2) ∧ ∀ p, (Θ p).2 = 0 ↔ p.2 = 0 := by
  classical
  obtain ⟨K₁, m₁, β₁, c₁, uP₁, uN₁, ρ₁, hK₁fin, h0K₁, hK₁n, huP₁, huN₁, hbP₁, hbN₁, hβ₁, hβ₁c,
    hm₁, hm₁C, hm₁m, hβ₁1, hρ₁, hg₁X, hg₁A⟩ := exists_quarterLink_sphere
      isPLHomeomorphOn_id_univ (fun _ _ _ => rfl) (fun _ _ hp => hp) (fun _ _ _ => Iff.rfl)
  obtain ⟨K₂, m₂, β₂, c₂, uP₂, uN₂, ρ₂, hK₂fin, h0K₂, hK₂n, huP₂, huN₂, hbP₂, hbN₂, hβ₂, hβ₂c,
    hm₂, hm₂C, hm₂m, -, hρ₂, hg₂X, hg₂A⟩ := exists_quarterLink_sphere hG hhom hpos hzero
  have hleaf : ∀ i, ∃ a : ℝ, 0 < a ∧ β₁ i 1 = (a • fourSpokeModelLeaf i, 0) := by
    intro i
    obtain ⟨q, ⟨a, ha, hq⟩, hq'⟩ := hβ₁1 i
    exact ⟨a, ha, by rw [← hq', ← hq]; rfl⟩
  have hΛ₁ : ∀ i, β₁ i 1 ∈ (SimplicialComplex.geometricLink K₁ {0}).space := fun i =>
    (hm₁ i ((hβ₁ i).bijOn.mapsTo ⟨zero_le_one, le_rfl⟩)).1
  have hsep : (SimplicialComplex.geometricLink K₁ {0}).space ∩ {x | x.2 = 0} ∩
      {x : (ℝ × ℝ) × ℝ | x.1.2 = 0} = {β₁ 0 1, β₁ 2 1} := by
    obtain ⟨a₀, ha₀, e₀⟩ := hleaf 0
    obtain ⟨a₂, ha₂, e₂⟩ := hleaf 2
    ext x
    constructor
    · rintro ⟨⟨hx, hx2⟩, hx12⟩
      have hx2' : x.2 = 0 := hx2
      have hx12' : x.1.2 = 0 := hx12
      have hx0 : x ≠ 0 := fun h => notMem_geometricLink_space K₁ (h ▸ hx)
      have hx11 : x.1.1 ≠ 0 := fun h => hx0 (Prod.ext (Prod.ext h hx12') hx2')
      rcases lt_or_gt_of_ne hx11 with h | h
      · right
        refine isRadiallyInjective_geometricLink K₁ _ (hΛ₁ 2) x hx (-x.1.1 / a₂)
          (div_pos (neg_pos.mpr h) ha₂) ?_
        rw [zero_add, sub_zero, e₂]
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · simp only [Prod.smul_fst, smul_eq_mul, fourSpokeModelLeaf]
          field_simp
        · simp [fourSpokeModelLeaf, hx12']
        · simp [hx2']
      · left
        refine isRadiallyInjective_geometricLink K₁ _ (hΛ₁ 0) x hx (x.1.1 / a₀)
          (div_pos h ha₀) ?_
        rw [zero_add, sub_zero, e₀]
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · simp only [Prod.smul_fst, smul_eq_mul, fourSpokeModelLeaf]
          field_simp
        · simp [fourSpokeModelLeaf, hx12']
        · simp [hx2']
    · rintro (rfl | rfl)
      · refine ⟨⟨hΛ₁ 0, ?_⟩, ?_⟩
        · change (β₁ 0 1).2 = 0
          rw [e₀]
        · change (β₁ 0 1).1.2 = 0
          rw [e₀]
          simp [fourSpokeModelLeaf]
      · refine ⟨⟨hΛ₁ 2, ?_⟩, ?_⟩
        · change (β₁ 2 1).2 = 0
          rw [e₂]
        · change (β₁ 2 1).1.2 = 0
          rw [e₂]
          simp [fourSpokeModelLeaf]
  have hpos₁ : 0 < (β₁ 1 1).1.2 := by
    obtain ⟨a, ha, e⟩ := hleaf 1
    rw [e]
    simpa [fourSpokeModelLeaf] using ha
  have hneg₃ : (β₁ 3 1).1.2 < 0 := by
    obtain ⟨a, ha, e⟩ := hleaf 3
    rw [e]
    simpa [fourSpokeModelLeaf] using ha
  obtain ⟨φ, hφ, hφP, hφC, hφm, hφc⟩ := exists_isPLHomeomorphOn_fourSpokeSphere
    (t := fun x : (ℝ × ℝ) × ℝ => x.2) (t' := fun x : (ℝ × ℝ) × ℝ => x.2)
    (ℓ := fun x : (ℝ × ℝ) × ℝ => x.1.2) (continuous_snd.comp continuous_fst)
    huP₁ huN₁ hbP₁ hbN₁ huP₂ huN₂ hbP₂ hbN₂ hβ₁ hβ₁c hm₁ hm₁C hm₁m hsep hpos₁ hneg₃ hβ₂ hβ₂c
    hm₂ hm₂C hm₂m
  have : Finite (SimplicialComplex.geometricLink K₁ {0}).faces :=
    (hK₁fin.subset (SimplicialComplex.geometricLink_le K₁ {0})).to_subtype
  have : Finite (SimplicialComplex.geometricLink K₂ {0}).faces :=
    (hK₂fin.subset (SimplicialComplex.geometricLink_le K₂ {0})).to_subtype
  obtain ⟨g, hg, -, hg0, -, hgcone⟩ := exists_isPLHomeomorphOn_coneComplex_pair
    (isConeBase_geometricLink K₁ (p := 0)) (isConeBase_geometricLink K₂ (p := 0)) hφ
  rw [coneComplex_space_eq_coneSet, coneComplex_space_eq_coneSet] at hg
  have hS₁n : coneSet 0 (SimplicialComplex.geometricLink K₁ {0}).space ∈
      𝓝 (0 : (ℝ × ℝ) × ℝ) := by
    rw [coneSet_geometricLink_eq_closedStar K₁ h0K₁]
    have : Finite K₁.faces := hK₁fin.to_subtype
    have h := closedStar_mem_nhdsWithin K₁ (0 : (ℝ × ℝ) × ℝ)
    rwa [nhdsWithin_eq_nhds.mpr hK₁n] at h
  set U := interior (coneSet 0 (SimplicialComplex.geometricLink K₁ {0}).space) with hUdef
  have hU : IsOpen U := isOpen_interior
  have h0U : (0 : (ℝ × ℝ) × ℝ) ∈ U := mem_interior_iff_mem_nhds.mpr hS₁n
  have hUsub : U ⊆ coneSet 0 (SimplicialComplex.geometricLink K₁ {0}).space := interior_subset
  have hgU : IsOpen (g '' U) := invariance_of_domain_isOpen_image_of_finrank_eq rfl hU
    (hg.isPiecewiseAffineOn.continuousOn.mono hUsub) (hg.bijOn.injOn.mono hUsub)
  obtain ⟨Θ, ρ₀, hρ₀, hρ₀U, hΘ, hΘg, hΘhom⟩ :=
    (hg.restrict_isOpen hU hUsub hgU).exists_isPLHomeomorphOn_univ_homogeneous hU hgU h0U
  have hΘ0 : Θ 0 = 0 := by rw [hΘg (mem_ball_self hρ₀), hg0]
  have hΘhom' : ∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 ≤ s → Θ (s • v) = s • Θ v := by
    intro v s hs
    simpa [hΘ0] using hΘhom v s hs
  have hgc : ContinuousAt g 0 := (hg.isPiecewiseAffineOn.continuousOn 0
    (mem_of_mem_nhds hS₁n)).continuousAt hS₁n
  obtain ⟨ρ₃, hρ₃, hρ₃g⟩ := Metric.mem_nhds_iff.mp
    (hgc.preimage_mem_nhds (by rw [hg0]; exact ball_mem_nhds 0 hρ₂))
  obtain ⟨ρ₄, hρ₄, hρ₄S⟩ := Metric.mem_nhds_iff.mp hS₁n
  set ρ := min (min ρ₀ ρ₁) (min ρ₃ ρ₄) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρ₀ hρ₁) (lt_min hρ₃ hρ₄)
  have hball : ∀ z ∈ ball (0 : (ℝ × ℝ) × ℝ) ρ,
      Θ z = g z ∧ z ∈ ball (0 : (ℝ × ℝ) × ℝ) ρ₁ ∧ g z ∈ ball (0 : (ℝ × ℝ) × ℝ) ρ₂ ∧
        z ∈ coneSet 0 (SimplicialComplex.geometricLink K₁ {0}).space := by
    intro z hz
    have h₀ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz
    have h₁ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz
    have h₃ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz
    have h₄ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz
    exact ⟨hΘg h₀, h₁, hρ₃g h₃, hρ₄S h₄⟩
  have hcone : ∀ X ⊆ (SimplicialComplex.geometricLink K₁ {0}).space,
      ∀ z ∈ coneSet 0 (SimplicialComplex.geometricLink K₁ {0}).space,
        z ∈ coneSet 0 X ↔ g z ∈ coneSet 0 (φ '' X) := by
    intro X hX z hz
    rw [← hgcone X hX]
    constructor
    · exact fun h => mem_image_of_mem g h
    · rintro ⟨w, hw, hwz⟩
      rwa [← hg.bijOn.injOn (coneSet_mono 0 hX hw) hz hwz]
  have hm₁sub : (⋃ i, m₁ i) ⊆ (SimplicialComplex.geometricLink K₁ {0}).space :=
    iUnion_subset fun i x hx => (hm₁ i hx).1
  have hc₁sub : ({c₁} : Set ((ℝ × ℝ) × ℝ)) ⊆ (SimplicialComplex.geometricLink K₁ {0}).space := by
    rw [singleton_subset_iff, ← hβ₁c 0]
    exact (hm₁ 0 ((hβ₁ 0).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩)).1
  have hlocX : ∀ z ∈ ball (0 : (ℝ × ℝ) × ℝ) ρ,
      z ∈ {q : (ℝ × ℝ) × ℝ | q ∈ crossPlanes ∧ 0 ≤ q.2} ↔
        Θ z ∈ G '' {q | q ∈ crossPlanes ∧ 0 ≤ q.2} := by
    intro z hz
    obtain ⟨hΘz, hz₁, hgz, hzS⟩ := hball z hz
    rw [hΘz, ← hg₂X _ hgz, ← hφm, ← hcone _ hm₁sub z hzS, hg₁X z hz₁, image_id]
  have hlocA : ∀ z ∈ ball (0 : (ℝ × ℝ) × ℝ) ρ,
      z ∈ {q : (ℝ × ℝ) × ℝ | q.1 = 0 ∧ 0 ≤ q.2} ↔ Θ z ∈ G '' {q | q.1 = 0 ∧ 0 ≤ q.2} := by
    intro z hz
    obtain ⟨hΘz, hz₁, hgz, hzS⟩ := hball z hz
    rw [hΘz, ← hg₂A _ hgz, ← hφc, ← image_singleton, ← hcone _ hc₁sub z hzS, hg₁A z hz₁,
      image_id]
  have hΛ₁sub : ∀ H : Set ((ℝ × ℝ) × ℝ), (SimplicialComplex.geometricLink K₁ {0}).space ∩ H ⊆
      (SimplicialComplex.geometricLink K₁ {0}).space := fun H => inter_subset_left
  have hlocP : ∀ z ∈ ball (0 : (ℝ × ℝ) × ℝ) ρ,
      z ∈ {q : (ℝ × ℝ) × ℝ | 0 ≤ q.2} ↔ Θ z ∈ {q : (ℝ × ℝ) × ℝ | 0 ≤ q.2} := by
    intro z hz
    obtain ⟨hΘz, -, -, hzS⟩ := hball z hz
    have hgzS := hg.bijOn.mapsTo hzS
    change 0 ≤ z.2 ↔ 0 ≤ (Θ z).2
    rw [hΘz, ← (mem_coneSet_inter_snd_iff hzS).1, ← (mem_coneSet_inter_snd_iff hgzS).1,
      ← hφP, ← hcone _ (hΛ₁sub _) z hzS]
  have hlocZ : ∀ z ∈ ball (0 : (ℝ × ℝ) × ℝ) ρ,
      z ∈ {q : (ℝ × ℝ) × ℝ | q.2 = 0} ↔ Θ z ∈ {q : (ℝ × ℝ) × ℝ | q.2 = 0} := by
    intro z hz
    obtain ⟨hΘz, -, -, hzS⟩ := hball z hz
    have hgzS := hg.bijOn.mapsTo hzS
    change z.2 = 0 ↔ (Θ z).2 = 0
    rw [hΘz, ← (mem_coneSet_inter_snd_iff hzS).2, ← (mem_coneSet_inter_snd_iff hgzS).2,
      ← hφC, ← hcone _ (hΛ₁sub _) z hzS]
  have hXcone : ∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 < s →
      (s • v ∈ {q : (ℝ × ℝ) × ℝ | q ∈ crossPlanes ∧ 0 ≤ q.2} ↔
        v ∈ {q : (ℝ × ℝ) × ℝ | q ∈ crossPlanes ∧ 0 ≤ q.2}) := by
    intro v s hs
    change ((s • v).1.1 = 0 ∨ (s • v).1.2 = 0) ∧ 0 ≤ (s • v).2 ↔
      (v.1.1 = 0 ∨ v.1.2 = 0) ∧ 0 ≤ v.2
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_eq_zero, hs.ne', false_or]
    rw [mul_nonneg_iff_of_pos_left hs]
  have hAcone : ∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 < s →
      (s • v ∈ {q : (ℝ × ℝ) × ℝ | q.1 = 0 ∧ 0 ≤ q.2} ↔
        v ∈ {q : (ℝ × ℝ) × ℝ | q.1 = 0 ∧ 0 ≤ q.2}) := by
    intro v s hs
    change (s • v).1 = 0 ∧ 0 ≤ (s • v).2 ↔ v.1 = 0 ∧ 0 ≤ v.2
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_zero, hs.ne', false_or, smul_eq_mul]
    rw [mul_nonneg_iff_of_pos_left hs]
  have hPcone : ∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 < s →
      (s • v ∈ {q : (ℝ × ℝ) × ℝ | 0 ≤ q.2} ↔ v ∈ {q : (ℝ × ℝ) × ℝ | 0 ≤ q.2}) := by
    intro v s hs
    change 0 ≤ (s • v).2 ↔ 0 ≤ v.2
    rw [Prod.smul_snd, smul_eq_mul, mul_nonneg_iff_of_pos_left hs]
  have hZcone : ∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 < s →
      (s • v ∈ {q : (ℝ × ℝ) × ℝ | q.2 = 0} ↔ v ∈ {q : (ℝ × ℝ) × ℝ | q.2 = 0}) := by
    intro v s hs
    change (s • v).2 = 0 ↔ v.2 = 0
    rw [Prod.smul_snd, smul_eq_mul, mul_eq_zero, or_iff_right hs.ne']
  have glob : ∀ (S S' : Set ((ℝ × ℝ) × ℝ)),
      (∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 < s → (s • v ∈ S ↔ v ∈ S)) →
      (∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 < s → (s • v ∈ S' ↔ v ∈ S')) →
      (∀ z ∈ ball (0 : (ℝ × ℝ) × ℝ) ρ, z ∈ S ↔ Θ z ∈ S') → ∀ z, z ∈ S ↔ Θ z ∈ S' := by
    intro S S' hS hS' hloc z
    refine forall_mem_iff_of_homogeneous hΘhom (fun v t ht => ?_) (fun w t ht => ?_) hρ hloc z
    · rw [zero_add, zero_add]
      exact hS v t ht
    · rw [hΘ0, zero_add, zero_add]
      exact hS' w t ht
  refine ⟨Θ, hΘ, hΘ0, hΘhom', fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · exact (glob _ _ hXcone (image_smul_mem_iff hhom hXcone) hlocX p).symm
  · exact (glob _ _ hAcone (image_smul_mem_iff hhom hAcone) hlocA p).symm
  · exact (glob _ _ hPcone hPcone hlocP p).symm
  · exact (glob _ _ hZcone hZcone hlocZ p).symm

end DifferentialGeometry.Topology.PiecewiseLinear

end CrossHalfSpaceNormalForm

section BoundaryBranchEndChart

open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem eventually_mem_frontier_iff_of_halfPlane_sheet {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : EuclideanSpace ℝ (Fin 2) → F}
    {P C : Set (EuclideanSpace ℝ (Fin 2))} {a : EuclideanSpace ℝ (Fin 2)} (haC : a ∈ C)
    (hCP : C ⊆ P) (hCn : C ∈ 𝓝[P] a) (hfC : IsPLHomeomorphOn f C (f '' C)) {U V : Set F}
    {h : F → F} (hU : IsOpen U) (hV : IsOpen V) (hh : IsPLHomeomorphOn h U V)
    {R : Submodule ℝ F} (hR : Module.finrank ℝ R = 2) {ℓ : F →ₗ[ℝ] ℝ} {u : F} (huR : u ∈ R)
    (hℓu : ℓ u ≠ 0)
    (hlocal : ∀ᶠ z in 𝓝 (f a), z ∈ U ∧ (z ∈ f '' C ↔ h z ∈ R ∧ 0 ≤ ℓ (h z))) :
    ∀ᶠ z in 𝓝 (f a), ∀ x ∈ C, f x = z → (x ∈ frontier P ↔ ℓ (h z) = 0) := by
  obtain ⟨N, hNsub, hN, hfaN⟩ := _root_.mem_nhds_iff.mp hlocal
  obtain ⟨O, hO, haO, hOP⟩ := mem_nhdsWithin.mp hCn
  set finv := Function.invFunOn f C with hfinvdef
  have hfinv : ∀ x ∈ C, finv (f x) = x := fun x hx => hfC.bijOn.invOn_invFunOn.1 hx
  have hfinvc : ContinuousOn finv (f '' C) := hfC.isPiecewiseAffineOn_invFunOn.continuousOn
  have hpre : finv ⁻¹' O ∈ 𝓝[f '' C] (f a) :=
    (hfinvc (f a) ⟨a, haC, rfl⟩).preimage_mem_nhdsWithin
      (by rw [hfinv a haC]; exact hO.mem_nhds haO)
  obtain ⟨N₂, hN₂, hN₂sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  filter_upwards [hN.mem_nhds hfaN, hN₂] with z hzN hzN₂
  intro x hxC hfx
  subst hfx
  have hxO : x ∈ O := by
    have hmem := hN₂sub ⟨hzN₂, x, hxC, rfl⟩
    rwa [mem_preimage, hfinv x hxC] at hmem
  have hCnx : C ∈ 𝓝[P] x := mem_nhdsWithin.mpr ⟨O, hO, hxO, hOP⟩
  obtain ⟨hxU, hxloc⟩ := hNsub hzN
  have hsheet := hxloc.mp ⟨x, hxC, rfl⟩
  constructor
  · intro hfr
    by_contra hne
    have hpos : 0 < ℓ (h (f x)) := lt_of_le_of_ne hsheet.2 (Ne.symm hne)
    let e₂ : R ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearEquiv.ofFinrankEq (by simpa using hR)
    set hinv := Function.invFunOn h U with hhinvdef
    have hhinv : ∀ w ∈ U, hinv (h w) = w := fun w hw => hh.bijOn.invOn_invFunOn.1 hw
    have hhh : ∀ r ∈ V, h (hinv r) = r := fun r hr => hh.bijOn.invOn_invFunOn.2 hr
    have hhinvc : ContinuousOn hinv V := hh.isPiecewiseAffineOn_invFunOn.continuousOn
    let ι : EuclideanSpace ℝ (Fin 2) → F := fun w => (e₂.symm w : F)
    have hιc : Continuous ι := continuous_subtype_val.comp e₂.symm.continuous
    have hWopen : IsOpen {w | ι w ∈ V ∧ hinv (ι w) ∈ N ∧ 0 < ℓ (ι w)} := by
      have h1 : IsOpen (V ∩ hinv ⁻¹' N) := hhinvc.isOpen_inter_preimage hV hN
      have h2 : IsOpen {r : F | 0 < ℓ r} :=
        isOpen_lt continuous_const (LinearMap.continuous_of_finiteDimensional ℓ)
      have h3 := (h1.inter h2).preimage hιc
      convert h3 using 1
      ext w
      exact and_assoc.symm
    have hmaps : ∀ w ∈ {w | ι w ∈ V ∧ hinv (ι w) ∈ N ∧ 0 < ℓ (ι w)}, hinv (ι w) ∈ f '' C := by
      intro w hw
      refine ((hNsub hw.2.1).2).mpr ⟨?_, ?_⟩
      · rw [hhh _ hw.1]
        exact (e₂.symm w).2
      · rw [hhh _ hw.1]
        exact hw.2.2.le
    have hΦc : ContinuousOn (fun w => finv (hinv (ι w)))
        {w | ι w ∈ V ∧ hinv (ι w) ∈ N ∧ 0 < ℓ (ι w)} :=
      hfinvc.comp (hhinvc.comp hιc.continuousOn fun w hw => hw.1) hmaps
    have hΦi : InjOn (fun w => finv (hinv (ι w))) {w | ι w ∈ V ∧ hinv (ι w) ∈ N ∧ 0 < ℓ (ι w)} := by
      intro w hw w' hw' hww
      have h1 := hfC.symm.bijOn.injOn (hmaps w hw) (hmaps w' hw') hww
      have h2 := hh.symm.bijOn.injOn hw.1 hw'.1 h1
      exact e₂.symm.injective (Subtype.ext h2)
    have hΦopen := DifferentialGeometry.Topology.invariance_of_domain_isOpen_image hWopen hΦc hΦi
    have hw₀ : e₂ ⟨h (f x), hsheet.1⟩ ∈ {w | ι w ∈ V ∧ hinv (ι w) ∈ N ∧ 0 < ℓ (ι w)} := by
      simp only [mem_ofPred_eq, ι, ContinuousLinearEquiv.symm_apply_apply]
      refine ⟨hh.bijOn.mapsTo hxU, ?_, hpos⟩
      rw [hhinv _ hxU]
      exact hzN
    have hΦw₀ : (fun w => finv (hinv (ι w))) (e₂ ⟨h (f x), hsheet.1⟩) = x := by
      simp only [ι, ContinuousLinearEquiv.symm_apply_apply]
      rw [hhinv _ hxU, hfinv x hxC]
    have hsub : (fun w => finv (hinv (ι w))) ''
        {w | ι w ∈ V ∧ hinv (ι w) ∈ N ∧ 0 < ℓ (ι w)} ⊆ P := by
      rintro _ ⟨w, hw, rfl⟩
      exact hCP (hfC.symm.bijOn.mapsTo (hmaps w hw))
    have hxint : x ∈ interior P :=
      interior_maximal hsub hΦopen (hΦw₀ ▸ mem_image_of_mem _ hw₀)
    exact (mem_frontier_iff_notMem_interior (hCP hxC)).mp hfr hxint
  · intro hzero
    refine mem_frontier_of_halfPlane_sheet_model (by simp) hxC hCP hCnx rfl hfC
      (V := (fun w => w + -h (f x)) '' V) (h := fun w => h w + -h (f x)) hU hxU ?_
      (by simp) hR huR hℓu ?_
    · exact hh.trans ((isPLHomeomorphOn_add_const (-h (f x))).restrict_isOpen hV (subset_univ _)
        (isOpenMap_add_right _ V hV))
    · filter_upwards [hN.mem_nhds hzN] with w hw
      rw [(hNsub hw).2, R.add_mem_iff_left (R.neg_mem hsheet.1), map_add, map_neg, hzero,
        neg_zero, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_boundaryCrossing_straighteningChart (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {D : SingularTwoCell L.space} {BdM B : Set L.space}, NormalSingularCellData D BdM B →
      ∀ {y : L.space}, y ∈ doublePointSet D D.domain → y ∈ BdM →
        ∃ (e : OpenPartialHomeomorph L.space (EuclideanSpace ℝ (Fin 3)))
          (k : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ) (U₀ : Set (EuclideanSpace ℝ (Fin 3))),
          e ∈ (plGroupoid 3).maximalAtlas L.space ∧ y ∈ e.source ∧ IsOpen U₀ ∧ e y ∈ U₀ ∧
            U₀ ⊆ e.target ∧ IsOpen (k '' U₀) ∧ IsPLHomeomorphOn k U₀ (k '' U₀) ∧ k (e y) = 0 ∧
            ∀ z ∈ U₀, (e.symm z ∈ D '' D.domain ↔ k z ∈ crossPlanes ∧ 0 ≤ (k z).2) ∧
              (e.symm z ∈ doublePointSet D D.domain ↔ (k z).1 = 0 ∧ 0 ≤ (k z).2) ∧
              (k z ∈ crossPlanes → 0 ≤ (k z).2 → (e.symm z ∈ BdM ↔ (k z).2 = 0)) := by
  let _ := combinatorialChartedSpace L hL
  have _ : HasGroupoid L.space (plGroupoid 3) := combinatorialChartedSpace_hasGroupoid L hL
  intro D BdM B hD y hy hyBd
  obtain ⟨e, he, hye, N, hcross⟩ := hD.exists_boundary_crossing_chart ⟨hy, hyBd⟩
  have hemax : e ∈ (plGroupoid 3).maximalAtlas L.space :=
    StructureGroupoid.subset_maximalAtlas _ he
  obtain ⟨a, b, A, B', haA, hbB, hfa, hfb, hAP, hBP, hdisj, hAn, hBn, hfA, hfB, hbc,
    hfiber⟩ := hcross
  obtain ⟨U, V₁, h, Lq, hU, hV₁, heyU, hh, hh0, hnear⟩ := hbc.exists_linearEquiv_normalForm
  let ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ (ℝ × ℝ)).comp Lq.toLinearMap
  let πA : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).comp Lq.toLinearMap
  let πB : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).comp Lq.toLinearMap
  have hker : ∀ π : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ, Function.Surjective π →
      Module.finrank ℝ (LinearMap.ker π) = 2 := by
    intro π hπ
    have h := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ, finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at h
    omega
  have hπA : Function.Surjective πA := fun r => ⟨Lq.symm (0, 0, r), by
    change (Lq (Lq.symm (0, 0, r))).2.2 = r
    rw [Lq.apply_symm_apply]⟩
  have hπB : Function.Surjective πB := fun r => ⟨Lq.symm (0, r, 0), by
    change (Lq (Lq.symm (0, r, 0))).2.1 = r
    rw [Lq.apply_symm_apply]⟩
  have huA : Lq.symm (1, 0, 0) ∈ LinearMap.ker πA := by
    change (Lq (Lq.symm (1, 0, 0))).2.2 = 0
    rw [Lq.apply_symm_apply]
  have huB : Lq.symm (1, 0, 0) ∈ LinearMap.ker πB := by
    change (Lq (Lq.symm (1, 0, 0))).2.1 = 0
    rw [Lq.apply_symm_apply]
  have hℓu : ℓ (Lq.symm (1, 0, 0)) ≠ 0 := by
    change (Lq (Lq.symm (1, 0, 0))).1 ≠ 0
    rw [Lq.apply_symm_apply]
    exact one_ne_zero
  have hlocA : ∀ᶠ z in 𝓝 ((e ∘ D) a), z ∈ U ∧
      (z ∈ (e ∘ D) '' A ↔ h z ∈ LinearMap.ker πA ∧ 0 ≤ ℓ (h z)) := by
    rw [hfa]
    filter_upwards [hnear, hU.mem_nhds heyU] with z hz hzU
    exact ⟨hzU, hz.2.1⟩
  have hlocB : ∀ᶠ z in 𝓝 ((e ∘ D) b), z ∈ U ∧
      (z ∈ (e ∘ D) '' B' ↔ h z ∈ LinearMap.ker πB ∧ 0 ≤ ℓ (h z)) := by
    rw [hfb]
    filter_upwards [hnear, hU.mem_nhds heyU] with z hz hzU
    exact ⟨hzU, hz.2.2.1⟩
  have hsheetA := eventually_mem_frontier_iff_of_halfPlane_sheet haA hAP hAn hfA hU hV₁ hh
    (hker πA hπA) huA hℓu hlocA
  have hsheetB := eventually_mem_frontier_iff_of_halfPlane_sheet hbB hBP hBn hfB hU hV₁ hh
    (hker πB hπB) huB hℓu hlocB
  rw [hfa] at hsheetA
  rw [hfb] at hsheetB
  have hev : ∀ᶠ z in 𝓝 (e y),
      ((z ∈ (e ∘ D) '' A ↔ (Lq (h z)).2.2 = 0 ∧ 0 ≤ (Lq (h z)).1) ∧
        (z ∈ (e ∘ D) '' B' ↔ (Lq (h z)).2.1 = 0 ∧ 0 ≤ (Lq (h z)).1)) ∧
      (D.domain ∩ D ⁻¹' e.source) ∩ (e ∘ D) ⁻¹' {z} ⊆ A ∪ B' ∧ z ∈ U ∧ z ∈ e.target ∧
      (∀ x ∈ A, (e ∘ D) x = z → (x ∈ frontier (D.domain ∩ D ⁻¹' e.source) ↔ ℓ (h z) = 0)) ∧
      (∀ x ∈ B', (e ∘ D) x = z → (x ∈ frontier (D.domain ∩ D ⁻¹' e.source) ↔ ℓ (h z) = 0)) := by
    filter_upwards [hnear, hfiber, hU.mem_nhds heyU, e.open_target.mem_nhds (e.map_source hye),
      hsheetA, hsheetB] with z h1 h2 h3 h4 h5 h6
    exact ⟨⟨h1.2.1, h1.2.2.1⟩, h2, h3, h4, h5, h6⟩
  obtain ⟨U₀, hU₀sub, hU₀o, heyU₀⟩ := _root_.mem_nhds_iff.mp hev
  have hU₀U : U₀ ⊆ U := fun z hz => (hU₀sub hz).2.2.1
  have hU₀t : U₀ ⊆ e.target := fun z hz => (hU₀sub hz).2.2.2.1
  have hhU₀o : IsOpen (h '' U₀) := hh.isOpen_image_of_isOpen hV₁ hU₀o hU₀U
  have hhU₀ : IsPLHomeomorphOn h U₀ (h '' U₀) := hh.restrict_isOpen hU₀o hU₀U hhU₀o
  obtain ⟨hLo, hLq⟩ := isPLHomeomorphOn_linearEquiv_image Lq hhU₀o
  obtain ⟨hσo, hσ⟩ := isPLHomeomorphOn_linearEquiv_image crossNormalFormEquiv hLo
  have hk : IsPLHomeomorphOn (fun z => crossNormalFormEquiv (Lq (h z))) U₀
      ((fun x => crossNormalFormEquiv x) '' ((fun x => Lq x) '' (h '' U₀))) :=
    (hhU₀.trans hLq).trans hσ
  have himg : (fun z => crossNormalFormEquiv (Lq (h z))) '' U₀ =
      (fun x => crossNormalFormEquiv x) '' ((fun x => Lq x) '' (h '' U₀)) := by
    rw [image_image, image_image]
  have hZz : ∀ z ∈ U₀, e.symm z ∈ D '' D.domain ↔ z ∈ (e ∘ D) '' A ∨ z ∈ (e ∘ D) '' B' := by
    intro z hz
    have hzt := hU₀t hz
    constructor
    · rintro ⟨x, hx, hxz⟩
      have hxP : x ∈ D.domain ∩ D ⁻¹' e.source := ⟨hx, by
        change D x ∈ e.source
        rw [hxz]
        exact e.map_target hzt⟩
      have hfx : (e ∘ D) x = z := by
        change e (D x) = z
        rw [hxz, e.right_inv hzt]
      rcases (hU₀sub hz).2.1 ⟨hxP, hfx⟩ with hxA | hxB
      · exact Or.inl ⟨x, hxA, hfx⟩
      · exact Or.inr ⟨x, hxB, hfx⟩
    · rintro (⟨x, hx, hxz⟩ | ⟨x, hx, hxz⟩)
      · have hxP := hAP hx
        refine ⟨x, hxP.1, ?_⟩
        rw [← hxz]
        exact (e.left_inv hxP.2).symm
      · have hxP := hBP hx
        refine ⟨x, hxP.1, ?_⟩
        rw [← hxz]
        exact (e.left_inv hxP.2).symm
  have hDz : ∀ z ∈ U₀, e.symm z ∈ doublePointSet D D.domain ↔
      z ∈ (e ∘ D) '' A ∧ z ∈ (e ∘ D) '' B' := by
    intro z hz
    have hzt := hU₀t hz
    rw [← mem_inter_iff, ← mem_doublePointSet_iff_mem_image_inter_of_injOn (e ∘ D) hAP hBP hdisj
      hfA.bijOn.injOn hfB.bijOn.injOn (hU₀sub hz).2.1,
      doublePointSet_comp_openPartialHomeomorph D D.domain e]
    constructor
    · intro h1
      exact ⟨e.symm z, ⟨h1, e.map_target hzt⟩, e.right_inv hzt⟩
    · rintro ⟨w, ⟨hw, hwe⟩, hwz⟩
      rw [← hwz, e.left_inv hwe]
      exact hw
  have hproper := hD.preimage_boundary_eq_frontier
  refine ⟨e, _, U₀, hemax, hye, hU₀o, heyU₀, hU₀t, himg ▸ hσo, himg ▸ hk, ?_, fun z hz => ?_⟩
  · rw [hh0, map_zero, map_zero]
  obtain ⟨⟨hsA, hsB⟩, hcov, -, -, hfrA, hfrB⟩ := hU₀sub hz
  refine ⟨?_, ?_, fun hX hX2 => ?_⟩
  · rw [hZz z hz, hsA, hsB]
    change _ ↔ ((Lq (h z)).2.1 = 0 ∨ (Lq (h z)).2.2 = 0) ∧ 0 ≤ (Lq (h z)).1
    tauto
  · rw [hDz z hz, hsA, hsB]
    change _ ↔ ((Lq (h z)).2.1, (Lq (h z)).2.2) = ((0 : ℝ), (0 : ℝ)) ∧ 0 ≤ (Lq (h z)).1
    rw [Prod.mk.injEq]
    tauto
  · have hzt := hU₀t hz
    have hZ : e.symm z ∈ D '' D.domain := (hZz z hz).mpr (by
      rw [hsA, hsB]
      change ((Lq (h z)).2.1 = 0 ∨ (Lq (h z)).2.2 = 0) at hX
      change 0 ≤ (Lq (h z)).1 at hX2
      tauto)
    obtain ⟨x, hx, hxz⟩ := hZ
    have hxP : x ∈ D.domain ∩ D ⁻¹' e.source := ⟨hx, by
      change D x ∈ e.source
      rw [hxz]
      exact e.map_target hzt⟩
    have hfx : (e ∘ D) x = z := by
      change e (D x) = z
      rw [hxz, e.right_inv hzt]
    have hfrP : x ∈ frontier (D.domain ∩ D ⁻¹' e.source) ↔ ℓ (h z) = 0 := by
      rcases hcov ⟨hxP, hfx⟩ with hxA | hxB
      · exact hfrA x hxA hfx
      · exact hfrB x hxB hfx
    have hfrD : x ∈ frontier (D.domain ∩ D ⁻¹' e.source) ↔ x ∈ frontier D.domain := by
      constructor
      · intro h1
        exact ContinuousWithinAt.mem_frontier_of_mem_frontier_inter_preimage
          (D.continuousOn x hx) hx e.open_source hxP.2 h1
      · intro h1
        refine (mem_frontier_iff_notMem_interior hxP).mpr fun h2 => ?_
        exact (mem_frontier_iff_notMem_interior hx).mp h1 (interior_mono inter_subset_left h2)
    rw [← hxz]
    change D x ∈ BdM ↔ (Lq (h z)).1 = 0
    rw [← hfrP.trans (show ℓ (h z) = 0 ↔ (Lq (h z)).1 = 0 from Iff.rfl), hfrD, ← hproper]
    exact ⟨fun h1 => ⟨hx, h1⟩, fun h1 => h1.2⟩

theorem exists_linearEquiv_snd_eq_of_ne_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = 3) {ℓ : F →ₗ[ℝ] ℝ}
    (hℓ : ℓ ≠ 0) : ∃ M : F ≃ₗ[ℝ] (ℝ × ℝ) × ℝ, ∀ v, (M v).2 = ℓ v := by
  obtain ⟨M, hM⟩ :=
    DifferentialGeometry.Analysis.exists_linear_equiv_snd_eq_of_ne_zero 2 (by omega) hℓ
  let e : ((Fin 2 → ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
    (LinearEquiv.finTwoArrow (R := ℝ) (M := ℝ)).prodCongr (LinearEquiv.refl ℝ ℝ)
  refine ⟨M.trans e, fun v => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.finTwoArrow_apply,
    hM v]
  rfl

theorem isPLHomeomorphOn_of_openPartialHomeomorph {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G]
    (τ : OpenPartialHomeomorph F G) (h1 : IsPiecewiseAffineOn τ τ.source)
    (h2 : IsPiecewiseAffineOn τ.symm τ.target) {S : Set F} (hS : IsOpen S)
    (hSs : S ⊆ τ.source) : IsOpen (τ '' S) ∧ IsPLHomeomorphOn τ S (τ '' S) := by
  have hopen : IsOpen (τ '' S) := τ.isOpen_image_of_subset_source hS hSs
  refine ⟨hopen, (τ.injOn.mono hSs).bijOn_image, h1.mono hS hSs, ?_⟩
  refine (h2.mono hopen fun y hy => ?_).congr fun y hy => ?_
  · obtain ⟨x, hx, rfl⟩ := hy
    exact τ.map_source (hSs hx)
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [(τ.injOn.mono hSs).leftInvOn_invFunOn hx, τ.left_inv (hSs hx)]

theorem smul_mem_halfCross_iff {v : (ℝ × ℝ) × ℝ} {s : ℝ} (hs : 0 < s) :
    (s • v ∈ crossPlanes ∧ 0 ≤ (s • v).2) ↔ (v ∈ crossPlanes ∧ 0 ≤ v.2) := by
  change ((s • v).1.1 = 0 ∨ (s • v).1.2 = 0) ∧ 0 ≤ (s • v).2 ↔
    (v.1.1 = 0 ∨ v.1.2 = 0) ∧ 0 ≤ v.2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_eq_zero, hs.ne', false_or]
  rw [mul_nonneg_iff_of_pos_left hs]

open Classical in
theorem exists_endChart_of_mem_boundary (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : SingularTwoCell L.space) (BdM B W : Set L.space), NormalSingularCellData D BdM B →
      IsPLBoundarySide D W BdM → ∀ y ∈ doublePointSet D D.domain, y ∈ BdM →
        ∃ (ψ : (ℝ × ℝ) × ℝ → E) (V : Set ((ℝ × ℝ) × ℝ)) (Ω : Set E), IsOpen V ∧ IsOpen Ω ∧
          IsPLHomeomorphOn ψ V (L.space ∩ Ω) ∧ (0 : (ℝ × ℝ) × ℝ) ∈ V ∧ ψ 0 = y ∧
            (∀ p ∈ V, ψ p ∈ Subtype.val '' (D '' D.domain) ↔ p ∈ crossPlanes ∧ 0 ≤ p.2) ∧
            (∀ p ∈ V, ψ p ∈ Subtype.val '' doublePointSet D D.domain ↔ p.1 = 0 ∧ 0 ≤ p.2) ∧
            (∀ p ∈ V, ψ p ∈ Subtype.val '' W ↔ 0 ≤ p.2) ∧
            ∀ p ∈ V, ψ p ∈ Subtype.val '' BdM ↔ p.2 = 0 := by
  let _ := combinatorialChartedSpace L hL
  have _ : HasGroupoid L.space (plGroupoid 3) := combinatorialChartedSpace_hasGroupoid L hL
  intro D BdM B W hD hside y hy hyBd
  obtain ⟨e, k, U₀, hemax, hye, hU₀o, heyU₀, -, -, hk, hk0, hkf⟩ :=
    exists_boundaryCrossing_straighteningChart L hL hD hy hyBd
  obtain ⟨x₀, hx₀, -, -, -, hx₀y, -⟩ := hy
  have hx₀fr : x₀ ∈ frontier D.domain := by
    rw [← hD.preimage_boundary_eq_frontier]
    exact ⟨hx₀, show D x₀ ∈ BdM from hx₀y ▸ hyBd⟩
  obtain ⟨e', ℓ', he', hℓ', hye', hW', hB'⟩ := hside.2.2.2.2 y ⟨x₀, hx₀fr, hx₀y⟩
  obtain ⟨M', hM'⟩ := exists_linearEquiv_snd_eq_of_ne_zero (by simp) hℓ'
  have hℓ'y : ℓ' (e' y) = 0 := (hB' y hye').mp hyBd
  have hτ : e.symm.trans e' ∈ plGroupoid 3 :=
    StructureGroupoid.compatible_of_mem_maximalAtlas hemax he'
  obtain ⟨hτ1, hτ2⟩ := mem_plGroupoid_iff.mp hτ
  have hU₁o : IsOpen (U₀ ∩ (e.symm.trans e').source) := hU₀o.inter (e.symm.trans e').open_source
  have heyU₁ : e y ∈ U₀ ∩ (e.symm.trans e').source := by
    refine ⟨heyU₀, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, e.symm_source]
    exact ⟨e.map_source hye, by rw [mem_preimage, e.left_inv hye]; exact hye'⟩
  have hU₁U₀ : U₀ ∩ (e.symm.trans e').source ⊆ U₀ := inter_subset_left
  have he'src : ∀ z ∈ U₀ ∩ (e.symm.trans e').source, e.symm z ∈ e'.source := by
    intro z hz
    have h1 := hz.2
    rw [OpenPartialHomeomorph.trans_source] at h1
    exact h1.2
  have hkU₁o : IsOpen (k '' (U₀ ∩ (e.symm.trans e').source)) :=
    invariance_of_domain_isOpen_image_of_finrank_eq (by simp) hU₁o
      (hk.isPiecewiseAffineOn.continuousOn.mono hU₁U₀) (hk.bijOn.injOn.mono hU₁U₀)
  have hk₁ := hk.restrict_isOpen hU₁o hU₁U₀ hkU₁o
  obtain ⟨hτU₁o, hτU₁⟩ := isPLHomeomorphOn_of_openPartialHomeomorph _ hτ1 hτ2 hU₁o
    inter_subset_right
  obtain ⟨hMo, hMpl⟩ := isPLHomeomorphOn_linearEquiv_image M' hτU₁o
  have htr := (isPLHomeomorphOn_add_const (-M' (e' y))).restrict_isOpen hMo (subset_univ _)
    (isOpenMap_add_right _ _ hMo)
  have hTo := isOpenMap_add_right (-M' (e' y)) _ hMo
  have hT := hk₁.symm.trans (hτU₁.trans (hMpl.trans htr))
  have hkinv : ∀ p ∈ k '' (U₀ ∩ (e.symm.trans e').source),
      Function.invFunOn k (U₀ ∩ (e.symm.trans e').source) p ∈ U₀ ∩ (e.symm.trans e').source ∧
        k (Function.invFunOn k (U₀ ∩ (e.symm.trans e').source) p) = p :=
    fun p hp => ⟨hk₁.bijOn.surjOn.mapsTo_invFunOn hp, hk₁.bijOn.invOn_invFunOn.2 hp⟩
  have h0k : (0 : (ℝ × ℝ) × ℝ) ∈ k '' (U₀ ∩ (e.symm.trans e').source) := ⟨e y, heyU₁, hk0⟩
  obtain ⟨G, ρT, hρT, hρTsub, hG, hGT, hGhom0⟩ :=
    hT.exists_isPLHomeomorphOn_univ_homogeneous hkU₁o hTo h0k
  have hball : ∀ p ∈ ball (0 : (ℝ × ℝ) × ℝ) ρT, ∃ z ∈ U₀ ∩ (e.symm.trans e').source,
      k z = p ∧ G p = M' (e' (e.symm z)) + -M' (e' y) := by
    intro p hp
    obtain ⟨hz, hkz⟩ := hkinv p (hρTsub hp)
    exact ⟨_, hz, hkz, hGT hp⟩
  have hG0 : G 0 = 0 := by
    obtain ⟨z, hz, hkz, hGz⟩ := hball 0 (mem_ball_self hρT)
    have hze : z = e y := hk.bijOn.injOn (hU₁U₀ hz) heyU₀ (hkz.trans hk0.symm)
    rw [hGz, hze, e.left_inv hye, add_neg_cancel]
  have hGhom : ∀ v : (ℝ × ℝ) × ℝ, ∀ s : ℝ, 0 ≤ s → G (s • v) = s • G v := by
    intro v s hs
    simpa [hG0] using hGhom0 v s hs
  have hsnd : ∀ z, (M' (e' (e.symm z)) + -M' (e' y)).2 = ℓ' (e' (e.symm z)) := by
    intro z
    rw [Prod.snd_add, Prod.snd_neg, hM', hM', hℓ'y, neg_zero, add_zero]
  have hsmall : ∀ p : (ℝ × ℝ) × ℝ, ∃ s : ℝ, 0 < s ∧ s • p ∈ ball (0 : (ℝ × ℝ) × ℝ) ρT := by
    intro p
    have hn : 0 ≤ ‖p‖ := norm_nonneg p
    have hden : 0 < 2 * (‖p‖ + 1) :=
      mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hn zero_lt_one)
    have hs : 0 < ρT / (2 * (‖p‖ + 1)) := div_pos hρT hden
    refine ⟨ρT / (2 * (‖p‖ + 1)), hs, ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le, div_mul_eq_mul_div,
      div_lt_iff₀ hden]
    nlinarith only [hρT, hn]
  have hpos : ∀ p ∈ crossPlanes, 0 ≤ p.2 → 0 ≤ (G p).2 := by
    intro p hp hp2
    obtain ⟨s, hs, hsp⟩ := hsmall p
    obtain ⟨z, hz, hkz, hGz⟩ := hball _ hsp
    have hX : k z ∈ crossPlanes ∧ 0 ≤ (k z).2 := by
      rw [hkz]
      exact (smul_mem_halfCross_iff hs).mpr ⟨hp, hp2⟩
    have h0 := (hW' _ (he'src z hz)).mp (hside.1 (((hkf z (hU₁U₀ hz)).1).mpr hX))
    have hsG : 0 ≤ (G (s • p)).2 := by
      rw [hGz, hsnd z]
      exact h0
    rw [hGhom p s hs.le, Prod.smul_snd, smul_eq_mul] at hsG
    exact (mul_nonneg_iff_of_pos_left hs).mp hsG
  have hzero : ∀ p ∈ crossPlanes, 0 ≤ p.2 → ((G p).2 = 0 ↔ p.2 = 0) := by
    intro p hp hp2
    obtain ⟨s, hs, hsp⟩ := hsmall p
    obtain ⟨z, hz, hkz, hGz⟩ := hball _ hsp
    have hX : k z ∈ crossPlanes ∧ 0 ≤ (k z).2 := by
      rw [hkz]
      exact (smul_mem_halfCross_iff hs).mpr ⟨hp, hp2⟩
    have key : (G (s • p)).2 = 0 ↔ (s • p).2 = 0 := by
      rw [hGz, hsnd z, ← hB' _ (he'src z hz), ← hkz]
      exact (hkf z (hU₁U₀ hz)).2.2 hX.1 hX.2
    rw [hGhom p s hs.le, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul, mul_eq_zero,
      mul_eq_zero, or_iff_right hs.ne', or_iff_right hs.ne'] at key
    exact key
  obtain ⟨Θ, hΘ, hΘ0, -, hΘX, hΘA, hΘP, hΘZ⟩ :=
    exists_homogeneous_normalForm_crossHalfSpace hG hGhom hpos hzero
  have hGinj : Function.Injective G := fun x x' h => hG.bijOn.injOn (mem_univ x) (mem_univ x') h
  set Ginv := Function.invFunOn G univ with hGinvdef
  have hGinvG : ∀ q, Ginv (G q) = q := fun q => hG.bijOn.invOn_invFunOn.1 (mem_univ q)
  have hGGinv : ∀ w, G (Ginv w) = w := fun w => hG.bijOn.invOn_invFunOn.2 (mem_univ w)
  have hGinvc : Continuous Ginv :=
    continuousOn_univ.mp hG.isPiecewiseAffineOn_invFunOn.continuousOn
  have hGinv0 : Ginv 0 = 0 := by
    have h := hGinvG 0
    rwa [hG0] at h
  have hAc : Continuous fun w : (ℝ × ℝ) × ℝ => M'.symm (w + M' (e' y)) :=
    (LinearMap.continuous_of_finiteDimensional M'.symm.toLinearMap).comp
      (continuous_id.add continuous_const)
  have hA0 : M'.symm (0 + M' (e' y)) = e' y := by rw [zero_add, LinearEquiv.symm_apply_apply]
  have hnhds : (fun w : (ℝ × ℝ) × ℝ => M'.symm (w + M' (e' y))) ⁻¹' e'.target ∩
      Ginv ⁻¹' ball (0 : (ℝ × ℝ) × ℝ) ρT ∈ 𝓝 (0 : (ℝ × ℝ) × ℝ) :=
    Filter.inter_mem (hAc.continuousAt.preimage_mem_nhds
      (by rw [hA0]; exact e'.open_target.mem_nhds (e'.map_source hye')))
      (hGinvc.continuousAt.preimage_mem_nhds (by rw [hGinv0]; exact ball_mem_nhds 0 hρT))
  obtain ⟨ρs, hρs, hρsball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hgerm : ∀ w ∈ ball (0 : (ℝ × ℝ) × ℝ) ρs, ∃ z ∈ U₀ ∩ (e.symm.trans e').source,
      e'.symm (M'.symm (w + M' (e' y))) = e.symm z ∧ w = G (k z) := by
    intro w hw
    obtain ⟨z, hz, hkz, hGz⟩ := hball _ (hρsball hw).2
    refine ⟨z, hz, ?_, by rw [hkz, hGGinv]⟩
    have hw' : w = M' (e' (e.symm z)) + -M' (e' y) := by rw [← hGz, hGGinv]
    rw [hw', neg_add_cancel_right, LinearEquiv.symm_apply_apply, e'.left_inv (he'src z hz)]
  have hsndA : ∀ w : (ℝ × ℝ) × ℝ, ℓ' (M'.symm (w + M' (e' y))) = w.2 := by
    intro w
    rw [← hM', LinearEquiv.apply_symm_apply, Prod.snd_add, hM', hℓ'y, add_zero]
  have hVo : IsOpen (Θ ⁻¹' ball (0 : (ℝ × ℝ) × ℝ) ρs) :=
    isOpen_ball.preimage (continuousOn_univ.mp hΘ.isPiecewiseAffineOn.continuousOn)
  have hΘimg : Θ '' (Θ ⁻¹' ball (0 : (ℝ × ℝ) × ℝ) ρs) = ball (0 : (ℝ × ℝ) × ℝ) ρs :=
    image_preimage_eq _ fun w => by
      obtain ⟨p, -, hp⟩ := hΘ.bijOn.surjOn (mem_univ w)
      exact ⟨p, hp⟩
  have hΘV := hΘ.restrict_isOpen hVo (subset_univ _) (by rw [hΘimg]; exact isOpen_ball)
  rw [hΘimg] at hΘV
  have hballo : IsOpen (ball (0 : (ℝ × ℝ) × ℝ) ρs) := isOpen_ball
  have htr₂ := (isPLHomeomorphOn_add_const (M' (e' y))).restrict_isOpen hballo
    (subset_univ _) (isOpenMap_add_right _ _ hballo)
  obtain ⟨hA₁o, hA₁⟩ := isPLHomeomorphOn_linearEquiv_image M'.symm
    (isOpenMap_add_right (M' (e' y)) _ hballo)
  have hA : IsPLHomeomorphOn (fun w : (ℝ × ℝ) × ℝ => M'.symm (w + M' (e' y)))
      (ball (0 : (ℝ × ℝ) × ℝ) ρs) _ := htr₂.trans hA₁
  have hAt : (fun x => M'.symm x) '' ((fun w => w + M' (e' y)) '' ball (0 : (ℝ × ℝ) × ℝ) ρs) ⊆
      e'.target := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact (hρsball hw).1
  obtain ⟨Ω, hΩ, -, hvalPL⟩ :=
    exists_isPLHomeomorphOn_val_symm_of_mem_maximalAtlas (E := E) L hL he' hA₁o hAt
  have hψ := hΘV.trans (hA.trans hvalPL)
  refine ⟨_, _, Ω, hVo, hΩ, hψ, ?_, ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · change Θ 0 ∈ ball (0 : (ℝ × ℝ) × ℝ) ρs
    rw [hΘ0]
    exact mem_ball_self hρs
  · change ((e'.symm (M'.symm (Θ 0 + M' (e' y))) : L.space) : E) = y
    rw [hΘ0, hA0, e'.left_inv hye']
  · obtain ⟨z, hz, hez, hwz⟩ := hgerm _ hp
    change ((e'.symm (M'.symm (Θ p + M' (e' y))) : L.space) : E) ∈
      Subtype.val '' (D '' D.domain) ↔ _
    rw [hez, Subtype.val_injective.mem_set_image, (hkf z (hU₁U₀ hz)).1, ← hΘX p, hwz,
      hGinj.mem_set_image]
    rfl
  · obtain ⟨z, hz, hez, hwz⟩ := hgerm _ hp
    change ((e'.symm (M'.symm (Θ p + M' (e' y))) : L.space) : E) ∈
      Subtype.val '' doublePointSet D D.domain ↔ _
    rw [hez, Subtype.val_injective.mem_set_image, (hkf z (hU₁U₀ hz)).2.1, ← hΘA p, hwz,
      hGinj.mem_set_image]
    rfl
  · change ((e'.symm (M'.symm (Θ p + M' (e' y))) : L.space) : E) ∈ Subtype.val '' W ↔ _
    rw [Subtype.val_injective.mem_set_image, hW' _ (e'.map_target (hρsball hp).1),
      e'.right_inv (hρsball hp).1, hsndA, hΘP]
  · change ((e'.symm (M'.symm (Θ p + M' (e' y))) : L.space) : E) ∈ Subtype.val '' BdM ↔ _
    rw [Subtype.val_injective.mem_set_image, hB' _ (e'.map_target (hρsball hp).1),
      e'.right_inv (hρsball hp).1, hsndA, hΘZ]

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryBranchEndChart

section ArcStraighteningExtension

open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem exists_arcStraightening_extension {S Z D W Bd : Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D) (hγ1 : γ 1 ∈ Bd)
    {Φ : (ℝ × ℝ) × ℝ → A} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set A} {τ s : ℝ}
    (hN : IsOpen N) (hΩ : IsOpen Ω) (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω))
    (hτ : 0 < τ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hcore : coreSegment τ ⊆ N)
    (hΦcore : Φ '' coreSegment τ = γ '' Icc 0 s) (hΦtip : Φ ((0, 0), τ) = γ s)
    (hZ : ∀ p ∈ N, Φ p ∈ Z ↔ p ∈ crossPlanes ∧ 0 ≤ p.2)
    (hD : ∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2)
    (hW : ∀ p ∈ N, Φ p ∈ W ↔ 0 ≤ p.2) (hBd : ∀ p ∈ N, Φ p ∈ Bd ↔ p.2 = 0)
    {ψ : (ℝ × ℝ) × ℝ → A} {V : Set ((ℝ × ℝ) × ℝ)} {Ω' : Set A}
    (hV : IsOpen V) (hΩ' : IsOpen Ω') (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω'))
    (hψZ : ∀ p ∈ V, ψ p ∈ Z ↔ p ∈ crossPlanes ∧ p.2 ≤ 0)
    (hψD : ∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0 ∧ p.2 ≤ 0)
    (hψW : ∀ p ∈ V, ψ p ∈ W ↔ p.2 ≤ 0) (hψBd : ∀ p ∈ V, ψ p ∈ Bd ↔ p.2 = 0)
    (hcov : γ '' Icc s 1 ⊆ S ∩ Ω') :
    ∃ (Φ' : (ℝ × ℝ) × ℝ → A) (N' : Set ((ℝ × ℝ) × ℝ)) (Ω'' : Set A) (τ' : ℝ),
      IsOpen N' ∧ IsOpen Ω'' ∧ IsPLHomeomorphOn Φ' N' (S ∩ Ω'') ∧ 0 < τ' ∧
      coreSegment τ' ⊆ N' ∧ Φ' '' coreSegment τ' = γ '' Icc 0 1 ∧
      (∀ p ∈ N', Φ' p ∈ Z ↔ p ∈ crossPlanes ∧ 0 ≤ p.2 ∧ p.2 ≤ τ') ∧
      (∀ p ∈ N', Φ' p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ') ∧
      (∀ p ∈ N', Φ' p ∈ W ↔ 0 ≤ p.2 ∧ p.2 ≤ τ') ∧
      (∀ p ∈ N', Φ' p ∈ Bd ↔ p.2 = 0 ∨ p.2 = τ') := by
  classical
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ → (ℝ × ℝ) × ℝ, w = fun r => Function.invFunOn ψ V (γ r) :=
    ⟨_, rfl⟩
  have hγSΩ : ∀ r ∈ Icc s 1, γ r ∈ S ∩ Ω' := fun r hr => hcov ⟨r, hr, rfl⟩
  have hIcc : ∀ r ∈ Icc s 1, r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨hs0.trans hr.1, hr.2⟩
  have hwV : ∀ r ∈ Icc s 1, w r ∈ V := fun r hr => by
    rw [hwdef]
    exact hψ.bijOn.surjOn.mapsTo_invFunOn (hγSΩ r hr)
  have hψw : ∀ r ∈ Icc s 1, ψ (w r) = γ r := fun r hr => by
    rw [hwdef]
    exact hψ.bijOn.invOn_invFunOn.2 (hγSΩ r hr)
  have hwax : ∀ r ∈ Icc s 1, (w r).1 = 0 ∧ (w r).2 ≤ 0 := fun r hr =>
    (hψD (w r) (hwV r hr)).mp (by rw [hψw r hr]; exact hγD r (hIcc r hr))
  have hweq : ∀ r ∈ Icc s 1, w r = ((0, 0), (w r).2) := fun r hr =>
    Prod.ext ((hwax r hr).1.trans Prod.mk_zero_zero.symm) rfl
  have hνc : ContinuousOn (fun r => (w r).2) (Icc s 1) := by
    have h1 : ContinuousOn (Function.invFunOn ψ V) (S ∩ Ω') :=
      hψ.isPiecewiseAffineOn_invFunOn.continuousOn
    have h2 : ContinuousOn γ (Icc s 1) := hγc.mono fun r hr => hIcc r hr
    rw [hwdef]
    exact continuous_snd.comp_continuousOn (h1.comp h2 fun r hr => hγSΩ r hr)
  have hνi : InjOn (fun r => (w r).2) (Icc s 1) := by
    intro r₁ hr₁ r₂ hr₂ h
    apply hγi (hIcc r₁ hr₁) (hIcc r₂ hr₂)
    rw [← hψw r₁ hr₁, ← hψw r₂ hr₂, hweq r₁ hr₁, hweq r₂ hr₂]
    exact congrArg (fun t => ψ ((0, 0), t)) h
  have hsmem : s ∈ Icc s 1 := ⟨le_rfl, hs1.le⟩
  have h1mem : (1 : ℝ) ∈ Icc s 1 := ⟨hs1.le, le_rfl⟩
  have hw1 : (w 1).2 = 0 := (hψBd (w 1) (hwV 1 h1mem)).mp (by rw [hψw 1 h1mem]; exact hγ1)
  have hlt : (w s).2 < (w 1).2 := by
    rcases (hwax s hsmem).2.lt_or_eq with h | h
    · rwa [hw1]
    · exact absurd (hνi hsmem h1mem (h.trans hw1.symm)) hs1.ne
  have hνmono : StrictMonoOn (fun r => (w r).2) (Icc s 1) :=
    hνc.strictMonoOn_of_injOn_Icc hs1.le hlt.le hνi
  set v' := (w 1).2 - (w s).2 with hv'def
  have hv' : 0 < v' := sub_pos.mpr hlt
  have hws : (w s).2 = -v' := by rw [hv'def, hw1]; ring
  have hcoreψ : ∀ v ∈ Icc (0 : ℝ) v', ∃ r ∈ Icc s 1,
      (w r).2 = (w s).2 + v ∧ w s + ((0, 0), v) = w r := by
    intro v hv
    have hmem : (w s).2 + v ∈ Icc (w s).2 (w 1).2 :=
      ⟨le_add_of_nonneg_right hv.1, by linarith only [hv.2, hv'def]⟩
    obtain ⟨r, hr, hνr⟩ := intermediate_value_Icc hs1.le hνc hmem
    simp only at hνr
    refine ⟨r, hr, hνr, ?_⟩
    rw [hweq r hr, hweq s hsmem, hνr]
    ext <;> simp
  have hq₀N : ((0, 0), τ) ∈ N := hcore ⟨rfl, hτ.le, le_rfl⟩
  have hw₀eq : Function.invFunOn ψ V (Φ ((0, 0), τ)) = w s := by rw [hΦtip, hwdef]
  have hori : ∀ v : ℝ, 0 < v → v ≤ v' → ∀ u : ℝ, 0 < u → u ≤ τ →
      Φ ((0, 0), τ - u) ≠ ψ (Function.invFunOn ψ V (Φ ((0, 0), τ)) + ((0, 0), v)) := by
    intro v hv hvv u hu huτ heq
    obtain ⟨r, hr, hνr, hwr⟩ := hcoreψ v ⟨hv.le, hvv⟩
    rw [hw₀eq, hwr, hψw r hr] at heq
    have hmem : Φ ((0, 0), τ - u) ∈ γ '' Icc 0 s := by
      rw [← hΦcore]
      exact ⟨_, ⟨rfl, sub_nonneg.mpr huτ, sub_le_self τ hu.le⟩, rfl⟩
    obtain ⟨r₁, hr₁, hγr₁⟩ := hmem
    have hrr : r₁ = r := hγi ⟨hr₁.1, hr₁.2.trans hs1.le⟩ (hIcc r hr) (hγr₁.trans heq)
    have hrs : r ≠ s := by
      intro hrs
      rw [hrs] at hνr
      linarith only [hνr, hv]
    exact hrs (le_antisymm (hrr ▸ hr₁.2) hr.1)
  obtain ⟨G, ρ, μ, hρ, hμ, hG, hballN, hGloc, hGX, hGL, hGq₀, hGhom, hGcore⟩ :=
    exists_junction hN hV hΩ hΩ' hΦ hψ
      (fun p hp hp2 => by rw [hZ p hp]; exact and_iff_left hp2.le)
      (fun p hp hp2 => by rw [hD p hp]; exact and_iff_left hp2.le)
      (c := 0) (fun p hp hp2 => by rw [hψZ p hp]; exact and_iff_left hp2.le)
      (fun p hp hp2 => by rw [hψD p hp]; exact and_iff_left hp2.le)
      hτ hq₀N (by rw [hΦtip]; exact (hγSΩ s hsmem).2) (by rw [hw₀eq, hws]; exact neg_lt_zero.mpr hv')
      hv' hτ hori
  rw [hw₀eq] at hGq₀
  set τ₁ := τ + μ * v' with hτ₁def
  have hμv : 0 < μ * v' := mul_pos hμ hv'
  have hττ₁ : τ < τ₁ := by rw [hτ₁def]; exact lt_add_of_pos_right τ hμv
  have hGq₀' : G ((0, 0), τ) = ((0, 0), -v') := by rw [hGq₀, hweq s hsmem, hws]
  have hGqf : G ((0, 0), τ₁) = 0 := by
    rw [hτ₁def, hGcore (μ * v') hμv.le, hGq₀, mul_div_cancel_left₀ v' hμ.ne', hweq s hsmem,
      hws]
    ext <;> simp
  have hGc : Continuous G := continuousOn_univ.mp hG.isPiecewiseAffineOn.continuousOn
  obtain ⟨Wf, ρf, hρf, -, hWf, hWfG, hWfhom⟩ :=
    hG.exists_isPLHomeomorphOn_univ_homogeneous isOpen_univ isOpen_univ
      (mem_univ ((0, 0), τ₁))
  have hWfq : Wf ((0, 0), τ₁) = 0 := (hWfG (mem_ball_self hρf)).trans hGqf
  have hcyl := add_axis_of_homogeneous hμ hv' hτ₁def hρf hGhom hGq₀' hWfG hWfq hWfhom
  have hflat : ∀ p : (ℝ × ℝ) × ℝ,
      Wf p = Wf (p.1, τ₁) + ((0, 0), (p.2 - τ₁) / μ) := by
    intro p
    have h := hcyl (p.1, 0) (p.2 - τ₁)
    have e1 : ((0, 0), τ₁) + (p.1, (0 : ℝ)) = (p.1, τ₁) := by ext <;> simp
    have e2 : ((0, 0), τ₁) + (p.1, (0 : ℝ)) + ((0, 0), p.2 - τ₁) = p := by ext <;> simp
    rwa [e2, e1] at h
  set lam : ℝ × ℝ → ℝ := fun a => (Wf (a, τ₁)).2 with hlamdef
  have hlamPA : IsPiecewiseAffineOn lam univ := by
    let emb : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
      (LinearMap.inl ℝ (ℝ × ℝ) ℝ).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) ((0, 0), τ₁)
    have hemb : IsPiecewiseAffineOn emb univ := isPiecewiseAffineOn_of_affine emb isOpen_univ
    have h := (hWf.isPiecewiseAffineOn.comp hemb).affine_comp
      (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
    rw [preimage_univ, inter_univ] at h
    refine h.congr fun a _ => ?_
    simp only [hlamdef, Function.comp_apply, emb]
    congr 2
    ext <;> simp
  have hlam0 : lam 0 = 0 := by
    change (Wf ((0, 0), τ₁)).2 = 0
    rw [hWfq]
    rfl
  set cf : ℝ × ℝ → ℝ := fun a => -μ * lam a with hcfdef
  have hcfPA : IsPiecewiseAffineOn cf univ :=
    (isPiecewiseAffineOn_real_affine hlamPA (-μ) 0).congr fun a _ => by simp [hcfdef]
  have hcf0 : cf 0 = 0 := by simp [hcfdef, hlam0]
  set t₁ := τ + μ * v' / 2 with ht₁def
  set Sc := verticalClamp cf t₁ with hScdef
  have hSc : IsPLHomeomorphOn Sc univ univ := isPLHomeomorphOn_verticalClamp hcfPA t₁
  set G' := G ∘ Sc with hG'def
  have hG' : IsPLHomeomorphOn G' univ univ := hSc.trans hG
  have hG'c : Continuous G' := continuousOn_univ.mp hG'.isPiecewiseAffineOn.continuousOn
  have hScfst : ∀ p, (Sc p).1 = p.1 := fun p => rfl
  have hG'X : ∀ p, p ∈ crossPlanes ↔ G' p ∈ crossPlanes := fun p =>
    Iff.trans Iff.rfl (hGX (Sc p))
  have hG'L : ∀ p, p.1 = 0 ↔ (G' p).1 = 0 := fun p => Iff.trans Iff.rfl (hGL (Sc p))
  have hG'axis : ∀ t, G' ((0, 0), t) = G ((0, 0), t) := fun t => by
    simp only [hG'def, Function.comp_apply, hScdef, verticalClamp_axis hcf0]
  set ρ' := min ρ (μ * v' / 2) with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ (half_pos hμv)
  have hball' : ball (((0 : ℝ), (0 : ℝ)), τ) ρ' ⊆ ball ((0, 0), τ) ρ :=
    ball_subset_ball (min_le_left _ _)
  have hScball : ∀ p ∈ ball (((0 : ℝ), (0 : ℝ)), τ) ρ', Sc p = p := by
    intro p hp
    apply verticalClamp_of_le
    have h1 : dist p.2 τ < ρ' := lt_of_le_of_lt (le_max_right _ _) (mem_ball.mp hp)
    rw [Real.dist_eq] at h1
    have h2 := le_abs_self (p.2 - τ)
    have h3 : ρ' ≤ μ * v' / 2 := min_le_right _ _
    rw [ht₁def]
    linarith only [h1, h2, h3]
  have hG'loc : ∀ p ∈ ball (((0 : ℝ), (0 : ℝ)), τ) ρ', G' p ∈ V ∧ ψ (G' p) = Φ p := by
    intro p hp
    simp only [hG'def, Function.comp_apply, hScball p hp]
    exact hGloc p (hball' hp)
  have hG'core : ∀ u : ℝ, 0 ≤ u → u ≤ μ * v' → ∃ r ∈ Icc s 1,
      G' ((0, 0), τ + u) = w r ∧ (w r).2 = (w s).2 + u / μ := by
    intro u hu huv
    have hmem : u / μ ∈ Icc (0 : ℝ) v' :=
      ⟨div_nonneg hu hμ.le, by rw [div_le_iff₀ hμ]; simpa only [mul_comm] using huv⟩
    obtain ⟨r, hr, hνr, hwr⟩ := hcoreψ (u / μ) hmem
    exact ⟨r, hr, by rw [hG'axis, hGcore u hu, hGq₀, hwr], hνr⟩
  have hGsurj' : Function.Surjective G' := fun y => by
    obtain ⟨x, -, hx⟩ := hG'.bijOn.surjOn (mem_univ y)
    exact ⟨x, hx⟩
  have hN₂ : IsOpen (G' ⁻¹' V) := hV.preimage hG'c
  have hGimg : G' '' (G' ⁻¹' V) = V := image_preimage_eq V hGsurj'
  have hGN₂ : IsPLHomeomorphOn G' (G' ⁻¹' V) V := by
    have h := hG'.restrict_isOpen hN₂ (subset_univ _) (by rw [hGimg]; exact hV)
    rwa [hGimg] at h
  have hΞ : IsPLHomeomorphOn (ψ ∘ G') (G' ⁻¹' V) (S ∩ Ω') := hGN₂.trans hψ
  set Φ' : (ℝ × ℝ) × ℝ → A := fun p => if p.2 ≤ τ then Φ p else ψ (G' p) with hΦ'def
  set N₁ : Set ((ℝ × ℝ) × ℝ) := (N ∩ {p | p.2 < τ}) ∪ ball ((0, 0), τ) ρ' with hN₁def
  set N₃ : Set ((ℝ × ℝ) × ℝ) := G' ⁻¹' V ∩ {p | τ < p.2} with hN₃def
  have hN₁o : IsOpen N₁ :=
    (hN.inter (isOpen_lt continuous_snd continuous_const)).union isOpen_ball
  have hN₃o : IsOpen N₃ := hN₂.inter (isOpen_lt continuous_const continuous_snd)
  have hN₁N : N₁ ⊆ N := union_subset inter_subset_left fun p hp => (hballN (hball' hp)).1
  have hN₃N₂ : N₃ ⊆ G' ⁻¹' V := inter_subset_left
  have hEq₁ : EqOn Φ' Φ N₁ := by
    rintro p (hp | hp)
    · exact ite_eq_left (le_of_lt hp.2)
    · by_cases h : p.2 ≤ τ
      · exact ite_eq_left h
      · change (if p.2 ≤ τ then Φ p else ψ (G' p)) = Φ p
        rw [ite_eq_right h]
        exact (hG'loc p hp).2
  have hEq₃ : EqOn Φ' (ψ ∘ G') N₃ := fun p hp => ite_eq_right (not_le.mpr hp.2)
  have hpt : ∀ p : (ℝ × ℝ) × ℝ, p.1 = 0 → p = ((0, 0), τ + (p.2 - τ)) := fun p hp =>
    Prod.ext (hp.trans Prod.mk_zero_zero.symm) (by ring)
  have hKlow : ∀ p ∈ coreSegment τ₁, p.2 ≤ τ → p ∈ N₁ := by
    rintro p ⟨hp1, hp2, -⟩ h
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inl ⟨hcore ⟨hp1, hp2, h.le⟩, h⟩
    · refine Or.inr ?_
      rw [show p = ((0, 0), τ) from Prod.ext (hp1.trans Prod.mk_zero_zero.symm) h]
      exact mem_ball_self hρ'
  have hKhigh : ∀ p ∈ coreSegment τ₁, τ < p.2 →
      p ∈ N₃ ∧ ∃ r ∈ Icc s 1, s < r ∧ Φ' p = γ r := by
    rintro p ⟨hp1, hp2, hp3⟩ h
    obtain ⟨r, hr, hGr, hνr⟩ :=
      hG'core (p.2 - τ) (sub_nonneg.mpr h.le) (by rw [hτ₁def] at hp3; linarith only [hp3])
    have hGp : G' p = w r := by rw [hpt p hp1, hGr]
    have hrs : s < r := by
      rcases hr.1.eq_or_lt with hrs | hrs
      · exfalso
        rw [← hrs] at hνr
        have h0 : (p.2 - τ) / μ = 0 := by linarith only [hνr]
        rw [div_eq_zero_iff] at h0
        rcases h0 with h' | h'
        · exact (sub_pos.mpr h).ne' h'
        · exact hμ.ne' h'
      · exact hrs
    refine ⟨⟨?_, h⟩, r, hr, hrs, ?_⟩
    · change G' p ∈ V
      rw [hGp]
      exact hwV r hr
    · change (if p.2 ≤ τ then Φ p else ψ (G' p)) = γ r
      rw [ite_eq_right (not_le.mpr h), hGp, hψw r hr]
  have hKN : coreSegment τ₁ ⊆ N₁ ∪ N₃ := by
    intro p hp
    by_cases h : p.2 ≤ τ
    · exact Or.inl (hKlow p hp h)
    · exact Or.inr (hKhigh p hp (not_le.mp h)).1
  have hΦcont : ContinuousOn Φ N := hΦ.isPiecewiseAffineOn.continuousOn
  have hΞcont : ContinuousOn (ψ ∘ G') (G' ⁻¹' V) := hΞ.isPiecewiseAffineOn.continuousOn
  have hΦ'cont : ContinuousOn Φ' (N₁ ∪ N₃) := by
    refine continuousOn_of_forall_continuousAt fun p hp => ?_
    rcases hp with hp | hp
    · exact (hΦcont.continuousAt (hN.mem_nhds (hN₁N hp))).congr
        (Filter.eventuallyEq_of_mem (hN₁o.mem_nhds hp) fun q hq => (hEq₁ hq).symm)
    · exact (hΞcont.continuousAt (hN₂.mem_nhds (hN₃N₂ hp))).congr
        (Filter.eventuallyEq_of_mem (hN₃o.mem_nhds hp) fun q hq => (hEq₃ hq).symm)
  have hinj₁ : InjOn Φ' N₁ := (hΦ.bijOn.injOn.mono hN₁N).congr hEq₁.symm
  have hinj₃ : InjOn Φ' N₃ := (hΞ.bijOn.injOn.mono hN₃N₂).congr hEq₃.symm
  have hlowimg : ∀ p ∈ coreSegment τ₁, p.2 ≤ τ → Φ' p ∈ γ '' Icc 0 s := by
    intro p hp h
    rw [← hΦcore]
    exact ⟨p, ⟨hp.1, hp.2.1, h⟩, (ite_eq_left h).symm⟩
  have hinjK : InjOn Φ' (coreSegment τ₁) := by
    intro p hp q hq hpq
    by_cases hp2 : p.2 ≤ τ <;> by_cases hq2 : q.2 ≤ τ
    · exact hinj₁ (hKlow p hp hp2) (hKlow q hq hq2) hpq
    · exfalso
      obtain ⟨-, rq, hrq, hsrq, hrqeq⟩ := hKhigh q hq (not_le.mp hq2)
      obtain ⟨r₁, hr₁, hγr₁⟩ := hlowimg p hp hp2
      have := hγi ⟨hr₁.1, hr₁.2.trans hs1.le⟩ (hIcc rq hrq) (hγr₁.trans (hpq.trans hrqeq))
      linarith only [this, hr₁.2, hsrq]
    · exfalso
      obtain ⟨-, rp, hrp, hsrp, hrpeq⟩ := hKhigh p hp (not_le.mp hp2)
      obtain ⟨r₁, hr₁, hγr₁⟩ := hlowimg q hq hq2
      have := hγi ⟨hr₁.1, hr₁.2.trans hs1.le⟩ (hIcc rp hrp)
        (hγr₁.trans (hpq.symm.trans hrpeq))
      linarith only [this, hr₁.2, hsrp]
    · exact hinj₃ (hKhigh p hp (not_le.mp hp2)).1 (hKhigh q hq (not_le.mp hq2)).1 hpq
  obtain ⟨N'', hN''o, hKN'', hN''sub, hinjN''⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_isOpen_injOn_of_isCompact_of_locallyInjOn
      (hN₁o.union hN₃o) hΦ'cont (isCompact_coreSegment τ₁)
      hKN hinjK (fun p hp => by
        rcases hKN hp with h | h
        · exact ⟨N₁, hN₁o.mem_nhds h, hinj₁⟩
        · exact ⟨N₃, hN₃o.mem_nhds h, hinj₃⟩)
  have hsplit : N'' = (N'' ∩ N₁) ∪ (N'' ∩ N₃) := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hN''sub]
  obtain ⟨Ω'', hΩ''o, hΦ'PL⟩ := isPLHomeomorphOn_union_of_eqOn hΦ hΞ hΩ hΩ'
    (hN''o.inter hN₁o) (hN''o.inter hN₃o) (inter_subset_right.trans hN₁N)
    (inter_subset_right.trans hN₃N₂) (hEq₁.mono inter_subset_right)
    (hEq₃.mono inter_subset_right) (by rw [← hsplit]; exact hinjN'')
  rw [← hsplit] at hΦ'PL
  have hcase : ∀ p ∈ N'', (p.2 ≤ τ ∧ p ∈ N ∧ Φ' p = Φ p) ∨
      (τ < p.2 ∧ G' p ∈ V ∧ Φ' p = ψ (G' p)) := by
    intro p hp
    by_cases h : p.2 ≤ τ
    · refine Or.inl ⟨h, ?_, ite_eq_left h⟩
      rcases hN''sub hp with h1 | h1
      · exact hN₁N h1
      · exact absurd h1.2 (not_lt.mpr h)
    · refine Or.inr ⟨not_le.mp h, ?_, ite_eq_right h⟩
      rcases hN''sub hp with h1 | h1
      · rcases h1 with h1 | h1
        · exact absurd h1.2 (not_lt.mpr (not_le.mp h).le)
        · exact (hG'loc p h1).1
      · exact h1.1
  set δ₀ := μ * v' / 2 with hδ₀def
  have hδ₀ : 0 < δ₀ := half_pos hμv
  have hlamc : Continuous lam := continuousOn_univ.mp hlamPA.continuousOn
  obtain ⟨r₁, hr₁, hr₁lam⟩ : ∃ r₁ > 0, ∀ a : ℝ × ℝ, ‖a‖ < r₁ →
      μ * |lam a| < min (δ₀ / 4) (ρf / 4) := by
    have hm : 0 < min (δ₀ / 4) (ρf / 4) / μ :=
      div_pos (lt_min (div_pos hδ₀ (by norm_num)) (div_pos hρf (by norm_num))) hμ
    obtain ⟨r, hr, hball⟩ := Metric.continuous_iff.mp hlamc 0 _ hm
    refine ⟨r, hr, fun a ha => ?_⟩
    have h := hball a (by rw [dist_zero_right]; exact ha)
    rw [Real.dist_eq, hlam0, sub_zero, lt_div_iff₀ hμ] at h
    simpa only [mul_comm] using h
  set rT := min (min (δ₀ / 2) (ρf / 2)) r₁ with hrTdef
  have hrT : 0 < rT := lt_min (lt_min (half_pos hδ₀) (half_pos hρf)) hr₁
  have hrTδ : rT ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrTρ : rT ≤ ρf / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hTprop : ∀ p ∈ ball (((0 : ℝ), (0 : ℝ)), τ₁) rT, (G' p).2 = (p.2 - τ₁) / μ := by
    intro p hp
    have hd := mem_ball.mp hp
    rw [Prod.dist_eq] at hd
    have hp1 : ‖p.1‖ < rT := by
      have h := lt_of_le_of_lt (le_max_left _ _) hd
      rwa [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right] at h
    have hp2 : |p.2 - τ₁| < rT := by
      have h := lt_of_le_of_lt (le_max_right _ _) hd
      rwa [Real.dist_eq] at h
    have hcfp := hr₁lam p.1 (lt_of_lt_of_le hp1 (min_le_right _ _))
    have hcfabs : |cf p.1| = μ * |lam p.1| := by
      rw [hcfdef]
      simp only
      rw [abs_mul, abs_neg, abs_of_pos hμ]
    have hc1 : μ * |lam p.1| < δ₀ / 4 := lt_of_lt_of_le hcfp (min_le_left _ _)
    have hc2 : μ * |lam p.1| < ρf / 4 := lt_of_lt_of_le hcfp (min_le_right _ _)
    have hge : 2 * |cf p.1| ≤ p.2 - t₁ := by
      rw [hcfabs, ht₁def]
      have h3 := neg_abs_le (p.2 - τ₁)
      have h4 : τ₁ = τ + 2 * δ₀ := by rw [hτ₁def, hδ₀def]; ring
      linarith only [hc1, hp2, hrTδ, h3, h4, hδ₀def]
    have hSp : Sc p = (p.1, p.2 + cf p.1) := verticalClamp_of_ge hge
    have hSball : Sc p ∈ ball (((0 : ℝ), (0 : ℝ)), τ₁) ρf := by
      rw [hSp, mem_ball, Prod.dist_eq]
      apply max_lt
      · rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
        exact (hp1.trans_le hrTρ).trans (half_lt_self hρf)
      · rw [Real.dist_eq]
        calc |p.2 + cf p.1 - τ₁| = |(p.2 - τ₁) + cf p.1| := by ring_nf
          _ ≤ |p.2 - τ₁| + |cf p.1| := abs_add_le _ _
          _ < ρf := by rw [hcfabs]; linarith only [hp2, hrTρ, hc2, hρf]
    have hG'p : G' p = Wf (Sc p) := by
      simp only [hG'def, Function.comp_apply]
      exact (hWfG hSball).symm
    rw [hG'p, hflat (Sc p), hSp, Prod.snd_add]
    change lam p.1 + ((p.2 + -μ * lam p.1 - τ₁) / μ) = (p.2 - τ₁) / μ
    apply (eq_div_iff hμ.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hμ.ne']
    ring
  set Mset : Set ((ℝ × ℝ) × ℝ) := {p | (G' p).2 < 0 ∧ p.2 < τ₁ - rT / 2} with hMdef
  have hMo : IsOpen Mset := (isOpen_lt (continuous_snd.comp hG'c) continuous_const).inter
    (isOpen_lt continuous_snd continuous_const)
  set Nf := N'' ∩ (({p | p.2 < τ} ∪ Mset) ∪ ball (((0 : ℝ), (0 : ℝ)), τ₁) rT) with hNfdef
  have hNfo : IsOpen Nf := hN''o.inter
    (((isOpen_lt continuous_snd continuous_const).union hMo).union isOpen_ball)
  have hNfsub : Nf ⊆ N'' := inter_subset_left
  have hKNf : coreSegment τ₁ ⊆ Nf := by
    intro p hp
    refine ⟨hKN'' hp, ?_⟩
    obtain ⟨hp1, hp2, hp3⟩ := hp
    by_cases h1 : p.2 < τ
    · exact Or.inl (Or.inl h1)
    by_cases h2 : p.2 < τ₁ - rT / 2
    · refine Or.inl (Or.inr ⟨?_, h2⟩)
      obtain ⟨r, hr, hGr, hνr⟩ :=
        hG'core (p.2 - τ) (sub_nonneg.mpr (not_lt.mp h1))
          (by rw [hτ₁def] at hp3; linarith only [hp3])
      rw [hpt p hp1, hGr, hνr, hws]
      have h3 : p.2 - τ < μ * v' := by rw [hτ₁def] at h2; linarith only [h2, hrT]
      have h4 : (p.2 - τ) / μ < v' := by
        rw [div_lt_iff₀ hμ]
        simpa only [mul_comm] using h3
      linarith only [h4]
    · refine Or.inr ?_
      rw [show p = ((0, 0), p.2) from Prod.ext (hp1.trans Prod.mk_zero_zero.symm) rfl,
        mem_ball, dist_corePoint, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp3)]
      linarith only [h2, hrT]
  have hheight : ∀ p ∈ Nf, τ < p.2 →
      ((G' p).2 ≤ 0 ↔ p.2 ≤ τ₁) ∧ ((G' p).2 = 0 ↔ p.2 = τ₁) := by
    rintro p ⟨-, hp⟩ hpτ
    rcases hp with (hp | hp) | hp
    · exact absurd hp (not_lt.mpr hpτ.le)
    · have h3 : p.2 < τ₁ := hp.2.trans_le (sub_le_self τ₁ (half_pos hrT).le)
      exact ⟨iff_of_true hp.1.le h3.le, iff_of_false hp.1.ne h3.ne⟩
    · rw [hTprop p hp]
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hμ, zero_mul]
        exact sub_nonpos
      · rw [div_eq_zero_iff, sub_eq_zero]
        exact ⟨fun h => h.resolve_right hμ.ne', Or.inl⟩
  obtain ⟨O₃, hO₃, himg₃⟩ := hΦ'PL.exists_image_eq_inter hNfo
  rw [inter_eq_right.mpr hNfsub] at himg₃
  have hΦ'Nf := hΦ'PL.restrict_of_image_eq_inter hNfo hNfsub hO₃ (by rw [himg₃, inter_assoc])
  rw [inter_assoc] at hΦ'Nf
  refine ⟨Φ', Nf, Ω'' ∩ O₃, τ₁, hNfo, hΩ''o.inter hO₃, hΦ'Nf, hτ.trans hττ₁, hKNf, ?_, ?_, ?_,
    ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      by_cases h : p.2 ≤ τ
      · exact image_mono (Icc_subset_Icc le_rfl hs1.le) (hlowimg p hp h)
      · obtain ⟨-, r, hr, -, heq⟩ := hKhigh p hp (not_le.mp h)
        exact ⟨r, ⟨hs0.trans hr.1, hr.2⟩, heq.symm⟩
    · rintro _ ⟨r, hr, rfl⟩
      by_cases hrs : r ≤ s
      · have hmem : γ r ∈ Φ '' coreSegment τ := by
          rw [hΦcore]
          exact ⟨r, ⟨hr.1, hrs⟩, rfl⟩
        obtain ⟨p, hp, hpeq⟩ := hmem
        exact ⟨p, ⟨hp.1, hp.2.1, hp.2.2.trans hττ₁.le⟩, by rw [← hpeq]; exact ite_eq_left hp.2.2⟩
      · rw [not_le] at hrs
        have hrmem : r ∈ Icc s 1 := ⟨hrs.le, hr.2⟩
        have hv : 0 < (w r).2 - (w s).2 := sub_pos.mpr (hνmono hsmem hrmem hrs)
        have hvle : (w r).2 - (w s).2 ≤ v' := by
          have h1 := hνmono.monotoneOn hrmem h1mem hr.2
          rw [hv'def]
          linarith only [h1]
        obtain ⟨r', hr', hGr', hνr'⟩ :=
          hG'core (μ * ((w r).2 - (w s).2)) (mul_nonneg hμ.le hv.le)
            (mul_le_mul_of_nonneg_left hvle hμ.le)
        have hr'r : r' = r := by
          apply hνi hr' hrmem
          simp only
          rw [hνr', mul_div_cancel_left₀ _ hμ.ne']
          ring
        have hmem : ((0, 0), τ + μ * ((w r).2 - (w s).2)) ∈ coreSegment τ₁ :=
          ⟨rfl, add_nonneg hτ.le (mul_nonneg hμ.le hv.le), by
            rw [hτ₁def]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hvle hμ.le)⟩
        refine ⟨_, hmem, ?_⟩
        change (if τ + μ * ((w r).2 - (w s).2) ≤ τ then Φ _ else ψ (G' _)) = γ r
        rw [ite_eq_right (not_le.mpr (lt_add_of_pos_right τ (mul_pos hμ hv))),
          hGr', hr'r, hψw r hrmem]
  · intro p hp
    rcases hcase p (hNfsub hp) with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq, hZ p hpN]
      exact ⟨fun ⟨a, b⟩ => ⟨a, b, h.trans hττ₁.le⟩, fun ⟨a, b, _⟩ => ⟨a, b⟩⟩
    · rw [heq, hψZ _ hGV, ← hG'X p, (hheight p hp h).1]
      exact ⟨fun ⟨a, b⟩ => ⟨a, hτ.le.trans h.le, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
  · intro p hp
    rcases hcase p (hNfsub hp) with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq, hD p hpN]
      exact ⟨fun ⟨a, b⟩ => ⟨a, b, h.trans hττ₁.le⟩, fun ⟨a, b, _⟩ => ⟨a, b⟩⟩
    · rw [heq, hψD _ hGV, ← hG'L p, (hheight p hp h).1]
      exact ⟨fun ⟨a, b⟩ => ⟨a, hτ.le.trans h.le, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
  · intro p hp
    rcases hcase p (hNfsub hp) with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq, hW p hpN]
      exact ⟨fun a => ⟨a, h.trans hττ₁.le⟩, fun ⟨a, _⟩ => a⟩
    · rw [heq, hψW _ hGV, (hheight p hp h).1]
      exact ⟨fun b => ⟨hτ.le.trans h.le, b⟩, fun ⟨_, b⟩ => b⟩
  · intro p hp
    rcases hcase p (hNfsub hp) with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq, hBd p hpN]
      exact ⟨Or.inl, fun h' => h'.resolve_right (h.trans_lt hττ₁).ne⟩
    · rw [heq, hψBd _ hGV, (hheight p hp h).2]
      exact ⟨Or.inr, fun h' => h'.resolve_left (hτ.trans h).ne'⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end ArcStraighteningExtension

section ArcStraightening

open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem exists_arcStraightening {S Z D W Bd : Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγS : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ S) (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D)
    (hγ1 : γ 1 ∈ Bd)
    {ψ₀ : (ℝ × ℝ) × ℝ → A} {V₀ : Set ((ℝ × ℝ) × ℝ)} {Ω₀ : Set A} (hV₀ : IsOpen V₀)
    (hΩ₀ : IsOpen Ω₀) (hψ₀ : IsPLHomeomorphOn ψ₀ V₀ (S ∩ Ω₀))
    (h0V₀ : (0 : (ℝ × ℝ) × ℝ) ∈ V₀) (hψ₀0 : ψ₀ 0 = γ 0)
    (hψ₀Z : ∀ p ∈ V₀, ψ₀ p ∈ Z ↔ p ∈ crossPlanes ∧ 0 ≤ p.2)
    (hψ₀D : ∀ p ∈ V₀, ψ₀ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2)
    (hψ₀W : ∀ p ∈ V₀, ψ₀ p ∈ W ↔ 0 ≤ p.2) (hψ₀Bd : ∀ p ∈ V₀, ψ₀ p ∈ Bd ↔ p.2 = 0)
    {ψ₁ : (ℝ × ℝ) × ℝ → A} {V₁ : Set ((ℝ × ℝ) × ℝ)} {Ω₁ : Set A} (hV₁ : IsOpen V₁)
    (hΩ₁ : IsOpen Ω₁) (hψ₁ : IsPLHomeomorphOn ψ₁ V₁ (S ∩ Ω₁)) (hγ1Ω₁ : γ 1 ∈ Ω₁)
    (hψ₁Z : ∀ p ∈ V₁, ψ₁ p ∈ Z ↔ p ∈ crossPlanes ∧ p.2 ≤ 0)
    (hψ₁D : ∀ p ∈ V₁, ψ₁ p ∈ D ↔ p.1 = 0 ∧ p.2 ≤ 0)
    (hψ₁W : ∀ p ∈ V₁, ψ₁ p ∈ W ↔ p.2 ≤ 0) (hψ₁Bd : ∀ p ∈ V₁, ψ₁ p ∈ Bd ↔ p.2 = 0)
    (hint : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ (ψ : (ℝ × ℝ) × ℝ → A) (V : Set ((ℝ × ℝ) × ℝ))
      (Ω : Set A), IsOpen V ∧ IsOpen Ω ∧ IsPLHomeomorphOn ψ V (S ∩ Ω) ∧ γ r ∈ Ω ∧
        (∀ p ∈ V, ψ p ∈ Z ↔ p ∈ crossPlanes) ∧ (∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0) ∧
        (∀ p ∈ V, ψ p ∈ W) ∧ ∀ p ∈ V, ψ p ∉ Bd) :
    ∃ (Φ : (ℝ × ℝ) × ℝ → A) (N : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A) (τ : ℝ),
      IsOpen N ∧ IsOpen Ω ∧ IsPLHomeomorphOn Φ N (S ∩ Ω) ∧ 0 < τ ∧ coreSegment τ ⊆ N ∧
      Φ '' coreSegment τ = γ '' Icc 0 1 ∧
      (∀ p ∈ N, Φ p ∈ Z ↔ p ∈ crossPlanes ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
      (∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
      (∀ p ∈ N, Φ p ∈ W ↔ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
      (∀ p ∈ N, Φ p ∈ Bd ↔ p.2 = 0 ∨ p.2 = τ) := by
  classical
  obtain ⟨s₀, τ₀, hs₀, hs₀1, hτ₀, hcore₀, hcoreimg₀, htip₀⟩ :=
    exists_arcStraightening_base hγc hγi hγS hγD hΩ₀ hψ₀ h0V₀ hψ₀0 hψ₀D
  have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨u₁, hu₁, hu₁eq⟩ := continuousOn_iff'.mp hγc Ω₁ hΩ₁
  have h1u₁ : (1 : ℝ) ∈ u₁ := by
    have h : (1 : ℝ) ∈ γ ⁻¹' Ω₁ ∩ Icc 0 1 := ⟨hγ1Ω₁, hmem1⟩
    rw [hu₁eq] at h
    exact h.1
  obtain ⟨δ₁, hδ₁, hδ₁u⟩ := Metric.isOpen_iff.mp hu₁ 1 h1u₁
  set sb := max s₀ (1 - δ₁ / 2) with hsbdef
  have hsb1 : sb < 1 := max_lt hs₀1 (by linarith)
  have hs₀sb : s₀ ≤ sb := le_max_left _ _
  have hcov₁ : γ '' Icc sb 1 ⊆ S ∩ Ω₁ := by
    rintro _ ⟨r, hr, rfl⟩
    have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hs₀.le.trans (hs₀sb.trans hr.1), hr.2⟩
    refine ⟨hγS r hr01, ?_⟩
    have hsbr : 1 - δ₁ / 2 ≤ r := (le_max_right _ _).trans hr.1
    have hru : r ∈ u₁ := hδ₁u (by
      rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
      linarith)
    have h : r ∈ u₁ ∩ Icc 0 1 := ⟨hru, hr01⟩
    rw [← hu₁eq] at h
    exact h.1
  have hint' : ∀ r : Icc s₀ sb, ∃ (ψ : (ℝ × ℝ) × ℝ → A) (V : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A),
      IsOpen V ∧ IsOpen Ω ∧ IsPLHomeomorphOn ψ V (S ∩ Ω) ∧ γ r ∈ Ω ∧
        (∀ p ∈ V, ψ p ∈ Z ↔ p ∈ crossPlanes) ∧ (∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0) ∧
        (∀ p ∈ V, ψ p ∈ W) ∧ ∀ p ∈ V, ψ p ∉ Bd := fun r =>
    hint r ⟨hs₀.trans_le r.2.1, r.2.2.trans_lt hsb1⟩
  choose ψf Vf Ωf hVf hΩf hψf hγf hZf hDf hWf hBdf using hint'
  have hU : ∀ r : Icc s₀ sb, ∃ U : Set ℝ, IsOpen U ∧ γ ⁻¹' Ωf r ∩ Icc 0 1 = U ∩ Icc 0 1 :=
    fun r => continuousOn_iff'.mp hγc (Ωf r) (hΩf r)
  choose U hUo hUeq using hU
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := s₀) (b := sb))
    hUo (fun x hx => by
      refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hs₀.le.trans hx.1, hx.2.trans hsb1.le⟩
      have h : x ∈ γ ⁻¹' Ωf ⟨x, hx⟩ ∩ Icc 0 1 := ⟨hγf ⟨x, hx⟩, hx01⟩
      rw [hUeq] at h
      exact h.1)
  have hchain : ∀ n : ℕ, ∃ (Φ : (ℝ × ℝ) × ℝ → A) (N : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A)
      (τ : ℝ), IsOpen N ∧ IsOpen Ω ∧ IsPLHomeomorphOn Φ N (S ∩ Ω) ∧ 0 < τ ∧
        coreSegment τ ⊆ N ∧ Φ '' coreSegment τ = γ '' Icc 0 (min (s₀ + n * (δ / 2)) sb) ∧
        Φ ((0, 0), τ) = γ (min (s₀ + n * (δ / 2)) sb) ∧
        (∀ p ∈ N, Φ p ∈ Z ↔ p ∈ crossPlanes ∧ 0 ≤ p.2) ∧
        (∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2) ∧
        (∀ p ∈ N, Φ p ∈ W ↔ 0 ≤ p.2) ∧ ∀ p ∈ N, Φ p ∈ Bd ↔ p.2 = 0 := by
    intro n
    induction n with
    | zero =>
      have h0 : min (s₀ + ((0 : ℕ) : ℝ) * (δ / 2)) sb = s₀ := by
        rw [Nat.cast_zero, zero_mul, add_zero, min_eq_left hs₀sb]
      rw [h0]
      exact ⟨ψ₀, V₀, Ω₀, τ₀, hV₀, hΩ₀, hψ₀, hτ₀, hcore₀, hcoreimg₀, htip₀, hψ₀Z, hψ₀D,
        hψ₀W, hψ₀Bd⟩
    | succ n ih =>
      obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, htip, hZ, hD, hW, hBd⟩ := ih
      set a := s₀ + (n : ℝ) * (δ / 2) with hadef
      have ha' : s₀ + ((n + 1 : ℕ) : ℝ) * (δ / 2) = a + δ / 2 := by
        rw [hadef]
        push_cast
        ring
      rw [ha']
      set s := min a sb with hsdef
      set s' := min (a + δ / 2) sb with hs'def
      have hs₀a : s₀ ≤ a := by
        rw [hadef]
        have : (0 : ℝ) ≤ n * (δ / 2) := by positivity
        linarith
      have hss' : s ≤ s' := min_le_min_right _ (by linarith)
      rcases hss'.lt_or_eq with hlt | heq
      · have hsmem : s ∈ Icc s₀ sb := ⟨le_min hs₀a hs₀sb, min_le_right _ _⟩
        obtain ⟨r, hr⟩ := hleb s hsmem
        have hdiff : s' - s ≤ δ / 2 := by
          rcases le_total a sb with h | h
          · rw [hsdef, min_eq_left h]
            linarith [min_le_left (a + δ / 2) sb]
          · rw [hsdef, min_eq_right h]
            linarith [min_le_right (a + δ / 2) sb]
        have hs'1 : s' ≤ 1 := (min_le_right _ _).trans hsb1.le
        have hs0 : 0 ≤ s := hs₀.le.trans hsmem.1
        have hcov : γ '' Icc s s' ⊆ S ∩ Ωf r := by
          rintro _ ⟨r', hr', rfl⟩
          have hr'01 : r' ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hr'.1, hr'.2.trans hs'1⟩
          refine ⟨hγS r' hr'01, ?_⟩
          have hr'U : r' ∈ U r := hr (by
            rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr'.1])]
            linarith [hr'.2])
          have h : r' ∈ U r ∩ Icc 0 1 := ⟨hr'U, hr'01⟩
          rw [← hUeq] at h
          exact h.1
        obtain ⟨Φ', N', Ω', τ', hN', hΩ', hΦ', hττ', hcore', hcoreimg', htip', hZ', hD', hW',
          hBd', -⟩ := exists_arcStraightening_step hγc hγi hγD hN hΩ hΦ hτ hs0 hcore hcoreimg
            htip hZ hD hW hBd (hVf r) (hΩf r) (hψf r) (hZf r) (hDf r) (hWf r) (hBdf r) hlt hs'1
            hcov
        exact ⟨Φ', N', Ω', τ', hN', hΩ', hΦ', hτ.trans hττ', hcore', hcoreimg', htip', hZ',
          hD', hW', hBd'⟩
      · rw [← heq]
        exact ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, htip, hZ, hD, hW, hBd⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((sb - s₀) / (δ / 2))
  obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, htip, hZ, hD, hW, hBd⟩ := hchain n
  have hmin : min (s₀ + n * (δ / 2)) sb = sb := by
    apply min_eq_right
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  rw [hmin] at hcoreimg htip
  exact exists_arcStraightening_extension hγc hγi hγD hγ1 hN hΩ hΦ hτ (hs₀.le.trans hs₀sb) hsb1
    hcore hcoreimg htip hZ hD hW hBd hV₁ hΩ₁ hψ₁ hψ₁Z hψ₁D hψ₁W hψ₁Bd hcov₁

end DifferentialGeometry.Topology.PiecewiseLinear

end ArcStraightening

section BoundaryBranchArc

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

namespace NormalSingularSetTriangulation

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM : Set M}

theorem mem_boundaryComplex_space_iff_degree {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hG : IsCombinatorialManifoldWithBoundary 1 G) {x : E} :
    x ∈ (boundaryComplex 1 G).space ↔ ∃ hx : {x} ∈ G.faces,
      ((SimplicialComplex.edgeGraph G).neighborSet (⟨x, hx⟩ : G.vertices)).ncard = 1 := by
  classical
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := (boundaryComplex 1 G).mem_space_iff.mp hx
    have hs' := hs
    obtain ⟨hsG, t, ht, hst, htc, -⟩ := hs'
    have hsc : s.card = 1 := by
      have hpos := Finset.card_pos.mpr (G.nonempty_of_mem_faces hsG)
      have hle := Finset.card_le_card hst
      omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hsc
    have hxv : x = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using hxs
    subst hxv
    refine ⟨hsG, ?_⟩
    apply (mem_boundaryComplex_vertices_iff_edgeGraph_neighborSet_ncard_eq_one G hG
      ⟨x, hsG⟩).mp
    rw [Geometry.SimplicialComplex.mem_vertices]
    convert hs
  · rintro ⟨hx, hdeg⟩
    have hv := (mem_boundaryComplex_vertices_iff_edgeGraph_neighborSet_ncard_eq_one G hG
      ⟨x, hx⟩).mpr hdeg
    rw [Geometry.SimplicialComplex.mem_vertices] at hv
    have hv' : {x} ∈ (boundaryComplex 1 G).faces := by convert hv
    exact (boundaryComplex 1 G).vertices_subset_space hv'

open Classical in
theorem map_mem_boundary_iff_mem_boundaryComplex (T : NormalSingularSetTriangulation D BdM)
    (c : T.Branch) {x : EuclideanSpace ℝ (Fin T.piece.ambientDim)}
    (hx : x ∈ (T.branchComplex c).space) :
    T.piece.piece.map x ∈ BdM ↔ x ∈ (boundaryComplex 1 (T.branchComplex c)).space := by
  let _ : Finite T.complex.faces := T.finite_faces.to_subtype
  let _ : Finite (T.branchComplex c).faces := (T.branchComplex_faces_finite c).to_subtype
  have hxT : x ∈ T.complex.space := T.branchComplex_space_subset c hx
  have hxP : x ∈ T.piece.piece.complex.space := T.branchComplex_space_subset_piece c hx
  have hTbd : T.piece.piece.map x ∈ BdM ↔ x ∈ (boundaryComplex 1 T.complex).space := by
    constructor
    · intro hB
      have hmem : T.piece.piece.map x ∈ doublePointSet D D.domain ∩ BdM :=
        ⟨T.map_space ▸ ⟨x, hxT, rfl⟩, hB⟩
      rw [← T.map_boundary] at hmem
      obtain ⟨x', hx', hxx'⟩ := hmem
      have hx'P : x' ∈ T.piece.piece.complex.space :=
        space_mono_of_faces_subset T.faces_subset (boundaryComplex_space_subset 1 _ hx')
      rwa [T.piece.piece.bijOn.injOn hx'P hxP hxx'] at hx'
    · intro hbd
      have hmem : T.piece.piece.map x ∈
          T.piece.piece.map '' (boundaryComplex 1 T.complex).space := ⟨x, hbd, rfl⟩
      rw [T.map_boundary] at hmem
      exact hmem.2
  rw [hTbd, mem_boundaryComplex_space_iff_degree T.complex T.isManifoldWithBoundary,
    mem_boundaryComplex_space_iff_degree (T.branchComplex c)
      (T.branchComplex_isManifoldWithBoundary c)]
  constructor
  · rintro ⟨hxv, hdeg⟩
    have hxG : {x} ∈ (T.branchComplex c).faces :=
      (SimplicialComplex.singleton_mem_subcomplex_iff_mem_space (K := T.complex)
        (L := T.branchComplex c) (T.branchComplex_faces_subset c) hxv).mpr hx
    refine ⟨hxG, ?_⟩
    obtain ⟨w, hwc, hwx⟩ : x ∈ T.branchVertices c := hxG.2 (by simp)
    have hbv : T.branchVertex c ⟨w, hwc⟩ = ⟨x, hxG⟩ := Subtype.ext hwx
    rw [← hbv, T.branchEdgeGraph_neighborSet_ncard c ⟨w, hwc⟩]
    have hw : (⟨x, hxv⟩ : T.complex.vertices) = w := Subtype.ext hwx.symm
    change ((SimplicialComplex.edgeGraph T.complex).neighborSet w).ncard = 1
    rw [← hw]
    exact hdeg
  · rintro ⟨hxG, hdeg⟩
    have hxv : {x} ∈ T.complex.faces := T.branchComplex_faces_subset c hxG
    refine ⟨hxv, ?_⟩
    obtain ⟨w, hwc, hwx⟩ : x ∈ T.branchVertices c := hxG.2 (by simp)
    have hbv : T.branchVertex c ⟨w, hwc⟩ = ⟨x, hxG⟩ := Subtype.ext hwx
    rw [← hbv, T.branchEdgeGraph_neighborSet_ncard c ⟨w, hwc⟩] at hdeg
    have hw : (⟨x, hxv⟩ : T.complex.vertices) = w := Subtype.ext hwx.symm
    change ((SimplicialComplex.edgeGraph T.complex).neighborSet w).ncard = 1 at hdeg
    rw [← hw] at hdeg
    exact hdeg

theorem stdSimplexBoundary_one_eq :
    stdSimplexBoundary 1 = {(![1, 0] : Fin 2 → ℝ), ![0, 1]} := by
  ext x
  constructor
  · rintro ⟨hx, i, hi⟩
    have hsum : x 0 + x 1 = 1 := by
      have := hx.2
      rwa [Fin.sum_univ_two] at this
    fin_cases i
    · right
      ext j
      fin_cases j <;> simp <;> simp at hi <;> linarith
    · left
      ext j
      fin_cases j <;> simp <;> simp at hi <;> linarith
  · rintro (rfl | rfl)
    · refine ⟨⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩, 1, by simp⟩
      fin_cases i <;> simp
    · refine ⟨⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩, 0, by simp⟩
      fin_cases i <;> simp

theorem image_Icc_stdSimplex_two :
    (fun t : ℝ => (![1 - t, t] : Fin 2 → ℝ)) '' Icc 0 1 = Convexity.StdSimplex.coordinateSet ℝ (Fin 2) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linarith [ht.2]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ht.1
  · intro hx
    have hsum : x 0 + x 1 = 1 := by
      have := hx.2
      rwa [Fin.sum_univ_two] at this
    refine ⟨x 1, ⟨hx.1 1, by linarith [hx.1 0]⟩, ?_⟩
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linarith
    · rfl

open Classical in
theorem exists_arc_of_isBoundaryBranch (T : NormalSingularSetTriangulation D BdM) {c : T.Branch}
    (hc : T.IsBoundaryBranch c) :
    ∃ γ : ℝ → M, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = T.branchCarrier c ∧ γ 0 ∈ BdM ∧ γ 1 ∈ BdM ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, γ r ∉ BdM := by
  let _ : Finite (T.branchComplex c).faces := (T.branchComplex_faces_finite c).to_subtype
  obtain ⟨g, hg⟩ := T.branchComplex_isPLBall hc
  obtain ⟨γ₀, hγ₀, hγ₀bd⟩ :=
    IsPLHomeomorphOn.exists_parametrization_Icc_boundaryComplex
      (isPLBall_stdSimplex 1) (T.branchComplex c) hg
  have hγ₀mem : ∀ t ∈ Icc (0 : ℝ) 1,
      γ₀ t ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 2) :=
    fun t ht => hγ₀.1.mapsTo ht
  have hgmem : ∀ t ∈ Icc (0 : ℝ) 1, g (γ₀ t) ∈ (T.branchComplex c).space :=
    fun t ht => hg.1.mapsTo (hγ₀mem t ht)
  have hsub : (T.branchComplex c).space ⊆ T.piece.piece.complex.space :=
    T.branchComplex_space_subset_piece c
  have hbc : (@boundaryComplex (EuclideanSpace ℝ (Fin T.piece.ambientDim)) _ _
      (Classical.decEq _) 1 (T.branchComplex c)).space =
      (boundaryComplex 1 (T.branchComplex c)).space :=
    congrArg Geometry.SimplicialComplex.space
      (boundaryComplex_congr_decidableEq _ _ 1 _)
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      g (γ₀ t) ∈ (boundaryComplex 1 (T.branchComplex c)).space ↔
        t = 0 ∨ t = 1 := by
    intro t ht
    rw [← hbc]
    exact hγ₀bd t ht
  let γ : ℝ → M := fun t => T.piece.piece.map (g (γ₀ t))
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact T.piece.piece.continuousOn.comp
      (hg.2.1.continuousOn.comp hγ₀.2.1.continuousOn
        (fun t ht => hγ₀mem t ht))
      (fun t ht => hsub (hgmem t ht))
  · intro s hs t ht hst
    apply hγ₀.1.injOn hs ht
    apply hg.1.injOn (hγ₀mem s hs) (hγ₀mem t ht)
    exact T.piece.piece.bijOn.injOn (hsub (hgmem s hs)) (hsub (hgmem t ht)) hst
  · change (T.piece.piece.map ∘ g ∘ γ₀) '' Icc 0 1 =
      T.piece.piece.map '' (T.branchComplex c).space
    rw [image_comp, image_comp, hγ₀.1.image_eq, hg.1.image_eq]
  · have hmem : g (γ₀ 0) ∈ (T.branchComplex c).space := hgmem 0 (by norm_num)
    exact (T.map_mem_boundary_iff_mem_boundaryComplex c hmem).mpr
      ((hbd 0 (by norm_num)).mpr (Or.inl rfl))
  · have hmem : g (γ₀ 1) ∈ (T.branchComplex c).space := hgmem 1 (by norm_num)
    exact (T.map_mem_boundary_iff_mem_boundaryComplex c hmem).mpr
      ((hbd 1 (by norm_num)).mpr (Or.inr rfl))
  · intro r hr hB
    have hmem : g (γ₀ r) ∈ (T.branchComplex c).space :=
      hgmem r ⟨hr.1.le, hr.2.le⟩
    have hbdmt := (T.map_mem_boundary_iff_mem_boundaryComplex c hmem).mp hB
    rcases (hbd r ⟨hr.1.le, hr.2.le⟩).mp hbdmt with h | h
    · exact hr.1.ne' h
    · exact hr.2.ne h

end NormalSingularSetTriangulation

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryBranchArc

section BoundaryBranchTube

open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem nonempty_plSeamTubeChart_of_isPLHomeomorphOn (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {g : (ℝ × ℝ) × ℝ → E} {N' : Set ((ℝ × ℝ) × ℝ)} {Ω : Set E}
      {chart : (ℝ × ℝ) × ℝ → L.space}, IsOpen N' → IsOpen Ω →
        IsPLHomeomorphOn g N' (L.space ∩ Ω) → spliceCylinder ⊆ N' →
          (∀ p ∈ spliceCylinder, (chart p : E) = g p) →
            Nonempty (PLSeamTubeChart L.space chart) := by
  let _ := combinatorialChartedSpace L hL
  intro g N' Ω chart hN' hΩ hg hcyl hchart
  obtain ⟨K, hKfin, hKspace⟩ := isHPolytope_spliceCylinder.isPolyhedron.exists_simplicialComplex
  have hcylpoly : IsPolyhedron spliceCylinder := isHPolytope_spliceCylinder.isPolyhedron
  have hinj : InjOn chart spliceCylinder := fun p hp q hq hpq =>
    hg.bijOn.injOn (hcyl hp) (hcyl hq) (by
      rw [← hchart p hp, ← hchart q hq, hpq])
  have hcont : ContinuousOn chart spliceCylinder := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (hg.isPiecewiseAffineOn.continuousOn.mono hcyl).congr fun p hp => hchart p hp
  refine ⟨⟨⟨K, hKfin, chart, hKspace ▸ hinj.bijOn_image, hKspace ▸ hcont, ?_, ?_⟩,
    hKspace, rfl⟩⟩
  · intro e he
    obtain ⟨q, hq, rfl⟩ := mem_combinatorialChartedSpace_atlas L hL he
    have hpa := isPiecewiseAffineOn_vertexChart L hq (hL.isPLSphere_link hq)
    have hcomp := (hpa.comp hg.isPiecewiseAffineOn).inter_of_isPolyhedron hcylpoly
    rw [hKspace]
    have hseteq : (N' ∩ g ⁻¹' (Subtype.val '' (vertexChart L hq (hL.isPLSphere_link hq)).source))
        ∩ spliceCylinder =
        spliceCylinder ∩ chart ⁻¹' (vertexChart L hq (hL.isPLSphere_link hq)).source := by
      ext p
      constructor
      · rintro ⟨⟨-, hp⟩, hpc⟩
        refine ⟨hpc, ?_⟩
        obtain ⟨w, hw, hwp⟩ := hp
        have hcp : chart p = w := Subtype.ext ((hchart p hpc).trans hwp.symm)
        change chart p ∈ (vertexChart L hq (hL.isPLSphere_link hq)).source
        rw [hcp]
        exact hw
      · rintro ⟨hpc, hp⟩
        exact ⟨⟨hcyl hpc, chart p, hp, hchart p hpc⟩, hpc⟩
    rw [hseteq] at hcomp
    refine hcomp.congr fun p hp => ?_
    have hgp : g p ∈ L.space := (hg.bijOn.mapsTo (hcyl hp.1)).1
    change (vertexChart L hq (hL.isPLSphere_link hq)) (chart p) =
      (if h : g p ∈ L.space then (vertexChart L hq (hL.isPLSphere_link hq)) ⟨g p, h⟩ else 0)
    rw [dite_eq_left hgp]
    congr 1
    exact Subtype.ext (hchart p hp.1)
  · intro e he
    obtain ⟨q, hq, rfl⟩ := mem_combinatorialChartedSpace_atlas L hL he
    set ev := vertexChart L hq (hL.isPLSphere_link hq) with hev
    rw [hKspace]
    have hsymm := isPiecewiseAffineOn_vertexChart_symm L hq (hL.isPLSphere_link hq)
    have hcomp := (hg.isPiecewiseAffineOn_invFunOn.comp hsymm).inter_preimage_of_isPolyhedron
      hcylpoly
    have hseteq : (ev.target ∩ (fun y => (ev.symm y : E)) ⁻¹' (L.space ∩ Ω)) ∩
        (Function.invFunOn g N' ∘ fun y => (ev.symm y : E)) ⁻¹' spliceCylinder =
        ev.target ∩ ev.symm ⁻¹' (chart '' spliceCylinder) := by
      ext y
      constructor
      · rintro ⟨⟨hy, hyΩ⟩, hyc⟩
        refine ⟨hy, _, hyc, ?_⟩
        apply Subtype.ext
        rw [hchart _ hyc]
        exact hg.bijOn.invOn_invFunOn.2 hyΩ
      · rintro ⟨hy, p, hpc, hpy⟩
        have hval : (ev.symm y : E) = g p := by rw [← hpy, hchart p hpc]
        have hmem : (ev.symm y : E) ∈ L.space ∩ Ω := by
          rw [hval]
          exact hg.bijOn.mapsTo (hcyl hpc)
        refine ⟨⟨hy, hmem⟩, ?_⟩
        change Function.invFunOn g N' (ev.symm y : E) ∈ spliceCylinder
        rw [hval, hg.bijOn.injOn.leftInvOn_invFunOn (hcyl hpc)]
        exact hpc
    rw [hseteq] at hcomp
    refine hcomp.congr fun y hy => ?_
    obtain ⟨p, hpc, hpy⟩ := hy.2
    have hval : (ev.symm y : E) = g p := by rw [← hpy, hchart p hpc]
    change Function.invFunOn chart spliceCylinder (ev.symm y) =
      Function.invFunOn g N' (ev.symm y : E)
    rw [hval, hg.bijOn.injOn.leftInvOn_invFunOn (hcyl hpc), ← hpy]
    exact hinj.leftInvOn_invFunOn hpc

theorem norm_fst_le_one_of_mem_spliceCylinder {p : (ℝ × ℝ) × ℝ} (hp : p ∈ spliceCylinder) :
    ‖p.1‖ ≤ 1 := by
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, -⟩ := hp
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨h1, h2⟩) (abs_le.mpr ⟨h3, h4⟩)

open Classical in
theorem exists_plSeamTube_of_straightening (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {D : SingularTwoCell L.space} {BdM B W : Set L.space} (hD : NormalSingularCellData D BdM B)
      (c : hD.singularSet.Branch) {Φ : (ℝ × ℝ) × ℝ → E} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set E}
      {τ : ℝ}, IsOpen N → IsOpen Ω → IsPLHomeomorphOn Φ N (L.space ∩ Ω) → 0 < τ →
        coreSegment τ ⊆ N → Φ '' coreSegment τ = Subtype.val '' hD.singularSet.branchCarrier c →
        (∀ p ∈ N, Φ p ∈ Subtype.val '' (D '' D.domain) ↔
          p ∈ crossPlanes ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) →
        (∀ p ∈ N, Φ p ∈ Subtype.val '' doublePointSet D D.domain ↔
          p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) →
        (∀ p ∈ N, Φ p ∈ Subtype.val '' W ↔ 0 ≤ p.2 ∧ p.2 ≤ τ) →
        (∀ p ∈ N, Φ p ∈ Subtype.val '' BdM ↔ p.2 = 0 ∨ p.2 = τ) →
        (∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z) →
        ∃ (U : Set L.space) (T : CrossSeamTubeData hD c U),
          Nonempty (PLSeamTubeChart L.space T.chart) ∧ T.chart '' spliceCylinder ⊆ W ∧
            T.chart '' spliceCylinder ∩ BdM = T.chart '' spliceEndDisks ∧
              ∀ z ∈ T.chart '' spliceEndDisks, B ∈ 𝓝[BdM] z := by
  let _ := combinatorialChartedSpace L hL
  intro D BdM B W hD c Φ N Ω τ hN hΩ hΦ hτ hcore hcoreimg hZ hDP hW hBd hbuf
  have hΦS : ∀ p ∈ N, Φ p ∈ L.space := fun p hp => (hΦ.bijOn.mapsTo hp).1
  have hΦcont : ContinuousOn Φ N := hΦ.isPiecewiseAffineOn.continuousOn
  have hend : ∀ q ∈ coreSegment τ, q.2 = 0 ∨ q.2 = τ → ∃ δ > 0, ∃ u : Set L.space,
      IsOpen u ∧ u ∩ BdM ⊆ B ∧ ∀ p ∈ ball q δ, p ∈ N ∧ Φ p ∈ Subtype.val '' u := by
    intro q hq hq2
    have hqN := hcore hq
    set m : L.space := ⟨Φ q, hΦS q hqN⟩ with hmdef
    have hmBd : m ∈ BdM := by
      obtain ⟨w, hw, hwq⟩ := (hBd q hqN).mpr hq2
      rwa [show m = w from Subtype.ext hwq.symm]
    have hmDP : m ∈ doublePointSet D D.domain := by
      obtain ⟨w, hw, hwq⟩ := (hDP q hqN).mpr ⟨hq.1, hq.2.1, hq.2.2⟩
      rwa [show m = w from Subtype.ext hwq.symm]
    have hmrange : m ∈ Set.range D.boundary := by
      rw [← hD.image_inter_boundary]
      obtain ⟨x, hx, -, -, -, hxm, -⟩ := hmDP
      exact ⟨⟨x, hx, hxm⟩, hmBd⟩
    obtain ⟨u, hu, hmu, huB⟩ := mem_nhdsWithin.mp (hbuf m hmrange)
    obtain ⟨Ωu, hΩu, hΩueq⟩ := isOpen_induced_iff.mp hu
    have hq' : Φ q ∈ Ωu := by
      have : m ∈ Subtype.val ⁻¹' Ωu := by rw [hΩueq]; exact hmu
      exact this
    have hpre : N ∩ Φ ⁻¹' Ωu ∈ 𝓝 q :=
      Filter.inter_mem (hN.mem_nhds hqN) ((hΦcont.continuousAt (hN.mem_nhds hqN)).preimage_mem_nhds
        (hΩu.mem_nhds hq'))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨δ, hδ, u, hu, huB, fun p hp => ⟨(hball hp).1, ?_⟩⟩
    refine ⟨⟨Φ p, hΦS p (hball hp).1⟩, ?_, rfl⟩
    have : (⟨Φ p, hΦS p (hball hp).1⟩ : L.space) ∈ Subtype.val ⁻¹' Ωu := (hball hp).2
    rwa [hΩueq] at this
  obtain ⟨δ₀, hδ₀, u₀, hu₀, hu₀B, hball₀⟩ :=
    hend ((0, 0), 0) ⟨rfl, le_rfl, hτ.le⟩ (Or.inl rfl)
  obtain ⟨δ₁, hδ₁, u₁, hu₁, hu₁B, hball₁⟩ :=
    hend ((0, 0), τ) ⟨rfl, hτ.le, le_rfl⟩ (Or.inr rfl)
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_coreSegment τ).exists_thickening_subset_open hN hcore
  set ε := min δ (min δ₀ δ₁) / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεδ : ε < δ := by
    have := min_le_left δ (min δ₀ δ₁)
    rw [hεdef]
    linarith
  have hεδ₀ : ε < δ₀ := by
    have := (min_le_right δ (min δ₀ δ₁)).trans (min_le_left δ₀ δ₁)
    rw [hεdef]
    linarith
  have hεδ₁ : ε < δ₁ := by
    have := (min_le_right δ (min δ₀ δ₁)).trans (min_le_right δ₀ δ₁)
    rw [hεdef]
    linarith
  set sc : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) × ℝ :=
    (LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) ε hε.ne').prodCongr
      (LinearEquiv.smulOfNeZero ℝ ℝ τ hτ.ne') with hscdef
  have hscapp : ∀ p : (ℝ × ℝ) × ℝ, sc p = (ε • p.1, τ * p.2) := fun p => by
    rw [hscdef, LinearEquiv.prodCongr_apply, LinearEquiv.smulOfNeZero_apply,
      LinearEquiv.smulOfNeZero_apply, smul_eq_mul]
  have hsccont : Continuous (fun p => sc p) := sc.toContinuousLinearEquiv.continuous
  set N' := (fun p => sc p) ⁻¹' N with hN'def
  have hN' : IsOpen N' := hN.preimage hsccont
  have hscN : (fun p => sc p) '' N' = N := image_preimage_eq N sc.surjective
  have hg : IsPLHomeomorphOn (Φ ∘ fun p => sc p) N' (L.space ∩ Ω) := by
    have h := (isPLHomeomorphOn_linearEquiv_image sc hN').2
    rw [hscN] at h
    exact h.trans hΦ
  have hdist : ∀ p ∈ spliceCylinder, sc p ∈ ball (((0 : ℝ), (0 : ℝ)), τ * p.2) δ ∧
      ‖(sc p).1‖ ≤ ε := by
    intro p hp
    have hn := norm_fst_le_one_of_mem_spliceCylinder hp
    have h1 : ‖(sc p).1‖ ≤ ε := by
      rw [hscapp, norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith [norm_nonneg p.1]
    refine ⟨?_, h1⟩
    rw [mem_ball, Prod.dist_eq, hscapp]
    apply max_lt
    · rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
      rw [hscapp] at h1
      linarith
    · rw [dist_self]
      exact hδ
  have hcyl : ∀ p ∈ spliceCylinder, sc p ∈ N ∧ 0 ≤ (sc p).2 ∧ (sc p).2 ≤ τ := by
    intro p hp
    have h2 : 0 ≤ p.2 ∧ p.2 ≤ 1 := hp.2
    have hcoreq : (((0 : ℝ), (0 : ℝ)), τ * p.2) ∈ coreSegment τ :=
      ⟨rfl, mul_nonneg hτ.le h2.1, by nlinarith⟩
    refine ⟨hthick (mem_thickening_iff.mpr ⟨_, hcoreq, (hdist p hp).1⟩), ?_, ?_⟩
    · rw [hscapp]
      exact mul_nonneg hτ.le h2.1
    · rw [hscapp]
      nlinarith
  have hcylN' : spliceCylinder ⊆ N' := fun p hp => (hcyl p hp).1
  set m₀ : L.space := ⟨Φ ((0, 0), 0), hΦS _ (hcore ⟨rfl, le_rfl, hτ.le⟩)⟩
  set chart : (ℝ × ℝ) × ℝ → L.space := fun p =>
    if h : Φ (sc p) ∈ L.space then ⟨Φ (sc p), h⟩ else m₀ with hchartdef
  have hchart : ∀ p ∈ spliceCylinder, (chart p : E) = Φ (sc p) := fun p hp => by
    simp only [hchartdef, dite_eq_left (hΦS _ (hcyl p hp).1)]
  have hX : ∀ p ∈ spliceCylinder, sc p ∈ crossPlanes ↔ p ∈ crossingFigure := by
    intro p hp
    change (ε * p.1.1 = 0 ∨ ε * p.1.2 = 0) ↔ _
    simp only [crossingFigure, crossingArcX, crossingArcY, mem_prod, mem_union, mem_sep_iff,
      mul_eq_zero, hε.ne', false_or]
    exact ⟨fun h => ⟨h.imp (fun h' => ⟨hp.1, h'⟩) fun h' => ⟨hp.1, h'⟩, hp.2⟩,
      fun h => h.1.imp (fun h' => h'.2) fun h' => h'.2⟩
  have hcoreiff : ∀ p ∈ spliceCylinder, (sc p).1 = 0 ↔ p ∈ spliceCore := by
    intro p hp
    rw [hscapp]
    change ε • p.1 = 0 ↔ p.1 ∈ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) ∧ p.2 ∈ Icc 0 1
    rw [smul_eq_zero, or_iff_right hε.ne', mem_singleton_iff, Prod.mk_zero_zero]
    exact ⟨fun h => ⟨h, hp.2⟩, fun h => h.1⟩
  have hendiff : ∀ p ∈ spliceCylinder, ((sc p).2 = 0 ∨ (sc p).2 = τ) ↔ p ∈ spliceEndDisks := by
    intro p hp
    rw [hscapp]
    change (τ * p.2 = 0 ∨ τ * p.2 = τ) ↔ p.1 ∈ spliceSquare ∧ p.2 ∈ ({0, 1} : Set ℝ)
    rw [mem_insert_iff, mem_singleton_iff, mul_eq_zero, or_iff_right hτ.ne']
    have h1 : τ * p.2 = τ ↔ p.2 = 1 := by
      constructor
      · intro h
        have := mul_left_cancel₀ hτ.ne' (h.trans (mul_one τ).symm)
        exact this
      · intro h
        rw [h, mul_one]
    rw [h1]
    exact ⟨fun h => ⟨hp.1, h⟩, fun h => h.2⟩
  have hinjchart : InjOn chart spliceCylinder := fun p hp q hq hpq =>
    hg.bijOn.injOn (hcylN' hp) (hcylN' hq) (by
      change Φ (sc p) = Φ (sc q)
      rw [← hchart p hp, ← hchart q hq, hpq])
  have hvalimg : ∀ S ⊆ spliceCylinder, Subtype.val '' (chart '' S) = Φ '' ((fun p => sc p) '' S) :=
    fun S hS => by
      rw [image_image, image_image]
      exact image_congr fun p hp => hchart p (hS hp)
  have hcoreS : spliceCore ⊆ spliceCylinder := spliceCore_subset_spliceCylinder
  have hscCore : (fun p => sc p) '' spliceCore = coreSegment τ := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpc := hcoreS hp
      exact ⟨(hcoreiff p hpc).mpr hp, (hcyl p hpc).2.1, (hcyl p hpc).2.2⟩
    · rintro ⟨hq1, hq2, hq3⟩
      refine ⟨((0, 0), q.2 / τ), ⟨rfl, div_nonneg hq2 hτ.le, (div_le_one hτ).mpr hq3⟩, ?_⟩
      change sc ((0, 0), q.2 / τ) = q
      rw [hscapp]
      refine Prod.ext ?_ ?_
      · change ε • ((0 : ℝ), (0 : ℝ)) = q.1
        rw [hq1, Prod.mk_zero_zero, smul_zero]
      · change τ * (q.2 / τ) = q.2
        field_simp
  refine ⟨Subtype.val ⁻¹' Ω, ⟨chart, ⟨continuous_subtype_val.isOpen_preimage Ω hΩ, ?_,
    hinjchart, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact ((hΦcont.comp hsccont.continuousOn fun p hp => hp).mono hcylN').congr
      fun p hp => hchart p hp
  · rintro _ ⟨p, hp, rfl⟩
    change (chart p : E) ∈ Ω
    rw [hchart p hp]
    exact (hΦ.bijOn.mapsTo (hcyl p hp).1).2
  · apply Subtype.val_injective.image_injective
    change Subtype.val '' (chart '' spliceCore) = _
    rw [hvalimg _ hcoreS, hscCore, hcoreimg]
  · apply Subtype.val_injective.image_injective
    change Subtype.val '' (chart '' crossingFigure) =
      Subtype.val '' (D '' D.domain ∩ chart '' spliceCylinder)
    rw [hvalimg _ crossingFigure_subset_spliceCylinder,
      image_inter Subtype.val_injective, hvalimg _ subset_rfl]
    ext y
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hpc := crossingFigure_subset_spliceCylinder hp
      refine ⟨(hZ _ (hcyl p hpc).1).mpr ⟨(hX p hpc).mpr hp, (hcyl p hpc).2⟩, _,
        ⟨p, hpc, rfl⟩, rfl⟩
    · rintro ⟨hyZ, _, ⟨p, hpc, rfl⟩, rfl⟩
      have h := ((hZ _ (hcyl p hpc).1).mp hyZ).1
      exact ⟨_, ⟨p, (hX p hpc).mp h, rfl⟩, rfl⟩
  · ext z
    constructor
    · rintro ⟨hzD, hzΩ⟩
      have hzmem : (z : E) ∈ L.space ∩ Ω := ⟨z.2, hzΩ⟩
      obtain ⟨p, hpN, hpz⟩ := hΦ.bijOn.surjOn hzmem
      have hpD : Φ p ∈ Subtype.val '' doublePointSet D D.domain := ⟨z, hzD, hpz.symm⟩
      have hpcore := (hDP p hpN).mp hpD
      have hmem : Φ p ∈ Φ '' coreSegment τ := ⟨p, hpcore, rfl⟩
      rw [hcoreimg, hpz] at hmem
      exact (Subtype.val_injective.mem_set_image).mp hmem
    · intro hz
      refine ⟨hD.singularSet.branchCarrier_subset_doublePointSet c hz, ?_⟩
      have hmem : (z : E) ∈ Φ '' coreSegment τ := by
        rw [hcoreimg]
        exact ⟨z, hz, rfl⟩
      obtain ⟨p, hp, hpz⟩ := hmem
      change (z : E) ∈ Ω
      rw [← hpz]
      exact (hΦ.bijOn.mapsTo (hcore hp)).2
  · exact nonempty_plSeamTubeChart_of_isPLHomeomorphOn L hL hN' hΩ hg hcylN' hchart
  · rintro _ ⟨p, hp, rfl⟩
    have h := (hW _ (hcyl p hp).1).mpr (hcyl p hp).2
    rw [← hchart p hp] at h
    exact (Subtype.val_injective.mem_set_image).mp h
  · ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hzB⟩
      have h : Φ (sc p) ∈ Subtype.val '' BdM := by
        rw [← hchart p hp]
        exact ⟨_, hzB, rfl⟩
      exact ⟨p, (hendiff p hp).mp ((hBd _ (hcyl p hp).1).mp h), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hpc := spliceEndDisks_subset_spliceCylinder hp
      refine ⟨⟨p, hpc, rfl⟩, ?_⟩
      have h := (hBd _ (hcyl p hpc).1).mpr ((hendiff p hpc).mpr hp)
      rw [← hchart p hpc] at h
      exact (Subtype.val_injective.mem_set_image).mp h
  · rintro _ ⟨p, hp, rfl⟩
    have hpc := spliceEndDisks_subset_spliceCylinder hp
    have hp2 : p.2 = 0 ∨ p.2 = 1 := by
      rcases hp.2 with h | h
      · exact Or.inl h
      · exact Or.inr (mem_singleton_iff.mp h)
    have hn := (hdist p hpc).2
    rcases hp2 with h0 | h1
    · have hb : sc p ∈ ball (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) δ₀ := by
        rw [mem_ball, Prod.dist_eq]
        apply max_lt
        · rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
          linarith
        · rw [hscapp, h0, mul_zero, dist_self]
          exact hδ₀
      obtain ⟨-, w, hw, hwp⟩ := hball₀ _ hb
      have hcw : chart p = w := Subtype.ext ((hchart p hpc).trans hwp.symm)
      change B ∈ 𝓝[BdM] chart p
      rw [hcw]
      exact mem_nhdsWithin.mpr ⟨u₀, hu₀, hw, hu₀B⟩
    · have hb : sc p ∈ ball (((0 : ℝ), (0 : ℝ)), τ) δ₁ := by
        rw [mem_ball, Prod.dist_eq]
        apply max_lt
        · rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
          linarith
        · rw [hscapp, h1, mul_one, dist_self]
          exact hδ₁
      obtain ⟨-, w, hw, hwp⟩ := hball₁ _ hb
      have hcw : chart p = w := Subtype.ext ((hchart p hpc).trans hwp.symm)
      change B ∈ 𝓝[BdM] chart p
      rw [hcw]
      exact mem_nhdsWithin.mpr ⟨u₁, hu₁, hw, hu₁B⟩

open Classical in
theorem isPLBoundaryTube_of_exists_endChart (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    (∀ (D : SingularTwoCell L.space) (BdM B W : Set L.space), NormalSingularCellData D BdM B →
      IsPLBoundarySide D W BdM → ∀ y ∈ doublePointSet D D.domain, y ∈ BdM →
        ∃ (ψ : (ℝ × ℝ) × ℝ → E) (V : Set ((ℝ × ℝ) × ℝ)) (Ω : Set E), IsOpen V ∧ IsOpen Ω ∧
          IsPLHomeomorphOn ψ V (L.space ∩ Ω) ∧ (0 : (ℝ × ℝ) × ℝ) ∈ V ∧ ψ 0 = y ∧
            (∀ p ∈ V, ψ p ∈ Subtype.val '' (D '' D.domain) ↔ p ∈ crossPlanes ∧ 0 ≤ p.2) ∧
            (∀ p ∈ V, ψ p ∈ Subtype.val '' doublePointSet D D.domain ↔ p.1 = 0 ∧ 0 ≤ p.2) ∧
            (∀ p ∈ V, ψ p ∈ Subtype.val '' W ↔ 0 ≤ p.2) ∧
            ∀ p ∈ V, ψ p ∈ Subtype.val '' BdM ↔ p.2 = 0) →
      hasPLBoundarySeamTubeCharts L.space := by
  let _ := combinatorialChartedSpace L hL
  intro hend D BdM B W hD c hc hside hbuf
  obtain ⟨γ, hγc, hγi, hγimg, hγ0, hγ1, hγint⟩ :=
    hD.singularSet.exists_arc_of_isBoundaryBranch hc
  have hγAc : ContinuousOn (fun r => (γ r : E)) (Icc 0 1) :=
    continuous_subtype_val.comp_continuousOn hγc
  have hγAi : InjOn (fun r => (γ r : E)) (Icc 0 1) := fun r hr s hs h =>
    hγi hr hs (Subtype.ext h)
  have hγDP : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ doublePointSet D D.domain := fun r hr =>
    hD.singularSet.branchCarrier_subset_doublePointSet c (hγimg ▸ mem_image_of_mem γ hr)
  obtain ⟨ψ₀, V₀, Ω₀, hV₀, hΩ₀, hψ₀, h0V₀, hψ₀0, hψ₀Z, hψ₀D, hψ₀W, hψ₀Bd⟩ :=
    hend D BdM B W hD hside (γ 0) (hγDP 0 ⟨le_rfl, zero_le_one⟩) hγ0
  obtain ⟨ψ, V, Ω₁, hV, hΩ₁, hψ, h0V, hψ0, hψZ, hψD, hψW, hψBd⟩ :=
    hend D BdM B W hD hside (γ 1) (hγDP 1 ⟨zero_le_one, le_rfl⟩) hγ1
  have hcont : Continuous axisFlip := continuous_fst.prodMk continuous_snd.neg
  have hψ₁ : IsPLHomeomorphOn (ψ ∘ axisFlip) (axisFlip ⁻¹' V) (L.space ∩ Ω₁) :=
    (isPLHomeomorphOn_axisFlip hV).trans hψ
  have hγ1Ω₁ : (γ 1 : E) ∈ Ω₁ := by
    have h := hψ.bijOn.mapsTo h0V
    rw [hψ0] at h
    exact h.2
  have hint : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ (ψ' : (ℝ × ℝ) × ℝ → E) (V' : Set ((ℝ × ℝ) × ℝ))
      (Ω' : Set E), IsOpen V' ∧ IsOpen Ω' ∧ IsPLHomeomorphOn ψ' V' (L.space ∩ Ω') ∧
        (γ r : E) ∈ Ω' ∧ (∀ p ∈ V', ψ' p ∈ Subtype.val '' (D '' D.domain) ↔ p ∈ crossPlanes) ∧
        (∀ p ∈ V', ψ' p ∈ Subtype.val '' doublePointSet D D.domain ↔ p.1 = 0) ∧
        (∀ p ∈ V', ψ' p ∈ Subtype.val '' W) ∧ ∀ p ∈ V', ψ' p ∉ Subtype.val '' BdM := by
    intro r hr
    have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
    have hyBd := hγint r hr
    have hO : IsOpen (interior W ∩ BdMᶜ) := isOpen_interior.inter hside.2.2.1.isOpen_compl
    have hyO : γ r ∈ interior W ∩ BdMᶜ := by
      refine ⟨?_, hyBd⟩
      obtain ⟨x, hx, -, -, -, hxy, -⟩ := hγDP r hrI
      apply hside.2.2.2.1
      refine ⟨x, ⟨hx, fun hxf => hyBd ?_⟩, hxy⟩
      rw [← hD.preimage_boundary_eq_frontier] at hxf
      rw [← hxy]
      exact hxf.2
    obtain ⟨ψ', V', Ω', hV', hΩ', hψ', hyΩ', hZ', hD', hO'⟩ :=
      exists_straighteningChart_of_notMem_boundary L hL hD (hγDP r hrI) hyBd hO hyO
    refine ⟨ψ', V', Ω', hV', hΩ', hψ', hyΩ', hZ', hD', fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨w, hw, hwp⟩ := hO' p hp
      exact ⟨w, interior_subset hw.1, hwp⟩
    · rintro ⟨w, hw, hwp⟩
      obtain ⟨w', hw', hw'p⟩ := hO' p hp
      have hww : w = w' := Subtype.ext (hwp.trans hw'p.symm)
      exact hw'.2 (hww ▸ hw)
  obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, hZ, hDP, hW, hBd⟩ :=
    exists_arcStraightening (S := L.space) (Z := Subtype.val '' (D '' D.domain))
      (D := Subtype.val '' doublePointSet D D.domain) (W := Subtype.val '' W)
      (Bd := Subtype.val '' BdM) hγAc hγAi (fun r _ => (γ r).2)
      (fun r hr => ⟨γ r, hγDP r hr, rfl⟩) ⟨γ 1, hγ1, rfl⟩ hV₀ hΩ₀ hψ₀ h0V₀ hψ₀0 hψ₀Z hψ₀D
      hψ₀W hψ₀Bd (hV.preimage hcont) hΩ₁ hψ₁ hγ1Ω₁
      (fun p hp => by
        rw [Function.comp_apply, hψZ _ hp]
        exact and_congr Iff.rfl neg_nonneg)
      (fun p hp => by
        rw [Function.comp_apply, hψD _ hp]
        exact and_congr Iff.rfl neg_nonneg)
      (fun p hp => by
        rw [Function.comp_apply, hψW _ hp]
        exact neg_nonneg)
      (fun p hp => by
        rw [Function.comp_apply, hψBd _ hp]
        exact neg_eq_zero)
      hint
  have hcoreimg' : Φ '' coreSegment τ = Subtype.val '' hD.singularSet.branchCarrier c := by
    rw [hcoreimg, ← hγimg, image_image]
  exact exists_plSeamTube_of_straightening L hL hD c hN hΩ hΦ hτ hcore hcoreimg' hZ hDP hW hBd
    hbuf

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryBranchTube

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isPLBoundaryTube_double
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) :
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    hasPLBoundarySeamTubeCharts (double 3 K).space :=
  isPLBoundaryTube_of_exists_endChart (double 3 K)
    (isCombinatorialManifold_double_succ_succ K hK)
    (exists_endChart_of_mem_boundary (double 3 K) (isCombinatorialManifold_double_succ_succ K hK))

end DifferentialGeometry.Topology.PiecewiseLinear
