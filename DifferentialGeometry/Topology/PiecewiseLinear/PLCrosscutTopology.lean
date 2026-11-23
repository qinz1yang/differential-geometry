/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BigonBoundaryCrossing
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscutPair
public import DifferentialGeometry.Topology.PiecewiseLinear.InnermostBoundaryDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.NestedJordanCurves
public import DifferentialGeometry.Topology.PlanarJordan.Crosscut

@[expose] public section

section OutermostCircleCrosscut

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem HasPLCurveCrossingOnAt.swap {S A B : Set E} {x : E}
    (hc : HasPLCurveCrossingOnAt S A B x) : HasPLCurveCrossingOnAt S B A x := by
  obtain ⟨U, V, φ, T, P, Q, hU, hV, hxU, hφ, hφx, hT, hP, hQ, hPT, hQT, hPQ, hloc⟩ := hc
  refine ⟨U, V, φ, T, Q, P, hU, hV, hxU, hφ, hφx, hT, hQ, hP, hQT, hPT,
    (inf_comm Q P).trans hPQ, ?_⟩
  filter_upwards [hloc] with y hy using ⟨hy.1, hy.2.2, hy.2.1⟩

variable [FiniteDimensional ℝ E]

theorem exists_boundary_arc_avoiding_disjoint_circles
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (hL : IsCombinatorialManifold 2 L)
    {D J : Set E} {q : (Fin 3 → ℝ) → E} (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDJ : q '' stdSimplexBoundary 2 = J) (hDL : D ⊆ L.space)
    {ι : Type*} {F : ι → Set E} (hF : ∀ i, IsPLSphere 1 (F i)) (hFL : ∀ i, F i ⊆ L.space)
    (hdis : Pairwise fun i j => Disjoint (F i) (F j))
    (hfinite : (J ∩ ⋃ i, F i).Finite) (hno : ∀ i, ¬ F i ⊆ D)
    (hcross : ∀ i, ∀ x ∈ J ∩ F i, HasPLCurveCrossingOnAt L.space J (F i) x)
    (hmeet : (J ∩ ⋃ i, F i).Nonempty) :
    ∃ (i : ι) (B : Set E) (η : ℝ → E), IsPLHomeomorphOn η (Icc 0 1) B ∧
      B ⊆ J ∧ ({η 0, η 1} : Set E) ⊆ F i ∧ B ∩ (⋃ j, F j) = {η 0, η 1} := by
  obtain ⟨p, hpJ, hpF⟩ := hmeet
  obtain ⟨i₀, hpi₀⟩ := mem_iUnion.mp hpF
  have hcl := (hcross i₀ p ⟨hpJ, hpi₀⟩).swap.mem_closure_inter_diskInterior hq hDL
    (Filter.Eventually.of_forall fun _ => by rw [hDJ])
  rw [hDJ] at hcl
  have hnon : (F i₀ ∩ (D \ J)).Nonempty := by
    by_contra hnon
    rw [Set.not_nonempty_iff_eq_empty.mp hnon, closure_empty] at hcl
    exact hcl
  obtain ⟨x, hxF, hxD, hxJ⟩ := hnon
  have hDclosed := (show IsPLBall 2 D from ⟨q, hq⟩).isPolyhedron.isClosed
  have hboundary := (hL.inter_closure_sdiff_disk L hq hDL).trans hDJ
  obtain ⟨A₀, α₀, hα₀, hA₀F, hxA₀, hα₀0, hα₀1⟩ :=
    exists_arc_through_point_with_endpoints_outside (hF i₀) hDclosed (hno i₀) hxF
  have hA₀fin : (A₀ ∩ J).Finite := hfinite.subset fun y hy =>
    ⟨hy.2, mem_iUnion.mpr ⟨i₀, hA₀F hy.1⟩⟩
  obtain ⟨A, α, hα, hAA₀, hα0J, hα1J, hAJ, -, -⟩ :=
    exists_crossing_subarc_of_finite_boundary_intersection hα₀ (hA₀F.trans (hFL i₀))
      hDclosed hboundary hA₀fin (Or.inr hα₀0) (Or.inr hα₀1) ⟨hxA₀, hxD, hxJ⟩
  have hAD : A ⊆ D := fun y hy => (hAA₀ hy).2
  have hAF : A ⊆ F i₀ := fun y hy => hA₀F (hAA₀ hy).1
  obtain ⟨D₀, _, R₀, _, q₀, _, δ₀, _, hq₀, _, hδ₀, _, hδ₀0, hδ₀1, _, _,
      hDunion, _, hq₀A, _, hD₀J, _, hRunion, _⟩ :=
    exists_disk_pair_with_boundary_arcs_of_proper_arc hq hα hAD (by rw [hDJ]; exact hAJ)
  have hD₀D : D₀ ⊆ D := subset_union_left.trans hDunion.subset
  have hR₀J : R₀ ⊆ J := subset_union_left.trans (hRunion.trans hDJ).subset
  have hAR₀ : A ∩ R₀ = {α 0, α 1} := by
    apply Subset.antisymm
    · exact fun y hy => hAJ.subset ⟨hy.1, hR₀J hy.2⟩
    · intro y hy
      have hyR : y ∈ R₀ := by
        rw [← hδ₀0, ← hδ₀1] at hy
        exact (pair_subset (hδ₀.bijOn.mapsTo (by norm_num))
          (hδ₀.bijOn.mapsTo (by norm_num))) hy
      exact ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
        (hα.bijOn.mapsTo (by norm_num))) hy, hyR⟩
  obtain ⟨i, A', B, D', q', β, η, hβ, hη, hη0, hη1, hA'F, hBR₀, hA'B,
      hq', hD'D₀, _, hq'B, hclean⟩ :=
    exists_innermost_disk_with_boundary_subarc L hL hq₀ (hD₀D.trans hDL)
      hα hδ₀ hδ₀0 hδ₀1 hAR₀ hq₀A hF hFL hdis
      (hfinite.subset fun y hy => ⟨hR₀J hy.1, hy.2⟩)
      (fun j hj => hno j (hj.trans hD₀D)) i₀ hAF
  have hBJ : B ⊆ J := hBR₀.trans hR₀J
  have hends : ({η 0, η 1} : Set E) ⊆ F i := by
    rw [hη0, hη1]
    exact (pair_subset (hβ.bijOn.mapsTo (by norm_num))
      (hβ.bijOn.mapsTo (by norm_num))).trans hA'F
  refine ⟨i, B, η, hη, hBJ, hends, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hyB, hyF⟩
    by_contra hyends
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyF
    have hyA' : y ∉ A' := by
      intro hy
      exact hyends (by simpa only [hη0, hη1] using hA'B.subset ⟨hy, hyB⟩)
    have hcc := (hcross j y ⟨hBJ hyB, hyj⟩).swap
    have hlocB := hcc.eventually_mem_arc_iff hη hBJ ⟨hyB, hyends⟩
    have hclosedA' := ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn
      hβ).isPolyhedron.isClosed
    have hlocbd : ∀ᶠ z in 𝓝 y, z ∈ q' '' stdSimplexBoundary 2 ↔ z ∈ J := by
      filter_upwards [hclosedA'.isOpen_compl.mem_nhds hyA', hlocB] with z hz hzB
      rw [hq'B]
      exact (or_iff_right hz).trans hzB
    have hcy := hcc.mem_closure_inter_diskInterior hq' ((hD'D₀.trans hD₀D).trans hDL) hlocbd
    rw [hq'B, (hclean j).symm.inter_eq, closure_empty] at hcy
    exact hcy
  · intro y hy
    exact ⟨(pair_subset (hη.bijOn.mapsTo (by norm_num))
      (hη.bijOn.mapsTo (by norm_num))) hy, mem_iUnion.mpr ⟨i, hends hy⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end OutermostCircleCrosscut

section RectangleCrosscutCoordinates

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem exists_rectangle_eq_on_boundary_arc
    {D A : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc 0 1) A)
    (hAbd : A ⊆ r '' stdSimplexBoundary 2)
    {a b c : ℝ} (hab : a < b) (hc : c = a ∨ c = b) :
    ∃ f : ℝ × ℝ → E, IsPLHomeomorphOn f (Icc (0 : ℝ) 1 ×ˢ Icc a b) D ∧
      ∀ t ∈ Icc (0 : ℝ) 1, f (t, c) = η t := by
  classical
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  let _ : DecidableEq E := Classical.decEq _
  have hI : IsPLBall 1 (Icc (0 : ℝ) 1) := isPLBall_Icc zero_lt_one
  have hP : IsPLBall 2 (Icc (0 : ℝ) 1 ×ˢ Icc a b) :=
    isPLBall_two_prod hI (isPLBall_Icc hab)
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  obtain ⟨K, hKfin, hKspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  obtain ⟨L, hLfin, hLspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  have hK : IsPLBall 2 K.space := hKspace.symm ▸ hP
  have hL : IsPLBall 2 L.space := hLspace.symm ▸ hD
  have hside : Icc (0 : ℝ) 1 ×ˢ {c} ⊆ (boundaryComplex 2 K).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank
      (by simp [Module.finrank_prod]) K hK.isCombinatorialManifoldWithBoundary, hKspace,
      frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc hab.le]
    exact fun z hz => Or.inl ⟨hz.1, (show z.2 = c from hz.2).symm ▸ hc⟩
  have hAL : A ⊆ (boundaryComplex 2 L).space :=
    hAbd.trans (hr.image_stdSimplexBoundary_eq_boundaryComplex L hLspace).subset
  have hg : IsPLHomeomorphOn (η ∘ Prod.fst) (Icc (0 : ℝ) 1 ×ˢ {c}) A :=
    (hI.isPolyhedron.isPLHomeomorphOn_fst_prod_const c).trans hη
  obtain ⟨f, hf, hfg⟩ := exists_isPLHomeomorphOn_eqOn_arc_of_boundaryComplex_of_ambient
    K L hK hL (hI.of_isPLHomeomorphOn
      (hI.isPolyhedron.isPLHomeomorphOn_prod_const c)) hside hg hAL
  rw [hKspace, hLspace] at hf
  exact ⟨f, hf, fun t ht => hfg ⟨ht, rfl⟩⟩

theorem exists_isPLHomeomorphOn_rectangle_eq_on_crosscut
    {D A : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc 0 1) A) (hAD : A ⊆ D)
    (hmeet : A ∩ (r '' stdSimplexBoundary 2) = {η 0, η 1}) :
    ∃ g : ℝ × ℝ → E,
      IsPLHomeomorphOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) D ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g (t, 0) = η t := by
  classical
  obtain ⟨U, V, R, S, u, v, γ, δ, hu, hv, -, -, -, -, -, -, hUV, hUiV,
      huBd, hvBd, -, -, -, -⟩ :=
    exists_disk_pair_with_boundary_arcs_of_proper_arc hr hη hAD hmeet
  have hAU : A ⊆ u '' stdSimplexBoundary 2 := subset_union_left.trans huBd.symm.subset
  have hAV : A ⊆ v '' stdSimplexBoundary 2 := subset_union_left.trans hvBd.symm.subset
  obtain ⟨f₀, hf₀, hf₀η⟩ := exists_rectangle_eq_on_boundary_arc hu hη hAU
    (by norm_num : (-1 : ℝ) < 0) (Or.inr rfl)
  obtain ⟨f₁, hf₁, hf₁η⟩ := exists_rectangle_eq_on_boundary_arc hv hη hAV
    (by norm_num : (0 : ℝ) < 1) (Or.inl rfl)
  let P₀ : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0
  let P₁ : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hP₀ : IsPolyhedron P₀ := isHPolytope_Icc.isPolyhedron.prod
    isHPolytope_Icc.isPolyhedron
  have hP₁ : IsPolyhedron P₁ := isHPolytope_Icc.isPolyhedron.prod
    isHPolytope_Icc.isPolyhedron
  have hmid : P₀ ∩ P₁ = Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨hx, -, ht0⟩, ⟨-, h0t, -⟩⟩
      exact ⟨hx, le_antisymm ht0 h0t⟩
    · rintro ⟨hx, ht⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨⟨hx, by norm_num⟩, hx, by norm_num⟩
  have heq : EqOn f₀ f₁ (P₀ ∩ P₁) := by
    intro z hz
    obtain ⟨hx, ht⟩ := hmid.subset hz
    have hz0 : z = (z.1, (0 : ℝ)) := Prod.ext rfl ht
    rw [hz0, hf₀η z.1 hx, hf₁η z.1 hx]
  have him : f₀ '' (P₀ ∩ P₁) = U ∩ V := by
    rw [hUiV, hmid]
    have heqη : EqOn f₀ (η ∘ Prod.fst) (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have ht0 : t = 0 := ht
      subst t
      exact hf₀η x hx
    rw [heqη.image_eq, image_comp, fst_image_prod]
    · exact hη.image_eq
    · exact singleton_nonempty _
  have hcover : P₀ ∪ P₁ = Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    ext ⟨x, t⟩
    constructor
    · rintro (⟨hx, hlow, hhigh⟩ | ⟨hx, hlow, hhigh⟩)
      · exact ⟨hx, hlow, hhigh.trans (by norm_num)⟩
      · exact ⟨hx, (by norm_num : (-1 : ℝ) ≤ 0).trans hlow, hhigh⟩
    · rintro ⟨hx, hlow, hhigh⟩
      rcases le_total t 0 with ht | ht
      · exact Or.inl ⟨hx, hlow, ht⟩
      · exact Or.inr ⟨hx, ht, hhigh⟩
  let _ : DecidablePred (· ∈ P₀) := fun _ => Classical.propDecidable _
  have hg := hf₀.piecewise hf₁ hP₀ hP₁ heq him
  rw [hcover, hUV] at hg
  refine ⟨P₀.piecewise f₀ f₁, hg, fun t ht => ?_⟩
  rw [P₀.piecewise_eq_of_mem f₀ f₁ (show (t, (0 : ℝ)) ∈ P₀ from ⟨ht, by norm_num⟩)]
  exact hf₀η t ht

end DifferentialGeometry.Topology.PiecewiseLinear

end RectangleCrosscutCoordinates

section PlanarOutermostCrosscut

open Set Topology Schoenflies

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_outermost_crosscut {γ : Set Plane} (hγ : IsJordanCurve γ) {a : Plane}
    (ha : a ∈ inside γ) {ι : Type*} [Finite ι] [Nonempty ι] {T : ι → Set Plane}
    {p q : ι → Plane} (harc : ∀ i, IsArcBetween (T i) (p i) (q i)) (hpγ : ∀ i, p i ∈ γ)
    (hqγ : ∀ i, q i ∈ γ) (hin : ∀ i, T i \ {p i, q i} ⊆ inside γ)
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j)) (haT : ∀ i, a ∉ T i) :
    ∃ i, ∃ β : Set Plane, (∃ β' : Set Plane, IsCutPair γ (p i) (q i) β β') ∧
      β ∩ T i = {p i, q i} ∧
      IsJordanCurve (β ∪ T i) ∧ inside (β ∪ T i) ⊆ inside γ ∧ a ∉ inside (β ∪ T i) ∧
      closure (inside (β ∪ T i)) ∩ γ = β ∧
      ∀ j, j ≠ i → Disjoint (T j) (closure (inside (β ∪ T i))) := by
  classical
  have hsep := jordan_curve_theorem hγ
  have hbeta : ∀ i, ∃ β β' : Set Plane, IsCutPair γ (p i) (q i) β β' ∧
      a ∉ inside (β ∪ T i) ∧ a ∈ inside (β' ∪ T i) := by
    intro i
    obtain ⟨A₁, A₂, hcut⟩ := Schoenflies.exists_isCutPair hγ (hpγ i) (hqγ i)
      (harc i).ne
    obtain ⟨hcov, hdis, -, -⟩ := PlanarJordan.crosscut_regions hγ (harc i) hcut (hin i)
    have hai : a ∈ inside γ \ T i := ⟨ha, haT i⟩
    rw [hcov] at hai
    rcases hai with h1 | h1
    · exact ⟨A₂, A₁, hcut.symm, fun h2 => Set.disjoint_left.mp hdis h1 h2, h1⟩
    · exact ⟨A₁, A₂, hcut, fun h2 => Set.disjoint_left.mp hdis h2 h1, h1⟩
  choose β β' hcut haβ haβ' using hbeta
  have hreg := fun i => PlanarJordan.crosscut_regions hγ (harc i) (hcut i) (hin i)
  have hΓ := fun i => PlanarJordan.isJordanCurve_cut_arc_union (harc i) (hcut i) (hin i)
  have hΓ' := fun i => PlanarJordan.isJordanCurve_cut_arc_union (harc i) (hcut i).symm (hin i)
  have hinsub : ∀ i, inside (β i ∪ T i) ⊆ inside γ := fun i =>
    subset_union_left.trans ((hreg i).1.symm.subset.trans sdiff_subset)
  have hmeet : ∀ i, T i ∩ γ = {p i, q i} := fun i =>
    PlanarJordan.arc_inter_curve_eq_pair (harc i) (hpγ i) (hqγ i) (hin i)
  obtain ⟨i, -, hmin⟩ := (Set.finite_univ (α := ι)).exists_minimalFor
    (fun j => inside (β j ∪ T j)) univ univ_nonempty
  refine ⟨i, β i, ⟨β' i, hcut i⟩, ?_, hΓ i, hinsub i, haβ i,
    (hreg i).2.2.1, ?_⟩
  · apply Subset.antisymm
    · intro x hx
      rw [← hmeet i]
      exact ⟨hx.2, (hcut i).fst_subset hx.1⟩
    · rintro x (rfl | rfl)
      · exact ⟨(hcut i).fst.left_mem, (harc i).left_mem⟩
      · exact ⟨(hcut i).fst.right_mem, (harc i).right_mem⟩
  intro j hji
  have hdij : Disjoint (T j) (T i) := hdisj hji
  have hTj : IsPreconnected (T j \ {p j, q j}) := (harc j).isPreconnected_diff
  have hTjsub : T j \ {p j, q j} ⊆ inside γ \ T i := fun x hx =>
    ⟨hin j hx, fun hxi => Set.disjoint_left.mp hdij hx.1 hxi⟩
  have hsepΓ := jordan_curve_theorem (hΓ i)
  have hsepΓ' := jordan_curve_theorem (hΓ' i)
  have hpjT : p j ∉ T i := fun h => Set.disjoint_left.mp hdij (harc j).left_mem h
  have hqjT : q j ∉ T i := fun h => Set.disjoint_left.mp hdij (harc j).right_mem h
  have hends : ∀ R : Set Plane, T j \ {p j, q j} ⊆ R → p j ∈ closure R ∧ q j ∈ closure R :=
    fun R hR => ⟨closure_mono hR (harc j).left_mem_closure_diff,
      closure_mono hR (harc j).right_mem_closure_diff⟩
  rcases hTj.subset_or_subset hsepΓ.isOpen_inside hsepΓ'.isOpen_inside (hreg i).2.1
      (hTjsub.trans (hreg i).1.subset) with hsub | hsub
  · exfalso
    obtain ⟨hpcl, hqcl⟩ := hends _ hsub
    have hpβ : p j ∈ β i := (hreg i).2.2.1.subset ⟨hpcl, hpγ j⟩
    have hqβ : q j ∈ β i := (hreg i).2.2.1.subset ⟨hqcl, hqγ j⟩
    obtain ⟨f, hfc, hfi, hfimg, hf0, hf1⟩ := (hcut i).fst
    obtain ⟨s, hs, hfs⟩ := hfimg.symm.subset hpβ
    obtain ⟨t, ht, hft⟩ := hfimg.symm.subset hqβ
    have hst : s ≠ t := fun h => (harc j).ne (hfs.symm.trans (h ▸ hft))
    have hσ := isArcBetween_subarc_of_injOn_I hfc hfi hs ht hst
    rw [hfs, hft] at hσ
    have hσβ : f '' uIcc s t ⊆ β i := hfimg ▸ image_mono (uIcc_subset_I hs ht)
    have hβΓ : β i ⊆ β i ∪ T i := subset_union_left
    obtain ⟨C₁, C₂, hcutΓ⟩ := Schoenflies.exists_isCutPair (hΓ i)
      (hβΓ hpβ) (hβΓ hqβ) (harc j).ne
    have hTjin : T j \ {p j, q j} ⊆ inside (β i ∪ T i) := hsub
    have hσeq := PlanarJordan.eq_or_eq_of_isArcBetween_subset_isCutPair hcutΓ hσ
      (hσβ.trans hβΓ)
    have hsmall : inside (f '' uIcc s t ∪ T j) ⊆ inside (β i ∪ T i) := by
      rcases hσeq with h1 | h1
      · have hreg' := PlanarJordan.crosscut_regions (hΓ i) (harc j) hcutΓ hTjin
        rw [h1]
        exact subset_union_left.trans (hreg'.1.symm.subset.trans sdiff_subset)
      · have hreg' := PlanarJordan.crosscut_regions (hΓ i) (harc j) hcutΓ.symm hTjin
        rw [h1]
        exact subset_union_left.trans (hreg'.1.symm.subset.trans sdiff_subset)
    rcases PlanarJordan.eq_or_eq_of_isArcBetween_subset_isCutPair (hcut j) hσ
        (hσβ.trans (hcut i).fst_subset) with h2 | h2
    · have hle := hmin (mem_univ j) (show inside (β j ∪ T j) ⊆ inside (β i ∪ T i) by
        rw [← h2]
        exact hsmall)
      obtain ⟨x, hx⟩ := (harc j).nonempty_diff
      have hx1 : x ∈ inside (β j ∪ T j) := hle (hsub hx)
      rw [← h2] at hx1
      exact inside_subset_compl hx1 (Or.inr hx.1)
    · exact haβ i (hsmall (h2 ▸ haβ' j))
  · refine Set.disjoint_left.mpr fun x hxT hxcl => ?_
    rw [closure_inside_eq_union (hΓ i)] at hxcl
    by_cases hxe : x ∈ ({p j, q j} : Set Plane)
    · have hxγ : x ∈ γ := by
        rcases hxe with rfl | rfl
        · exact hpγ j
        · exact hqγ j
      have hx1 : x ∈ β i := by
        rcases hxcl with h1 | h1
        · exact absurd hxγ (hinsub i h1).1
        · rcases h1 with h1 | h1
          · exact h1
          · exact absurd h1 (Set.disjoint_left.mp hdij hxT)
      have hx2 : x ∈ β' i := by
        have hcl := hends _ hsub
        have hxcl2 : x ∈ closure (inside (β' i ∪ T i)) := by
          rcases hxe with rfl | rfl
          · exact hcl.1
          · exact hcl.2
        exact (hreg i).2.2.2.subset ⟨hxcl2, hxγ⟩
      have hx3 : x ∈ ({p i, q i} : Set Plane) := (hcut i).inter_eq.subset ⟨hx1, hx2⟩
      rcases hx3 with rfl | rfl
      · exact Set.disjoint_left.mp hdij hxT (harc i).left_mem
      · exact Set.disjoint_left.mp hdij hxT (harc i).right_mem
    · have hx' : x ∈ inside (β' i ∪ T i) := hsub ⟨hxT, hxe⟩
      rcases hxcl with h1 | h1
      · exact Set.disjoint_left.mp (hreg i).2.1 h1 hx'
      · rcases h1 with h1 | h1
        · exact ((subset_union_right.trans ((hreg i).1.symm.subset.trans sdiff_subset)) hx').1
            ((hcut i).fst_subset h1)
        · exact Set.disjoint_left.mp hdij hxT h1

end DifferentialGeometry.Topology.PiecewiseLinear

end PlanarOutermostCrosscut
