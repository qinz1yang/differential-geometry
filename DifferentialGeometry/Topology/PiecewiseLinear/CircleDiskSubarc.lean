/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.FiniteIntervalCuts
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleComplementaryArc
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleIntersection
public import DifferentialGeometry.Topology.PiecewiseLinear.IntervalHomeomorph

@[expose] public section

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_crossing_subarc_of_finite_boundary_intersection {A T D J : Set E}
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc 0 1) A) (hAT : A ⊆ T)
    (hD : IsClosed D) (hboundary : D ∩ closure (T \ D) = J) (hfinite : (A ∩ J).Finite)
    (h0 : η 0 ∈ J ∨ η 0 ∉ D) (h1 : η 1 ∈ J ∨ η 1 ∉ D)
    {x : E} (hx : x ∈ A ∩ (D \ J)) :
    ∃ (B : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) B ∧ B ⊆ A ∩ D ∧
      γ 0 ∈ J ∧ γ 1 ∈ J ∧ B ∩ J = {γ 0, γ 1} ∧
      B \ {γ 0, γ 1} ⊆ D \ J ∧ x ∈ B \ {γ 0, γ 1} := by
  obtain ⟨t, ht, rfl⟩ := hη.bijOn.surjOn hx.1
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact h0.elim hx.2.2 (fun h => h hx.2.1)
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact h1.elim hx.2.2 (fun h => h hx.2.1)
  have ht' : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩
  have hM : (Icc (0 : ℝ) 1 ∩ η ⁻¹' J).Finite := by
    have himg : η '' (Icc (0 : ℝ) 1 ∩ η ⁻¹' J) ⊆ A ∩ J := by
      rintro y ⟨s, ⟨hs, hsJ⟩, rfl⟩
      exact ⟨hη.bijOn.mapsTo hs, hsJ⟩
    exact (hfinite.subset himg).of_finite_image (hη.bijOn.injOn.mono inter_subset_left)
  obtain ⟨a, b, ha0, hat, htb, hb1, haJ, hbJ, hinside⟩ :=
    exists_subinterval_of_finite_boundary_preimage hη.isPiecewiseAffineOn.continuousOn
      (fun s hs => hAT (hη.bijOn.mapsTo hs)) hD hboundary hM h0 h1 ht' hx.2
  have hab : a < b := hat.trans htb
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨ha0.trans hs.1, hs.2.trans hb1⟩
  let B := η '' Icc a b
  have hηab : IsPLHomeomorphOn η (Icc a b) B :=
    hη.restrict (isPLBall_Icc hab).isPolyhedron hsub
  have hBA : B ⊆ A := (image_mono hsub).trans hη.image_eq.subset
  have hopen : B \ {η a, η b} ⊆ D \ J := by
    rw [← hηab.image_Ioo_eq_sdiff_endpoints hab]
    exact image_subset_iff.mpr hinside
  have hBD : B ⊆ D := by
    rw [← hηab.closure_sdiff_endpoints hab]
    exact closure_minimal (hopen.trans sdiff_subset) hD
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints
    (by norm_num : (0 : ℝ) < 1) hab
  have hγ : IsPLHomeomorphOn (η ∘ φ) (Icc 0 1) B := hφ.trans hηab
  have hγ0 : (η ∘ φ) 0 = η a := congrArg η hφ0
  have hγ1 : (η ∘ φ) 1 = η b := congrArg η hφ1
  have hBJ : B ∩ J = {η a, η b} := by
    apply Subset.antisymm
    · rintro y ⟨hyB, hyJ⟩
      by_contra hy
      exact (hopen ⟨hyB, hy⟩).2 hyJ
    · intro y hy
      exact ⟨(pair_subset (hηab.bijOn.mapsTo ⟨le_rfl, hab.le⟩)
        (hηab.bijOn.mapsTo ⟨hab.le, le_rfl⟩)) hy, (pair_subset haJ hbJ) hy⟩
  refine ⟨B, η ∘ φ, hγ, subset_inter hBA hBD, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hγ0]
  · rwa [hγ1]
  · rwa [hγ0, hγ1]
  · simpa only [hγ0, hγ1] using hopen
  · rw [hγ0, hγ1, ← hηab.image_Ioo_eq_sdiff_endpoints hab]
    exact ⟨t, ⟨hat, htb⟩, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_arc_through_point_with_endpoints_outside {S D : Set E}
    (hS : IsPLSphere 1 S) (hD : IsClosed D) (hnot : ¬ S ⊆ D) {x : E} (hx : x ∈ S) :
    ∃ (A : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) A ∧ A ⊆ S ∧ x ∈ A ∧
      γ 0 ∉ D ∧ γ 1 ∉ D := by
  obtain ⟨p, hpS, hpD⟩ := Set.not_subset.mp hnot
  obtain ⟨q, hqS, hqD, hqp⟩ : ∃ q, q ∈ S ∧ q ∉ D ∧ q ≠ p := by
    by_contra hn
    have hnh : S ∩ Dᶜ ∈ 𝓝[S] p := Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hD.isOpen_compl.mem_nhds hpD))
    have hsub : S ∩ Dᶜ ⊆ {p} := by
      intro q hq
      by_contra hqp
      exact hn ⟨q, hq.1, hq.2, by simpa only [mem_singleton_iff] using hqp⟩
    exact hS.not_singleton_mem_nhdsWithin_one hpS (Filter.mem_of_superset hnh hsub)
  obtain ⟨A, B, γ, δ, hγ, hδ, hγ0, hγ1, hδ0, hδ1, hcover, -⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hS hpS hqS hqp.symm
  rcases hcover.symm.subset hx with hxA | hxB
  · exact ⟨A, γ, hγ, subset_union_left.trans hcover.subset, hxA, hγ0.symm ▸ hpD, hγ1.symm ▸ hqD⟩
  · exact ⟨B, δ, hδ, subset_union_right.trans hcover.subset, hxB, hδ0.symm ▸ hpD, hδ1.symm ▸ hqD⟩

theorem exists_crossing_subarc_ending_on_boundary_arc {F T D B R : Set E}
    (hF : IsPLSphere 1 F) (hFT : F ⊆ T) (hD : IsClosed D)
    (hboundary : D ∩ closure (T \ D) = B ∪ R)
    {β : ℝ → E} (hβ : IsPLHomeomorphOn β (Icc 0 1) B)
    (hBR : B ∩ R = {β 0, β 1}) (hrel : Disjoint F B ∨ B ⊆ F)
    (hfinite : (F ∩ R).Finite) (hnot : ¬ F ⊆ D) {x : E} (hx : x ∈ F ∩ (D \ (B ∪ R))) :
    ∃ (A : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) A ∧ A ⊆ F ∩ D ∧
      γ 0 ∈ R ∧ γ 1 ∈ R ∧ A ∩ R = {γ 0, γ 1} ∧
      A \ {γ 0, γ 1} ⊆ D \ (B ∪ R) ∧ x ∈ A \ {γ 0, γ 1} := by
  have hsource : ∃ (A : Set E) (η : ℝ → E), IsPLHomeomorphOn η (Icc 0 1) A ∧
      A ⊆ F ∧ x ∈ A ∧ A ∩ (B ∪ R) ⊆ R ∧
      (η 0 ∈ B ∪ R ∨ η 0 ∉ D) ∧ (η 1 ∈ B ∪ R ∨ η 1 ∉ D) := by
    rcases hrel with hdis | hBF
    · obtain ⟨A, η, hη, hAF, hxA, hη0, hη1⟩ :=
        exists_arc_through_point_with_endpoints_outside hF hD hnot hx.1
      refine ⟨A, η, hη, hAF, hxA, ?_, Or.inr hη0, Or.inr hη1⟩
      rintro y ⟨hyA, hyB | hyR⟩
      · exact (Set.disjoint_left.mp hdis (hAF hyA) hyB).elim
      · exact hyR
    · obtain ⟨A, η, hη, hη0, hη1, hcover, hmeet⟩ :=
        exists_complementary_arc_of_isPLSphere_one hF hβ hBF
      have hxA : x ∈ A := (hcover.symm.subset hx.1).resolve_left
        (fun hxB => hx.2.2 (Or.inl hxB))
      have hη0R : η 0 ∈ R := by rw [hη0]; exact (hBR.symm.subset (by simp)).2
      have hη1R : η 1 ∈ R := by rw [hη1]; exact (hBR.symm.subset (by simp)).2
      refine ⟨A, η, hη, subset_union_right.trans hcover.subset, hxA, ?_,
        Or.inl (Or.inr hη0R), Or.inl (Or.inr hη1R)⟩
      rintro y ⟨hyA, hyB | hyR⟩
      · exact (hBR.symm.subset (hmeet.subset ⟨hyB, hyA⟩)).2
      · exact hyR
  obtain ⟨A, η, hη, hAF, hxA, hAJR, h0, h1⟩ := hsource
  have hAJfin : (A ∩ (B ∪ R)).Finite := hfinite.subset fun y hy => ⟨hAF hy.1, hAJR hy⟩
  obtain ⟨C, γ, hγ, hCA, hγ0, hγ1, hCJ, hopen, hxC⟩ :=
    exists_crossing_subarc_of_finite_boundary_intersection hη (hAF.trans hFT)
      hD hboundary hAJfin h0 h1 ⟨hxA, hx.2⟩
  have h0R : γ 0 ∈ R := hAJR ⟨(hCA (hγ.bijOn.mapsTo (by norm_num))).1, hγ0⟩
  have h1R : γ 1 ∈ R := hAJR ⟨(hCA (hγ.bijOn.mapsTo (by norm_num))).1, hγ1⟩
  refine ⟨C, γ, hγ, fun y hy => ⟨hAF (hCA hy).1, (hCA hy).2⟩, h0R, h1R, ?_, hopen, hxC⟩
  apply Subset.antisymm
  · exact fun y hy => hCJ.subset ⟨hy.1, Or.inr hy.2⟩
  · intro y hy
    exact ⟨(pair_subset (hγ.bijOn.mapsTo (by norm_num)) (hγ.bijOn.mapsTo (by norm_num))) hy,
      (pair_subset h0R h1R) hy⟩

end DifferentialGeometry.Topology.PiecewiseLinear
