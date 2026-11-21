/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.FiniteIntervalCuts
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleDiskSubarc
public import DifferentialGeometry.Topology.PiecewiseLinear.IntervalHomeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLModelIntersection

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_model_subarc_of_finite_boundary_intersection
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {u v : E3 → M} {P Q A D : Set E3} {T J : Set M} {η : ℝ → E3}
    (hu : IsPLHomeomorphInto 3 u P) (hv : IsPLHomeomorphInto 3 v Q)
    (hη : IsPLHomeomorphOn η (Icc 0 1) A) (hAQ : A ⊆ Q)
    (hAT : v '' A ⊆ T) (hD : IsPolyhedron D) (hDP : D ⊆ P)
    (hboundary : u '' D ∩ closure (T \ u '' D) = J)
    (hfinite : (v '' A ∩ J).Finite)
    (h0 : v (η 0) ∈ J ∨ v (η 0) ∉ u '' D)
    (h1 : v (η 1) ∈ J ∨ v (η 1) ∉ u '' D)
    (hmeet : (v '' A ∩ (u '' D \ J)).Nonempty) :
    ∃ (B : Set E3) (γ : ℝ → E3), IsPLHomeomorphOn γ (Icc 0 1) B ∧
      B ⊆ D ∧ u '' B ⊆ v '' A ∧
      u (γ 0) ∈ J ∧ u (γ 1) ∈ J ∧ B ∩ u ⁻¹' J = {γ 0, γ 1} := by
  classical
  obtain ⟨x, ⟨y, hyA, hyx⟩, hxD, hxJ⟩ := hmeet
  obtain ⟨t, ht, hty⟩ := hη.bijOn.surjOn hyA
  have hηt : v (η t) = x := congrArg v hty |>.trans hyx
  have ht0 : t ≠ 0 := by
    intro heq
    have htx : v (η 0) = x := heq ▸ hηt
    exact h0.elim (fun h => hxJ (htx ▸ h)) (fun h => h (htx.symm ▸ hxD))
  have ht1 : t ≠ 1 := by
    intro heq
    have htx : v (η 1) = x := heq ▸ hηt
    exact h1.elim (fun h => hxJ (htx ▸ h)) (fun h => h (htx.symm ▸ hxD))
  have hηQ : MapsTo η (Icc 0 1) Q := fun s hs => hAQ (hη.bijOn.mapsTo hs)
  have hc : ContinuousOn (v ∘ η) (Icc 0 1) :=
    hv.continuousOn.comp hη.isPiecewiseAffineOn.continuousOn hηQ
  have hi : InjOn (v ∘ η) (Icc 0 1) := hv.injOn.comp hη.bijOn.injOn hηQ
  have hM : (Icc (0 : ℝ) 1 ∩ (v ∘ η) ⁻¹' J).Finite := by
    apply Set.Finite.of_finite_image (f := v ∘ η) (hfinite.subset ?_)
      (hi.mono inter_subset_left)
    rintro z ⟨r, hr, rfl⟩
    exact ⟨⟨η r, hη.bijOn.mapsTo hr.1, rfl⟩, hr.2⟩
  have hDc : IsClosed (u '' D) :=
    (hD.isCompact.image_of_continuousOn (hu.continuousOn.mono hDP)).isClosed
  obtain ⟨a, b, ha0, hat, htb, hb1, haJ, hbJ, hinside⟩ :=
    exists_subinterval_of_finite_boundary_preimage hc
      (fun r hr => hAT ⟨η r, hη.bijOn.mapsTo hr, rfl⟩) hDc hboundary hM h0 h1
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
      (by change v (η t) ∈ u '' D \ J; rw [hηt]; exact ⟨hxD, hxJ⟩)
  have hab : a < b := hat.trans htb
  have hIcc : Icc a b ⊆ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨ha0.trans hr.1, hr.2.trans hb1⟩
  have hIoo : Ioo a b ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self.trans hIcc
  have hclosed : ∀ r ∈ Icc a b, v (η r) ∈ u '' D := by
    intro r hr
    have hrcl : r ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hr
    have hcl := ((hc r (hIcc hr)).mono hIoo).mem_closure_image hrcl
    have hsub : (v ∘ η) '' Ioo a b ⊆ u '' D := by
      rintro z ⟨s, hs, rfl⟩
      exact (hinside hs).1
    exact closure_minimal hsub hDc hcl
  let C := η '' Icc a b
  have hηab : IsPLHomeomorphOn η (Icc a b) C :=
    hη.restrict (isPLBall_Icc hab).isPolyhedron hIcc
  have hCA : C ⊆ A := (image_mono hIcc).trans hη.image_eq.subset
  have hC : IsPolyhedron C := ((isPLBall_Icc hab).of_isPLHomeomorphOn hηab).isPolyhedron
  have hCD : v '' C ⊆ u '' D := by
    rintro _ ⟨z, ⟨r, hr, rfl⟩, rfl⟩
    exact hclosed r hr
  let g := Function.invFunOn u P
  have hleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn g u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hcomp : IsPLHomeomorphOn (g ∘ v) C ((g ∘ v) '' C) :=
    (hv.mono_of_polyhedron hC (hCA.trans hAQ)).isPLHomeomorphOn_invFunOn_comp hC hu
      (hCD.trans (image_mono hDP))
  have hval : ∀ z ∈ C, u (g (v z)) = v z :=
    fun z hz => hright (image_mono hDP (hCD ⟨z, hz, rfl⟩))
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints
    (by norm_num : (0 : ℝ) < 1) hab
  let γ := (g ∘ v) ∘ η ∘ φ
  have hγ : IsPLHomeomorphOn γ (Icc 0 1) ((g ∘ v) '' C) :=
    (hφ.trans hηab).trans hcomp
  have hγ0 : γ 0 = g (v (η a)) := by simp only [γ, Function.comp_apply, hφ0]
  have hγ1 : γ 1 = g (v (η b)) := by simp only [γ, Function.comp_apply, hφ1]
  have haC : η a ∈ C := ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
  have hbC : η b ∈ C := ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
  have h0J : u (γ 0) ∈ J := by rw [hγ0, hval _ haC]; exact haJ
  have h1J : u (γ 1) ∈ J := by rw [hγ1, hval _ hbC]; exact hbJ
  refine ⟨(g ∘ v) '' C, γ, hγ, ?_, ?_, h0J, h1J, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hCD ⟨y, hy, rfl⟩
    change g (v y) ∈ D
    rw [← hzy, hleft (hDP hz)]
    exact hz
  · rintro z ⟨y, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hCA hr, (hval r hr).symm⟩
  · apply Subset.antisymm
    · rintro z ⟨⟨y, ⟨r, hr, rfl⟩, rfl⟩, hzJ⟩
      by_cases hra : r = a
      · exact Or.inl (by rw [hra]; exact hγ0.symm)
      by_cases hrb : r = b
      · exact Or.inr (by rw [hrb]; exact hγ1.symm)
      have hr' : r ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hr.1 (Ne.symm hra), lt_of_le_of_ne hr.2 hrb⟩
      have hrJ : (v ∘ η) r ∈ J := by
        change u (g (v (η r))) ∈ J at hzJ
        rwa [hval _ ⟨r, hr, rfl⟩] at hzJ
      exact ((hinside hr').2 hrJ).elim
    · intro z hz
      refine ⟨(pair_subset (hγ.bijOn.mapsTo (by norm_num))
        (hγ.bijOn.mapsTo (by norm_num))) hz, ?_⟩
      rcases hz with rfl | rfl
      · exact h0J
      · exact h1J

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_model_circle_crosscut_ending_on_boundary_arc
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {u v : E3 → M} {P Q D B R : Set E3} {T : Set M} {β : ℝ → E3}
    (hu : IsPLHomeomorphInto 3 u P) (hv : IsPLHomeomorphInto 3 v Q)
    (hQ : IsPLSphere 1 Q) (hQT : v '' Q ⊆ T)
    (hD : IsPolyhedron D) (hDP : D ⊆ P)
    (hboundary : u '' D ∩ closure (T \ u '' D) = u '' (B ∪ R))
    (hβ : IsPLHomeomorphOn β (Icc 0 1) B) (hBP : B ⊆ P) (hRP : R ⊆ P)
    (hBR : B ∩ R = {β 0, β 1})
    (hrel : Disjoint (v '' Q) (u '' B) ∨ u '' B ⊆ v '' Q)
    (hfinite : (v '' Q ∩ u '' R).Finite) (hnot : ¬ v '' Q ⊆ u '' D)
    (hmeet : (v '' Q ∩ (u '' D \ u '' (B ∪ R))).Nonempty) :
    ∃ (A : Set E3) (α : ℝ → E3), IsPLHomeomorphOn α (Icc 0 1) A ∧
      u '' A ⊆ v '' Q ∧ A ⊆ D ∧
      A ∩ (B ∪ R) = {α 0, α 1} ∧ ({α 0, α 1} : Set E3) ⊆ R := by
  classical
  obtain ⟨x, ⟨z, hzQ, hzx⟩, hxD, hxJ⟩ := hmeet
  have hDc : IsClosed (u '' D) :=
    (hD.isCompact.image_of_continuousOn (hu.continuousOn.mono hDP)).isClosed
  have hsource : ∃ (C : Set E3) (η : ℝ → E3), IsPLHomeomorphOn η (Icc 0 1) C ∧
      C ⊆ Q ∧ x ∈ v '' C ∧ (v '' C ∩ u '' (B ∪ R)) ⊆ u '' R ∧
      (v (η 0) ∈ u '' (B ∪ R) ∨ v (η 0) ∉ u '' D) ∧
      (v (η 1) ∈ u '' (B ∪ R) ∨ v (η 1) ∉ u '' D) := by
    rcases hrel with hdis | hBF
    · obtain ⟨K, hK, hKeq⟩ := continuousOn_iff_isClosed.mp hv.continuousOn _ hDc
      have hnotK : ¬ Q ⊆ K := by
        intro hQK
        apply hnot
        rintro y ⟨r, hr, rfl⟩
        exact (hKeq.symm.subset ⟨hQK hr, hr⟩).1
      obtain ⟨C, η, hη, hCQ, hzC, hη0, hη1⟩ :=
        exists_arc_through_point_with_endpoints_outside hQ hK hnotK hzQ
      refine ⟨C, η, hη, hCQ, ⟨z, hzC, hzx⟩, ?_, Or.inr ?_, Or.inr ?_⟩
      · rintro y ⟨hyC, hy⟩
        rw [image_union] at hy
        exact hy.resolve_left fun hyB => disjoint_left.mp hdis (image_mono hCQ hyC) hyB
      · intro h
        exact hη0 (hKeq.subset ⟨h, hCQ (hη.bijOn.mapsTo (by norm_num))⟩).1
      · intro h
        exact hη1 (hKeq.subset ⟨h, hCQ (hη.bijOn.mapsTo (by norm_num))⟩).1
    · let g := Function.invFunOn v Q
      let K := (g ∘ u) '' B
      have hBpoly : IsPolyhedron B :=
        ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hβ).isPolyhedron
      have hcomp : IsPLHomeomorphOn (g ∘ u) B K :=
        (hu.mono_of_polyhedron hBpoly hBP).isPLHomeomorphOn_invFunOn_comp hBpoly hv hBF
      have hright : RightInvOn g v (v '' Q) := hv.injOn.bijOn_image.invOn_invFunOn.2
      have hKQ : K ⊆ Q := by
        rintro y ⟨r, hr, rfl⟩
        exact hv.injOn.bijOn_image.surjOn.mapsTo_invFunOn (hBF ⟨r, hr, rfl⟩)
      have hval : ∀ r ∈ B, v (g (u r)) = u r :=
        fun r hr => hright (hBF ⟨r, hr, rfl⟩)
      have hβ0 : v (((g ∘ u) ∘ β) 0) = u (β 0) :=
        hval _ (hβ.bijOn.mapsTo (by norm_num))
      have hβ1 : v (((g ∘ u) ∘ β) 1) = u (β 1) :=
        hval _ (hβ.bijOn.mapsTo (by norm_num))
      have hKimage : v '' K = u '' B := by
        rw [image_image]
        exact image_congr fun r hr => hval r hr
      obtain ⟨C, η, hη, hη0, hη1, hcover, hinter⟩ :=
        exists_complementary_arc_of_isPLSphere_one hQ (hβ.trans hcomp) hKQ
      have hCQ : C ⊆ Q := subset_union_right.trans hcover.subset
      have hzC : z ∈ C := (hcover.symm.subset hzQ).resolve_left fun hzK =>
        hxJ ((image_mono subset_union_left) (hKimage ▸ ⟨z, hzK, hzx⟩))
      have hBC : u '' B ∩ v '' C = {u (β 0), u (β 1)} := by
        rw [← hKimage, ← hv.injOn.image_inter hKQ hCQ, hinter, image_pair, hβ0, hβ1]
      have hendsR : ({u (β 0), u (β 1)} : Set M) ⊆ u '' R := by
        rw [← image_pair]
        exact image_mono (hBR.symm.subset.trans inter_subset_right)
      refine ⟨C, η, hη, hCQ, ⟨z, hzC, hzx⟩, ?_, Or.inl ?_, Or.inl ?_⟩
      · rintro y ⟨hyC, hy⟩
        rw [image_union] at hy
        exact hy.elim (fun hyB => hendsR (hBC.subset ⟨hyB, hyC⟩)) id
      · rw [hη0, hβ0]
        exact image_mono subset_union_right (hendsR (by simp))
      · rw [hη1, hβ1]
        exact image_mono subset_union_right (hendsR (by simp))
  obtain ⟨C, η, hη, hCQ, hxC, hCJ, h0, h1⟩ := hsource
  have hCfin : (v '' C ∩ u '' (B ∪ R)).Finite := hfinite.subset fun y hy =>
    ⟨image_mono hCQ hy.1, hCJ hy⟩
  obtain ⟨A, α, hα, hAD, hAC, hα0, hα1, hAL⟩ :=
    exists_model_subarc_of_finite_boundary_intersection hu hv hη hCQ
      ((image_mono hCQ).trans hQT) hD hDP hboundary hCfin h0 h1 ⟨x, hxC, hxD, hxJ⟩
  have hAP : A ⊆ P := hAD.trans hDP
  have hαR : ({α 0, α 1} : Set E3) ⊆ R := by
    intro y hy
    have hyA := (pair_subset (hα.bijOn.mapsTo (by norm_num))
      (hα.bijOn.mapsTo (by norm_num))) hy
    have huyJ : u y ∈ u '' (B ∪ R) := by
      rcases hy with rfl | rfl
      · exact hα0
      · exact hα1
    have huyR := hCJ ⟨hAC ⟨y, hyA, rfl⟩, huyJ⟩
    obtain ⟨z, hz, hzy⟩ := huyR
    exact hu.injOn (hRP hz) (hAP hyA) hzy ▸ hz
  refine ⟨A, α, hα, hAC.trans (image_mono hCQ), hAD, ?_, hαR⟩
  apply Subset.antisymm
  · rintro y ⟨hyA, hy⟩
    exact hAL.subset ⟨hyA, ⟨y, hy, rfl⟩⟩
  · intro y hy
    exact ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
      (hα.bijOn.mapsTo (by norm_num))) hy, Or.inr (hαR hy)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
