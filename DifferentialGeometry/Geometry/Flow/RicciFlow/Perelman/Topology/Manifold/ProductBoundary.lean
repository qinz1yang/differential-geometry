module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold

open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {G : Type*} [TopologicalSpace G]
variable {I : ModelWithCorners ℝ E H}
variable {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

theorem boundary_prod_eq_ends [I.Boundaryless] :
    (I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1) =
      Set.prod univ ({0} : Set (Icc (0 : ℝ) 1)) ∪
        Set.prod univ ({1} : Set (Icc (0 : ℝ) 1)) := by
  rw [boundary_product I]
  ext q
  simp only [Set.prod, mem_ofPred_eq]
  simp only [mem_univ, true_and, mem_union, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    rcases h with h | h
    · left
      apply Subtype.ext
      simpa using congrArg Subtype.val h
    · right
      apply Subtype.ext
      simpa using congrArg Subtype.val h
  · intro h
    rcases h with h | h
    · left
      apply Subtype.ext
      simpa using congrArg Subtype.val h
    · right
      apply Subtype.ext
      simpa using congrArg Subtype.val h

theorem isPreconnected_prod_univ_zero [ConnectedSpace B] :
    IsPreconnected (Set.prod (univ : Set B) ({0} : Set (Icc (0 : ℝ) 1))) :=
  isPreconnected_univ.prod isPreconnected_singleton

theorem isPreconnected_prod_univ_one [ConnectedSpace B] :
    IsPreconnected (Set.prod (univ : Set B) ({1} : Set (Icc (0 : ℝ) 1))) :=
  isPreconnected_univ.prod isPreconnected_singleton

theorem prod_univ_zero_subset_boundary [I.Boundaryless] :
    Set.prod (univ : Set B) ({0} : Set (Icc (0 : ℝ) 1)) ⊆
      (I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1) := by
  intro q hq
  rw [boundary_prod_eq_ends]
  exact Or.inl hq

theorem prod_univ_one_subset_boundary [I.Boundaryless] :
    Set.prod (univ : Set B) ({1} : Set (Icc (0 : ℝ) 1)) ⊆
      (I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1) := by
  intro q hq
  rw [boundary_prod_eq_ends]
  exact Or.inr hq

theorem connectedComponentIn_boundary_prod_zero [I.Boundaryless] [ConnectedSpace B]
    (p : B) :
    connectedComponentIn ((I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1))
        (p, (0 : Icc (0 : ℝ) 1)) =
      Set.prod (univ : Set B) ({0} : Set (Icc (0 : ℝ) 1)) := by
  apply Set.Subset.antisymm
  · intro q hq
    have hqB : q ∈ (I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1) :=
      connectedComponentIn_subset _ _ hq
    rw [boundary_prod_eq_ends] at hqB
    rcases hqB with hq0 | hq1
    · exact hq0
    · exfalso
      let C : Set (B × Icc (0 : ℝ) 1) :=
        connectedComponentIn ((I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1))
          (p, (0 : Icc (0 : ℝ) 1))
      have hCsub : C ⊆ (I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1) :=
        connectedComponentIn_subset _ _
      have himgsub : Prod.snd '' C ⊆ ({0, 1} : Set (Icc (0 : ℝ) 1)) := by
        rintro _ ⟨z, hz, rfl⟩
        have hzB := hCsub hz
        rw [boundary_prod_eq_ends] at hzB
        rcases hzB with hz0 | hz1
        · exact Or.inl hz0.2
        · exact Or.inr hz1.2
      have hpre : IsPreconnected (Prod.snd '' C) :=
        isPreconnected_connectedComponentIn.image Prod.snd continuous_snd.continuousOn
      have hord : OrdConnected (Prod.snd '' C) := isPreconnected_iff_ordConnected.mp hpre
      have hzero : (0 : Icc (0 : ℝ) 1) ∈ Prod.snd '' C :=
        ⟨(p, 0), mem_connectedComponentIn (by
          rw [boundary_prod_eq_ends]
          exact Or.inl ⟨mem_univ p, rfl⟩), rfl⟩
      have hone : (1 : Icc (0 : ℝ) 1) ∈ Prod.snd '' C := ⟨q, hq, hq1.2⟩
      have hhalf : (⟨(1 : ℝ) / 2, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ Prod.snd '' C :=
        hord.out hzero hone ⟨by rw [Subtype.mk_le_mk]; norm_num, by rw [Subtype.mk_le_mk]; norm_num⟩
      have hcontr := himgsub hhalf
      simp only [mem_insert_iff, mem_singleton_iff] at hcontr
      rcases hcontr with hcontr | hcontr
      · have hv := congrArg Subtype.val hcontr
        norm_num at hv
      · have hv := congrArg Subtype.val hcontr
        norm_num at hv
  · intro q hq
    exact isPreconnected_prod_univ_zero.subset_connectedComponentIn
      (show (p, (0 : Icc (0 : ℝ) 1)) ∈
        Set.prod (univ : Set B) ({0} : Set (Icc (0 : ℝ) 1)) from ⟨mem_univ p, rfl⟩)
      prod_univ_zero_subset_boundary hq

theorem connectedComponentIn_boundary_prod_one [I.Boundaryless] [ConnectedSpace B]
    (p : B) :
    connectedComponentIn ((I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1))
        (p, (1 : Icc (0 : ℝ) 1)) =
      Set.prod (univ : Set B) ({1} : Set (Icc (0 : ℝ) 1)) := by
  apply Set.Subset.antisymm
  · intro q hq
    have hqB : q ∈ (I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1) :=
      connectedComponentIn_subset _ _ hq
    rw [boundary_prod_eq_ends] at hqB
    rcases hqB with hq0 | hq1
    · exfalso
      let C : Set (B × Icc (0 : ℝ) 1) :=
        connectedComponentIn ((I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1))
          (p, (1 : Icc (0 : ℝ) 1))
      have hCsub : C ⊆ (I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1) :=
        connectedComponentIn_subset _ _
      have himgsub : Prod.snd '' C ⊆ ({0, 1} : Set (Icc (0 : ℝ) 1)) := by
        rintro _ ⟨z, hz, rfl⟩
        have hzB := hCsub hz
        rw [boundary_prod_eq_ends] at hzB
        rcases hzB with hz0 | hz1
        · exact Or.inl hz0.2
        · exact Or.inr hz1.2
      have hpre : IsPreconnected (Prod.snd '' C) :=
        isPreconnected_connectedComponentIn.image Prod.snd continuous_snd.continuousOn
      have hord : OrdConnected (Prod.snd '' C) := isPreconnected_iff_ordConnected.mp hpre
      have hone : (1 : Icc (0 : ℝ) 1) ∈ Prod.snd '' C :=
        ⟨(p, 1), mem_connectedComponentIn (by
          rw [boundary_prod_eq_ends]
          exact Or.inr ⟨mem_univ p, rfl⟩), rfl⟩
      have hzero : (0 : Icc (0 : ℝ) 1) ∈ Prod.snd '' C := ⟨q, hq, hq0.2⟩
      have hhalf : (⟨(1 : ℝ) / 2, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ Prod.snd '' C :=
        hord.out hzero hone ⟨by rw [Subtype.mk_le_mk]; norm_num, by rw [Subtype.mk_le_mk]; norm_num⟩
      have hcontr := himgsub hhalf
      simp only [mem_insert_iff, mem_singleton_iff] at hcontr
      rcases hcontr with hcontr | hcontr
      · have hv := congrArg Subtype.val hcontr
        norm_num at hv
      · have hv := congrArg Subtype.val hcontr
        norm_num at hv
    · exact hq1
  · intro q hq
    exact isPreconnected_prod_univ_one.subset_connectedComponentIn
      (show (p, (1 : Icc (0 : ℝ) 1)) ∈
        Set.prod (univ : Set B) ({1} : Set (Icc (0 : ℝ) 1)) from ⟨mem_univ p, rfl⟩)
      prod_univ_one_subset_boundary hq

theorem eq_end_slice_of_connectedComponentIn_boundary_prod [I.Boundaryless] [ConnectedSpace B]
    {q : B × Icc (0 : ℝ) 1}
    (hq : q ∈ (I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1)) :
    connectedComponentIn ((I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1)) q =
        Set.prod (univ : Set B) ({0} : Set (Icc (0 : ℝ) 1)) ∨
      connectedComponentIn ((I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1)) q =
        Set.prod (univ : Set B) ({1} : Set (Icc (0 : ℝ) 1)) := by
  have hq' := hq
  rw [boundary_prod_eq_ends] at hq'
  rcases hq' with hq0 | hq1
  · left
    have hqeq : q = (q.1, (0 : Icc (0 : ℝ) 1)) := Prod.ext rfl hq0.2
    rw [hqeq]
    exact connectedComponentIn_boundary_prod_zero q.1
  · right
    have hqeq : q = (q.1, (1 : Icc (0 : ℝ) 1)) := Prod.ext rfl hq1.2
    rw [hqeq]
    exact connectedComponentIn_boundary_prod_one q.1

theorem modelBoundaryFace_prod_cases [I.Boundaryless] [ConnectedSpace B]
    (F : {C : Set (B × Icc (0 : ℝ) 1) //
      ∃ x ∈ (I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1),
        C = connectedComponentIn ((I.prod (𝓡∂ 1)).boundary (B × Icc (0 : ℝ) 1)) x}) :
    F.1 = Set.prod (univ : Set B) ({0} : Set (Icc (0 : ℝ) 1)) ∨
      F.1 = Set.prod (univ : Set B) ({1} : Set (Icc (0 : ℝ) 1)) := by
  obtain ⟨q, hq, hF⟩ := F.2
  rcases eq_end_slice_of_connectedComponentIn_boundary_prod hq with h | h
  · left
    rw [hF, h]
  · right
    rw [hF, h]

namespace Topology.Manifold

theorem isBoundaryPoint_prod_iff {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N]
    {J : ModelWithCorners ℝ F G} [J.Boundaryless] {m : M} {n : N} :
    (I.prod J).IsBoundaryPoint (m, n) ↔ I.IsBoundaryPoint m := by
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  change (m, n) ∉ (I.prod J).interior (M × N) ↔ m ∉ I.interior M
  rw [ModelWithCorners.interior_prod, J.interior_eq_univ, mem_prod]
  simp

end Topology.Manifold


theorem surjective_mfderiv_prod_snd {E F H K M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    (p : M × N) :
    Function.Surjective (mfderiv (I.prod J) J (Prod.snd : M × N → N) p) := by
  rw [mfderiv_snd]
  intro v
  exact ⟨(0, v), rfl⟩

end DifferentialGeometry
