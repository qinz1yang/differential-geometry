module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section

open Set

namespace IsCompact

theorem exists_subset_closed_interval_prod
    {X : Type*} [TopologicalSpace X] {S : Set (ℝ × X)} (hS : IsCompact S)
    {a c : ℝ} {W : Set X} (hSW : S ⊆ Ioo a c ×ˢ W) :
    ∃ a' c' : ℝ, ∃ K : Set X, a < a' ∧ c' < c ∧ IsCompact K ∧ K ⊆ W ∧
      S ⊆ Icc a' c' ×ˢ K := by
  obtain ⟨a', haa, ha'⟩ := hS.exists_forall_le' continuous_fst.continuousOn
    (fun z hz => (hSW hz).1.1)
  obtain ⟨c', hcc, hc'⟩ := hS.exists_forall_le' (α := ℝᵒᵈ) continuous_fst.continuousOn
    (fun z hz => (hSW hz).1.2)
  refine ⟨a', c', Prod.snd '' S, haa, hcc, hS.image continuous_snd, ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    exact (hSW hz).2
  · intro z hz
    exact ⟨⟨ha' z hz, hc' z hz⟩, mem_image_of_mem _ hz⟩

theorem exists_subset_prod_Icc_of_subset_prod_Ioo
    {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [LinearOrder T] [DenselyOrdered T] [ClosedIicTopology T] [ClosedIciTopology T]
    {C : Set (X × T)} {W : Set X} {a c : T}
    (hC : IsCompact C) (hne : C.Nonempty) (hCW : C ⊆ W ×ˢ Ioo a c) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ W ∧
      ∃ a' c' : T, a < a' ∧ a' < c' ∧ c' < c ∧ C ⊆ K ×ˢ Icc a' c' := by
  obtain ⟨zmin, hzmin, hmin⟩ := hC.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨zmax, hzmax, hmax⟩ := hC.exists_isMaxOn hne continuous_snd.continuousOn
  obtain ⟨a', haa', ha'min⟩ := exists_between (hCW hzmin).2.1
  obtain ⟨c', hmaxc', hc'c⟩ := exists_between (hCW hzmax).2.2
  refine ⟨Prod.fst '' C, hC.image continuous_fst, ?_, a', c', haa', ?_, hc'c, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    exact (hCW hz).1
  · exact (ha'min.trans_le (hmin hzmax)).trans hmaxc'
  · intro z hz
    exact ⟨⟨z, hz, rfl⟩, ha'min.le.trans (hmin hz),
      (hmax hz).trans hmaxc'.le⟩

theorem exists_subset_prod_Icc_of_subset_prod_Ici
    {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [LinearOrder T] [ClosedIciTopology T] {a : T} {A : Set (X × Ici a)}
    (hA : IsCompact A) :
    ∃ (J : Set X) (c : T), IsCompact J ∧ a ≤ c ∧
      (∀ z ∈ A, z.1 ∈ J ∧ (z.2 : T) ∈ Icc a c) ∧
      ∃ embed : A → ↥(J ×ˢ Icc a c), Continuous embed ∧
        ∀ z : A, (embed z).1 = (z.1.1, (z.1.2 : T)) := by
  have : Nonempty T := ⟨a⟩
  let time : X × Ici a → T := fun z => z.2
  have htime : Continuous time := continuous_subtype_val.comp continuous_snd
  obtain ⟨C, hC⟩ := (hA.image htime).bddAbove
  let c := max a C
  let J : Set X := Prod.fst '' A
  have hJ : IsCompact J := hA.image continuous_fst
  have hcontain : ∀ z ∈ A, z.1 ∈ J ∧ (z.2 : T) ∈ Icc a c := by
    intro z hz
    exact ⟨⟨z, hz, rfl⟩, z.2.property, (hC ⟨z, hz, rfl⟩).trans (le_max_right _ _)⟩
  let embed : A → ↥(J ×ˢ Icc a c) :=
    fun z => ⟨(z.1.1, (z.1.2 : T)), hcontain z.1 z.2⟩
  have hembed : Continuous embed :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk
        (fun z : A => hcontain z.1 z.2)
  exact ⟨J, c, hJ, le_max_left _ _, hcontain, embed, hembed, fun _ => rfl⟩

end IsCompact
