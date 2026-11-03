module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_isOpen_superset_finite_inter_of_isCompact
    {X ι : Type*} [TopologicalSpace X] {F : ι → Set X} {C : Set X}
    (hlf : ∀ x ∈ C, ∃ U ∈ 𝓝 x, {i | (F i ∩ U).Nonempty}.Finite) (hC : IsCompact C) :
    ∃ U, IsOpen U ∧ C ⊆ U ∧ {i | (F i ∩ U).Nonempty}.Finite := by
  classical
  choose V hV hfin using hlf
  have hO : ∀ x : C, ∃ O : Set X, IsOpen O ∧ (x : X) ∈ O ∧ O ⊆ V x.1 x.2 := by
    intro x
    obtain ⟨O, hOV, hOp, hxO⟩ := mem_nhds_iff.mp (hV x.1 x.2)
    exact ⟨O, hOp, hxO, hOV⟩
  choose O hO hxO hOV using hO
  obtain ⟨t, hcover⟩ := hC.elim_nhds_subcover' (fun x hx => O ⟨x, hx⟩)
    (fun x hx => (hO ⟨x, hx⟩).mem_nhds (hxO ⟨x, hx⟩))
  refine ⟨⋃ x ∈ t, O x, isOpen_biUnion fun x _ => hO x, hcover, ?_⟩
  refine (t.finite_toSet.biUnion fun x hx => hfin x.1 x.2).subset ?_
  rintro i ⟨y, hyF, hyU⟩
  obtain ⟨x, hxt, hyO⟩ := mem_iUnion₂.mp hyU
  exact mem_iUnion₂.mpr ⟨x, hxt, ⟨y, hyF, hOV x hyO⟩⟩

theorem finite_setOf_inter_nonempty_of_isCompact_of_locallyFinite
    {Λ X : Type*} [TopologicalSpace X] {sc : Λ → Set X} {Y K : Set X}
    (hK : IsCompact K) (hKY : K ⊆ Y)
    (hLF : ∀ x ∈ Y, ∃ V ∈ 𝓝 x, {l | (sc l ∩ V).Nonempty}.Finite) :
    {l | (sc l ∩ K).Nonempty}.Finite := by
  obtain ⟨U, -, hKU, hfin⟩ :=
    exists_isOpen_superset_finite_inter_of_isCompact (F := sc) (C := K)
      (fun x hx => hLF x (hKY hx)) hK
  refine hfin.subset ?_
  rintro l ⟨y, hyS, hyK⟩
  exact ⟨y, hyS, hKU hyK⟩

end DifferentialGeometry.Topology
