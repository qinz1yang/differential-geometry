module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_measurable_disjoint_injOn_cover
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y]
    {U : Set X} (hU : MeasurableSet U) {f : X → Y}
    (hloc : IsLocalHomeomorphOn f U) :
    ∃ P : ℕ → Set X,
      (∀ n, MeasurableSet (P n)) ∧
      Pairwise (Disjoint on P) ∧
      (⋃ n, P n) = U ∧
      ∀ n, Set.InjOn f (P n) := by
  classical
  by_cases hne : Nonempty X
  · let _ : Nonempty X := hne
    choose e he hFe using hloc
    let V : X → Set X := fun x =>
      if hx : x ∈ U then (e x hx).source else ∅
    have hVopen : ∀ x, IsOpen (V x) := by
      intro x
      by_cases hx : x ∈ U
      · simpa only [V, dite_eq_left hx] using (e x hx).open_source
      · simp only [V, dite_eq_right hx, isOpen_empty]
    have hxV : ∀ x (hx : x ∈ U), x ∈ V x := by
      intro x hx
      simpa only [V, dite_eq_left hx] using he x hx
    have hVinj : ∀ x, Set.InjOn f (V x) := by
      intro x
      by_cases hx : x ∈ U
      · simpa only [V, dite_eq_left hx, hFe x hx] using (e x hx).injOn
      · simp only [V, dite_eq_right hx, Set.injOn_empty]
    have hVnhds : ∀ x ∈ U, V x ∈ 𝓝[U] x := by
      intro x hx
      exact mem_nhdsWithin_of_mem_nhds ((hVopen x).mem_nhds (hxV x hx))
    obtain ⟨t, _htU, htc, hcover⟩ :=
      TopologicalSpace.countable_cover_nhdsWithin hVnhds
    let enum : ℕ → X := Set.enumerateCountable htc (Classical.arbitrary X)
    have ht_range : t ⊆ Set.range enum := by
      intro x hx
      simpa only [enum] using Set.subset_range_enumerate htc (Classical.arbitrary X) hx
    have hcoverV : U ⊆ ⋃ n, V (enum n) := by
      intro x hx
      rcases Set.mem_iUnion.mp (hcover hx) with ⟨z, hz⟩
      rcases Set.mem_iUnion.mp hz with ⟨hzt, hxVz⟩
      rcases ht_range hzt with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, hn ▸ hxVz⟩
    let W : ℕ → Set X := fun n => V (enum n)
    let P : ℕ → Set X := fun n => U ∩ disjointed W n
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · intro n
      exact hU.inter
        (MeasurableSet.disjointed
          (fun k => (hVopen (enum k)).measurableSet) n)
    · exact (disjoint_disjointed W).mono fun _ _ hij =>
        hij.mono inter_subset_right inter_subset_right
    · change (⋃ n, U ∩ disjointed W n) = U
      rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_left]
      simpa only [W] using hcoverV
    · intro n
      exact (hVinj (enum n)).mono
        (inter_subset_right.trans (disjointed_subset W n))
  · refine ⟨fun _ => ∅, ?_, ?_, ?_, ?_⟩
    · intro n
      exact MeasurableSet.empty
    · intro i j _
      simp
    · have hUempty : U = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => hne ⟨x⟩
      simp only [Set.iUnion_empty, hUempty]
    · intro n
      simp

end DifferentialGeometry.Topology

end
