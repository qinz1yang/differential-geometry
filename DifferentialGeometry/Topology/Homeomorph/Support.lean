module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.Homeomorph

theorem image_eq_sdiff_union_of_eqOn_compl
    {X : Type*} [TopologicalSpace X] [T2Space X] (e : X ≃ₜ X) {K V D S : Set X}
    (hV : IsOpen V) (hKV : K ⊆ V) (he : EqOn e id Kᶜ)
    (hS : ∀ p, p ∈ K → (p ∈ e '' D ↔ p ∈ S)) :
    IsOpen (e '' V) ∧ K ⊆ e '' V ∧
      e '' D = (D \ interior K) ∪ (K ∩ S) ∧
      ∀ p, p ∉ K → (p ∈ e '' D ↔ p ∈ D) ∧
        (p ∈ interior (e '' D) ↔ p ∈ interior D) ∧
        (p ∈ frontier (e '' D) ↔ p ∈ frontier D) := by
  have hm (A : Set X) (p : X) : p ∈ e '' A ↔ e.symm p ∈ A :=
    Set.mem_image_equiv
  have hfix : EqOn e id (interior K)ᶜ := by
    simpa only [closure_compl] using he.closure e.continuous continuous_id
  have hout (D : Set X) (p : X) (hp : p ∉ interior K) :
      (p ∈ e '' D ↔ p ∈ D) ∧
      (p ∈ interior (e '' D) ↔ p ∈ interior D) ∧
      (p ∈ frontier (e '' D) ↔ p ∈ frontier D) := by
    have hh : e.symm p = p := by
      calc
        e.symm p = e.symm (e p) := congrArg e.symm (hfix hp).symm
        _ = p := e.symm_apply_apply p
    rw [← e.image_interior D, ← e.image_frontier D, hm D p,
      hm (interior D) p, hm (frontier D) p, hh]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  have hV' : K ⊆ e '' V := by
    intro p hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    by_cases hq : e.symm p ∈ K
    · exact hKV hq
    · have hh : e.symm p = p := by
        calc
          e.symm p = e (e.symm p) := (he hq).symm
          _ = p := e.apply_symm_apply p
      rw [hh]
      exact hKV hp
  have hEq : e '' D = (D \ interior K) ∪ (K ∩ S) := by
    ext p
    constructor
    · intro hp
      by_cases hpK : p ∈ K
      · exact Or.inr ⟨hpK, (hS p hpK).mp hp⟩
      · have hpI : p ∉ interior K := fun h => hpK (interior_subset h)
        exact Or.inl ⟨(hout D p hpI).1.mp hp, hpI⟩
    · rintro (⟨hpD, hpI⟩ | ⟨hpK, hpS⟩)
      · exact (hout D p hpI).1.mpr hpD
      · exact (hS p hpK).mpr hpS
  refine ⟨e.isOpenMap V hV, hV', hEq, ?_⟩
  intro p hp
  exact hout D p (fun h => hp (interior_subset h))

end DifferentialGeometry.Topology.Homeomorph

namespace Function.Injective

theorem image_iUnion_replacement_of_eqOn
    {X ι : Type*} {f : X → X} (hf : Injective f) (D : Set X) (N K A : ι → Set X)
    (hNK : ∀ i, N i ⊆ K i) (hfix : ∀ i, EqOn f id (K i)) :
    f '' ((D \ ⋃ i, N i) ∪ ⋃ i, K i ∩ A i) =
      (f '' D \ ⋃ i, N i) ∪ ⋃ i, K i ∩ A i := by
  have hN : f '' (⋃ i, N i) = ⋃ i, N i := by
    apply EqOn.image_eq_self
    intro p hp
    obtain ⟨i, hpi⟩ := mem_iUnion.mp hp
    exact hfix i (hNK i hpi)
  have hA : f '' (⋃ i, K i ∩ A i) = ⋃ i, K i ∩ A i := by
    apply EqOn.image_eq_self
    intro p hp
    obtain ⟨i, hpi, _⟩ := mem_iUnion.mp hp
    exact hfix i hpi
  rw [image_union, image_sdiff hf, hN, hA]

end Function.Injective
