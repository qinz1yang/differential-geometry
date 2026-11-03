module

public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Measure.Restrict

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MeasureTheory

theorem ae_restrict_of_locally_ae
    {X : Type*} [TopologicalSpace X] [HereditarilyLindelofSpace X]
    [MeasurableSpace X] {μ : Measure X} {Ω : Set X} (_hΩ : IsOpen Ω)
    {P : X → Prop}
    (h : ∀ x ∈ Ω, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ∀ᵐ y ∂μ.restrict U, P y) :
    ∀ᵐ y ∂μ.restrict Ω, P y := by
  classical
  choose U hUopen hxU hUsub hUae using h
  let V : Ω → Set X := fun x => U x x.2
  have hVopen : ∀ x, IsOpen (V x) := fun x => hUopen x x.2
  have hVcover : Ω ⊆ ⋃ x : Ω, V x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩
  obtain ⟨T, hT, hTcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
      V hVopen hVcover
  have hae : ∀ᵐ y ∂μ.restrict (⋃ x ∈ T, V x), P y :=
    (ae_restrict_biUnion_iff V hT P).2 fun x _ => hUae x x.2
  exact ae_restrict_of_ae_restrict_of_subset hTcover hae

end MeasureTheory

end
