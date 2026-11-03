module

public import DifferentialGeometry.Topology.InvarianceOfDomainManifold

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]

include E

theorem isOpen_range_of_continuous_injOn_open {U : Set M} (hU : IsOpen U)
    {f : U → N} (hf : Continuous f) (hinj : Function.Injective f) :
    IsOpen (range f) := by
  classical
  by_cases hne : U.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let g : M → N := Function.extend Subtype.val f (fun _ => f ⟨x₀, hx₀⟩)
    have hg (x : U) : g x.1 = f x :=
      Function.Injective.extend_apply Subtype.val_injective f _ x
    have hcont : ContinuousOn g U := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert hf using 1
      ext x
      exact hg x
    have hinj' : InjOn g U := by
      intro x hx y hy hxy
      have hx' : g x = f ⟨x, hx⟩ := hg ⟨x, hx⟩
      have hy' : g y = f ⟨y, hy⟩ := hg ⟨y, hy⟩
      have hfxy : f ⟨x, hx⟩ = f ⟨y, hy⟩ := hx'.symm.trans (hxy.trans hy')
      exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hfxy)
    have hopen : IsOpen (g '' U) :=
      isOpen_image_of_continuousOn_injOn (E := E) hU hcont hinj'
    have hrange : range f = g '' U := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, hg x⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, (hg ⟨x, hx⟩).symm⟩
    rwa [hrange]
  · have hUe : U = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hrange : range f = ∅ := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact hne ⟨x.1, hUe ▸ x.2⟩
      · intro hy
        exact hy.elim
    rw [hrange]
    exact isOpen_empty

end DifferentialGeometry.Topology
