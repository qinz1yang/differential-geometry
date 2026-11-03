module

public import Mathlib.Topology.Constructions

@[expose] public section

set_option autoImplicit false

open Set Function

namespace DifferentialGeometry.Topology

theorem frontier_image_subset_image_frontier_of_isClosedMap
    {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {p : X → B}
    (_hcont : Continuous p) (hp : IsClosedMap p) (hsurj : Surjective p)
    {M : Set X} (hM : IsClosed M) (hsat : p ⁻¹' (p '' M) = M) :
    frontier (p '' M) ⊆ p '' frontier M := by
  intro b hb
  have hclosed : IsClosed (p '' M) := hp M hM
  have hbM : b ∈ p '' M := by
    rw [← hclosed.closure_eq]
    exact hb.1
  obtain ⟨x, hxM, rfl⟩ := hbM
  by_contra hnot
  have hno : ∀ y, p y = p x → y ∉ frontier M := by
    intro y hy hyf
    exact hnot ⟨y, hyf, hy⟩
  have hxInt : x ∈ interior M :=
    (mem_interior_iff_notMem_frontier hxM).2 (hno x rfl)
  have hpre : p ⁻¹' {p x} ⊆ interior M := by
    intro y hy
    have hyM : y ∈ M := by
      rw [← hsat]
      exact ⟨x, hxM, hy.symm⟩
    exact (mem_interior_iff_notMem_frontier hyM).2 (hno y hy)
  have hC : IsClosed (p '' (interior M)ᶜ) := hp _ isOpen_interior.isClosed_compl
  have hxC : p x ∉ p '' (interior M)ᶜ := by
    rintro ⟨y, hy, hyx⟩
    exact hy (hpre hyx)
  have hbInt : p x ∈ interior (p '' M) := by
    refine mem_interior.2 ⟨(p '' (interior M)ᶜ)ᶜ, ?_, hC.isOpen_compl, hxC⟩
    intro y hy
    obtain ⟨z, rfl⟩ := hsurj y
    by_cases hz : z ∈ interior M
    · exact ⟨z, interior_subset hz, rfl⟩
    · exact False.elim (hy ⟨z, hz, rfl⟩)
  exact hb.2 hbInt

end DifferentialGeometry.Topology
