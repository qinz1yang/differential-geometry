module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Collapse.EdgeDisk

theorem isCompact_of_weak_limit_replacement {M ι : Type*} [TopologicalSpace M] [CompactSpace M]
    [Finite ι] {S K : Set M} (hK : IsClosed K) (hSK : S ⊆ K) (v u : ι → M → ℝ)
    (hv : ∀ i, Continuous (v i)) (hu : ∀ i, Continuous (u i)) (R c : ι → ℝ)
    (hwit : ∀ x ∈ S, ∃ i, v i x = R i ∧ |u i x| < c i)
    (hrepl : ∀ x ∈ K, ∀ i, v i x = R i → |u i x| ≤ c i → x ∈ S) : IsCompact S := by
  have heq : S = K ∩ ⋃ i, {x | v i x = R i ∧ |u i x| ≤ c i} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, h1, h2⟩ := hwit x hx
      exact ⟨hSK hx, mem_iUnion.mpr ⟨i, h1, h2.le⟩⟩
    · rintro ⟨hxK, hx⟩
      obtain ⟨i, h1, h2⟩ := mem_iUnion.mp hx
      exact hrepl x hxK i h1 h2
  have hclosed : IsClosed (K ∩ ⋃ i, {x | v i x = R i ∧ |u i x| ≤ c i}) :=
    hK.inter (isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (hv i) continuous_const).inter (isClosed_le (hu i).abs continuous_const))
  rw [heq]
  exact hclosed.isCompact

theorem isCompact_image_of_weak_limit_replacement {M B ι : Type*} [TopologicalSpace M]
    [CompactSpace M] [TopologicalSpace B] [Finite ι] {S K : Set M} (hK : IsClosed K) (hSK : S ⊆ K)
    (v u : ι → M → ℝ) (hv : ∀ i, Continuous (v i)) (hu : ∀ i, Continuous (u i)) (R c : ι → ℝ)
    (hwit : ∀ x ∈ S, ∃ i, v i x = R i ∧ |u i x| < c i)
    (hrepl : ∀ x ∈ K, ∀ i, v i x = R i → |u i x| ≤ c i → x ∈ S) {f : M → B} (hf : Continuous f) :
    IsCompact S ∧ IsCompact (f '' S) := by
  have hS := isCompact_of_weak_limit_replacement hK hSK v u hv hu R c hwit hrepl
  exact ⟨hS, hS.image hf⟩

theorem relativeRemoval_union_inter {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    (hA : IsClosed A) :
    A ∪ (interior A)ᶜ = univ ∧ A ∩ (interior A)ᶜ = frontier A ∧ IsClosed (interior A)ᶜ ∧
      Disjoint (interior A) (interior (interior A)ᶜ) := by
  refine ⟨?_, ?_, isOpen_interior.isClosed_compl, ?_⟩
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · exact Or.inr fun hxi => hx (interior_subset hxi)
  · rw [hA.frontier_eq]
    rfl
  · rw [interior_compl]
    exact disjoint_compl_right.mono_left subset_closure

theorem relativeRemoval_saturated {Y Z : Type*} [TopologicalSpace Y] (f : Y → Z) {A : Set Y}
    {A' P : Set Z} (hA : A = f ⁻¹' A') (hint : interior A = A ∩ f ⁻¹' P) :
    (interior A)ᶜ = f ⁻¹' (A' ∩ P)ᶜ := by
  rw [hint, hA, ← preimage_inter, preimage_compl]

end DifferentialGeometry.Geometry.Collapse.EdgeDisk
