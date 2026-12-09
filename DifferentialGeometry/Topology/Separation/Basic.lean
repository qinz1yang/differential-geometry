module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Closure
public import DifferentialGeometry.Topology.Sets.Closure

public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

open Set

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]

theorem exists_slab_separation {Rt : Set X} (hRt : IsClosed Rt) {A O S : ι → Set X}
    (hA : ∀ b, IsClosed (A b)) (hO : ∀ b, IsOpen (O b)) (hAO : ∀ b, A b ⊆ O b ∪ S b)
    (hRO : ∀ b, Rt ∩ O b ⊆ A b) (hfr : ∀ x ∈ Rt, x ∉ interior Rt → ∃ b, x ∈ A b ∩ O b) :
    IsOpen (Rt \ ⋃ b, A b) ∧ IsClosed (Rt \ ⋃ b, O b) ∧ Rt \ ⋃ b, O b ⊆ interior Rt ∧
      Rt \ ⋃ b, A b ⊆ interior (Rt \ ⋃ b, O b) ∧
      closure (Rt \ ⋃ b, A b) ⊆ (Rt \ ⋃ b, A b) ∪ ⋃ b, S b := by
  have hUint : Rt \ ⋃ b, A b ⊆ interior Rt := by
    rintro x ⟨hxR, hxA⟩
    by_contra hx
    obtain ⟨b, hb⟩ := hfr x hxR hx
    exact hxA (mem_iUnion.2 ⟨b, hb.1⟩)
  have hUopen : IsOpen (Rt \ ⋃ b, A b) := by
    have : Rt \ ⋃ b, A b = interior Rt \ ⋃ b, A b := by
      ext x
      exact ⟨fun h => ⟨hUint h, h.2⟩, fun h => ⟨interior_subset h.1, h.2⟩⟩
    rw [this]
    exact isOpen_interior.sdiff (isClosed_iUnion_of_finite hA)
  have hKclosed : IsClosed (Rt \ ⋃ b, O b) := hRt.sdiff (isOpen_iUnion hO)
  have hKint : Rt \ ⋃ b, O b ⊆ interior Rt := by
    rintro x ⟨hxR, hxO⟩
    by_contra hx
    obtain ⟨b, hb⟩ := hfr x hxR hx
    exact hxO (mem_iUnion.2 ⟨b, hb.2⟩)
  have hUK : Rt \ ⋃ b, A b ⊆ Rt \ ⋃ b, O b := by
    rintro u ⟨huR, huA⟩
    refine ⟨huR, fun huO => ?_⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 huO
    exact huA (mem_iUnion.2 ⟨b, hRO b ⟨huR, hb⟩⟩)
  refine ⟨hUopen, hKclosed, hKint, interior_maximal hUK hUopen, ?_⟩
  intro x hx
  have hxR : x ∈ Rt := closure_minimal (fun u hu => by exact hu.1) hRt hx
  by_cases hxU : x ∈ Rt \ ⋃ b, A b
  · exact Or.inl hxU
  · right
    obtain ⟨b, hxA⟩ := mem_iUnion.1 (by_contra fun h => hxU ⟨hxR, h⟩ : x ∈ ⋃ b, A b)
    by_cases hxS : x ∈ S b
    · exact mem_iUnion.2 ⟨b, hxS⟩
    · have hxO : x ∈ O b := (hAO b hxA).resolve_right hxS
      obtain ⟨u, huO, huU⟩ := mem_closure_iff.1 hx (O b) (hO b) hxO
      exact absurd (mem_iUnion.2 ⟨b, hRO b ⟨huU.1, huO⟩⟩) huU.2

theorem not_mem_closure_of_open_neg (S : X → ℝ)
    {O B : Set X} (hO : IsOpen O) (hneg : ∀ x ∈ O, S x < 0) (hB : ∀ p ∈ B, 1 / 2 ≤ S p)
    {x : X} (hx : x ∈ O) : x ∉ closure B := by
  exact Set.not_mem_closure_of_isOpen_of_lt_of_le (S := S) (O := O) (B := B)
    (a := 0) (b := 1 / 2) hO (by norm_num) hneg hB hx

theorem not_mem_closure_of_open_neg_nonneg (S : X → ℝ)
    {O B : Set X} (hO : IsOpen O) (hneg : ∀ x ∈ O, S x < 0) (hB : ∀ p ∈ B, 0 ≤ S p)
    {x : X} (hx : x ∈ O) : x ∉ closure B := by
  exact Set.not_mem_closure_of_isOpen_of_lt_of_le (S := S) (O := O) (B := B)
    (a := 0) (b := 0) hO le_rfl hneg hB hx

end DifferentialGeometry.Topology
