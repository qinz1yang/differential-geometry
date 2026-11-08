module

public import DifferentialGeometry.Topology.Surface.Recognition.DiskFaceCountRow

@[expose] public section

set_option autoImplicit false

open Set Function Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Surface

open DifferentialGeometry.Topology

variable {Y ι C : Type*} [TopologicalSpace Y] [Fintype ι] [TopologicalSpace C] [T2Space C]
  [ChartedSpace (EuclideanHalfSpace 1) C] [IsManifold (𝓡∂ 1) ∞ C]

omit [Fintype ι] in
theorem sphere_two_disks [Finite ι] (φ : Y ≃ₜ SphereTwo) (h : ι → Disk 2 → Y)
    (hh : ∀ i, Continuous (h i)) (hinj : ∀ i, Injective (h i))
    (hdisj : Pairwise (Disjoint on fun i => range (h i)))
    (B : Set Y) (hBc : IsCompact B) (π : B → C) (hπ : Continuous π)
    (hloc : ∀ c : C, ∃ U ∈ 𝓝 c, ∃ e : π ⁻¹' U ≃ₜ U × Circle,
      ∀ x : π ⁻¹' U, ((e x).1 : C) = π x)
    (hcover : (⋃ i, range (h i)) ∪ B = univ)
    (hAB : (⋃ i, range (h i)) ∩ B = ⋃ i, h i '' diskSphere 2)
    (hbd : ⋃ i, h i '' diskSphere 2 = Subtype.val '' (π ⁻¹' (𝓡∂ 1).boundary C)) :
    ∃ i j : ι, i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧ range (h i) ∪ range (h j) ∪ B = univ := by
  cases nonempty_fintype ι
  have h2 := (disk_face_count_row h hh hinj hdisj B hBc π hπ hloc hcover hAB hbd).1 ⟨φ⟩
  classical
  have hN : Nat.card ι = 2 := by rw [Nat.card_eq_fintype_card, h2]
  obtain ⟨i, j, hij, hset⟩ := Nat.card_eq_two_iff.mp hN
  have hk : ∀ k, k = i ∨ k = j := fun k => by
    have : k ∈ ({i, j} : Set ι) := by rw [hset]; exact mem_univ k
    simpa using this
  refine ⟨i, j, hij, hk, ?_⟩
  have hU : (⋃ k, range (h k)) = range (h i) ∪ range (h j) := by
    ext p
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨k, hp⟩
      rcases hk k with rfl | rfl
      · exact Or.inl hp
      · exact Or.inr hp
    · rintro (hp | hp)
      · exact ⟨i, hp⟩
      · exact ⟨j, hp⟩
  rw [← hU]
  exact hcover

theorem card_dichotomy (h : ι → Disk 2 → Y)
    (hh : ∀ i, Continuous (h i)) (hinj : ∀ i, Injective (h i))
    (hdisj : Pairwise (Disjoint on fun i => range (h i)))
    (B : Set Y) (hBc : IsCompact B) (π : B → C) (hπ : Continuous π)
    (hloc : ∀ c : C, ∃ U ∈ 𝓝 c, ∃ e : π ⁻¹' U ≃ₜ U × Circle,
      ∀ x : π ⁻¹' U, ((e x).1 : C) = π x)
    (hcover : (⋃ i, range (h i)) ∪ B = univ)
    (hAB : (⋃ i, range (h i)) ∩ B = ⋃ i, h i '' diskSphere 2)
    (hbd : ⋃ i, h i '' diskSphere 2 = Subtype.val '' (π ⁻¹' (𝓡∂ 1).boundary C))
    (hY : Nonempty (Y ≃ₜ SphereTwo) ∨ Nonempty (Y ≃ₜ Circle × Circle)) :
    (Nonempty (Y ≃ₜ SphereTwo) ∧ Fintype.card ι = 2) ∨
      (Nonempty (Y ≃ₜ Circle × Circle) ∧ Fintype.card ι = 0) := by
  have hrow := disk_face_count_row h hh hinj hdisj B hBc π hπ hloc hcover hAB hbd
  rcases hY with hS | hT
  · exact Or.inl ⟨hS, hrow.1 hS⟩
  · exact Or.inr ⟨hT, hrow.2 hT⟩

end DifferentialGeometry.Topology.Surface
