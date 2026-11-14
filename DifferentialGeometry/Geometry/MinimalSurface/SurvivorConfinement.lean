module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.MinimalSurface

variable {X : Type*} [TopologicalSpace X]

theorem range_subset_of_separation (v : C(closedDisk, X)) {S U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hsep : ∀ x, x ∉ S → x ∈ U ∪ V)
    (hS : ∀ ζ, v ζ ∉ S) {ζ₀ : closedDisk} (hζ₀ : v ζ₀ ∈ U) : range v ⊆ U := by
  refine (isPreconnected_range v.continuous).subset_left_of_subset_union hU hV hUV ?_
    ⟨v ζ₀, ⟨ζ₀, rfl⟩, hζ₀⟩
  rintro _ ⟨ζ, rfl⟩
  exact hsep _ (hS ζ)

theorem exists_boundary_mem_of_weakTrace {γ : freeLoop X} {v : C(closedDisk, X)}
    (htr : DiskWeakJordanTrace γ v) {U : Set X} (hγ : ∀ θ, γ θ ∈ U) :
    ∃ ζ₀ : closedDisk, v ζ₀ ∈ U := by
  obtain ⟨σ, -, hσ⟩ := htr
  refine ⟨diskBoundary 0, ?_⟩
  have h : diskTrace v 0 = γ (σ 0) := congrArg (fun c : freeLoop X => c 0) hσ
  change diskTrace v 0 ∈ U
  rw [h]
  exact hγ _

theorem confined_in_survivor_of_neck_exclusion {ι : Type*} (v : C(closedDisk, X))
    (N : ι → Set X) (Z : ι → X → ℝ) {U V K₀ : Set X} {γ : freeLoop X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hsep : ∀ x, (∀ b, ¬ (x ∈ N b ∧ Z b x = 0)) → x ∈ U ∪ V) (hUK : U ⊆ K₀)
    (hγ : ∀ θ, γ θ ∈ U) (htr : DiskWeakJordanTrace γ v)
    (hNK : ∀ b, ∀ ζ : closedDisk, ¬ (v ζ ∈ N b ∧ Z b (v ζ) = 0)) : range v ⊆ K₀ := by
  obtain ⟨ζ₀, hζ₀⟩ := exists_boundary_mem_of_weakTrace htr hγ
  have hS : ∀ ζ, v ζ ∉ {x | ∃ b, x ∈ N b ∧ Z b x = 0} := by
    rintro ζ ⟨b, hb⟩
    exact hNK b ζ hb
  have hsep' : ∀ x, x ∉ {x | ∃ b, x ∈ N b ∧ Z b x = 0} → x ∈ U ∪ V := fun x hx =>
    hsep x fun b hb => hx ⟨b, hb⟩
  exact (range_subset_of_separation v hU hV hUV hsep' hS hζ₀).trans hUK

end DifferentialGeometry.Geometry.MinimalSurface
