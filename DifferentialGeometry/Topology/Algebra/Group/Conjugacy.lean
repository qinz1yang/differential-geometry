module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Notation

@[expose] public section

namespace DifferentialGeometry.Algebra.Group

theorem inv_mul_mem_centralizer_of_forall_conj_eq {G : Type*} [Group G] {Γ Λ : Subgroup G}
    (f : Γ ≃* Λ) {g₁ g₂ : G} (h₁ : ∀ γ : Γ, (f γ : G) = g₁ * γ * g₁⁻¹)
    (h₂ : ∀ γ : Γ, (f γ : G) = g₂ * γ * g₂⁻¹) :
    g₂⁻¹ * g₁ ∈ Subgroup.centralizer (Γ : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  have h : g₁ * x * g₁⁻¹ = g₂ * x * g₂⁻¹ := by
    have e₁ := h₁ ⟨x, hx⟩
    have e₂ := h₂ ⟨x, hx⟩
    rw [← e₁, ← e₂]
  calc x * (g₂⁻¹ * g₁) = g₂⁻¹ * (g₂ * x * g₂⁻¹) * g₁ := by group
    _ = g₂⁻¹ * (g₁ * x * g₁⁻¹) * g₁ := by rw [← h]
    _ = g₂⁻¹ * g₁ * x := by group

theorem eq_map_conj_of_forall_conj_eq {G : Type*} [Group G] {Γ Λ : Subgroup G}
    (f : Γ ≃* Λ) {g : G} (h : ∀ γ : Γ, (f γ : G) = g * γ * g⁻¹) :
    Λ = Subgroup.map (MulAut.conj g).toMonoidHom Γ := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hx
    refine ⟨f.symm ⟨x, hx⟩, (f.symm ⟨x, hx⟩).prop, ?_⟩
    have hx' := h (f.symm ⟨x, hx⟩)
    rw [MulEquiv.apply_symm_apply] at hx'
    exact hx'.symm
  · rintro ⟨y, hy, rfl⟩
    have hy' := h ⟨y, hy⟩
    rw [← hy']
    exact (f ⟨y, hy⟩).prop

end DifferentialGeometry.Algebra.Group
