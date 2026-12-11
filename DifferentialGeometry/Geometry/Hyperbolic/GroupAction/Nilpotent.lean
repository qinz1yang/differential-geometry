module

public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Nilpotent
public import DifferentialGeometry.Topology.Algebra.Group.FiniteOrbit

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Hyperboloid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[instance_reducible]
private def boundaryMulAction {G : Type*} [Group G]
    (φ : G →* (Hyperboloid E ≃ᵢ Hyperboloid E)) :
    MulAction G (Metric.sphere (0 : E) 1) where
  smul g ξ := boundaryHomeomorph (φ g) ξ
  one_smul ξ := by
    change boundaryHomeomorph (φ 1) ξ = ξ
    rw [map_one]
    change boundaryHomeomorph (IsometryEquiv.refl (Hyperboloid E)) ξ = ξ
    rw [boundaryHomeomorph_refl]
    rfl
  mul_smul g h ξ := by
    change boundaryHomeomorph (φ (g * h)) ξ = _
    rw [map_mul]
    change boundaryHomeomorph ((φ h).trans (φ g)) ξ = _
    rw [boundaryHomeomorph_trans]
    rfl

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem exists_finite_boundary_orbit_of_isNilpotent_of_finiteIndex
    {G : Type*} [Group G] (φ : G →* (Hyperboloid E ≃ᵢ Hyperboloid E))
    (hφ : Function.Injective φ)
    (H : Subgroup G) [H.FiniteIndex] [Group.IsNilpotent H]
    (hfree : ∀ h : H, h ≠ 1 → ∀ x : Hyperboloid E, φ h x ≠ x) :
    ∃ ξ : Metric.sphere (0 : E) 1,
      (Set.range (fun g : G => boundaryHomeomorph (φ g) ξ)).Finite := by
  classical
  let K := H.map φ
  let e : H ≃* K := H.equivMapOfInjective φ hφ
  let _ : Group.IsNilpotent K := (Group.isNilpotent_congr e).mp inferInstance
  have hfreeK : ∀ k : K, k ≠ 1 → ∀ x : Hyperboloid E,
      (k : Hyperboloid E ≃ᵢ Hyperboloid E) x ≠ x := by
    intro k hk x
    have hk' : (k : Hyperboloid E ≃ᵢ Hyperboloid E) ∈ K := k.property
    obtain ⟨h, hh, hval⟩ := hk'
    rw [← hval]
    exact hfree ⟨h, hh⟩ (by
      intro h1
      apply hk
      apply Subtype.ext
      have hh1 : h = 1 := congrArg Subtype.val h1
      rw [← hval, hh1, map_one]
      rfl) x
  obtain ⟨ξ, hξ⟩ := exists_boundary_orbit_encard_le_two_of_isNilpotent K hfreeK
  let _ : MulAction G (Metric.sphere (0 : E) 1) := boundaryMulAction φ
  refine ⟨ξ, ?_⟩
  have hH : (MulAction.orbit H ξ).Finite := by
    apply (Set.finite_of_encard_le_coe hξ).subset
    rintro y ⟨h, rfl⟩
    exact ⟨e h, rfl⟩
  change (Set.range (fun g : G => boundaryHomeomorph (φ g) ξ)).Finite
  exact MulAction.finite_orbit_of_finiteIndex H ξ hH

end DifferentialGeometry.Geometry.Hyperbolic
