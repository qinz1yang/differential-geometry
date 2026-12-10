module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Covering.DeckGroup
public import DifferentialGeometry.Topology.Manifold.Quotient

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {H : Type*} [TopologicalSpace H]
variable {G : Type*} [TopologicalSpace G]
variable {I : ModelWithCorners 𝕜 E H}
variable {J : ModelWithCorners 𝕜 F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
variable {n : ℕ∞ω}

theorem Topology.Covering.IsLocalDiffeomorph.contMDiff_of_comp_eq_self
    {p : M → N} (hp : IsLocalDiffeomorph I J n p)
    {φ : M → M} (hφ : Continuous φ) (hcomp : p ∘ φ = p) :
    ContMDiff I I n φ :=
  hp.contMDiff_of_continuous_of_comp hφ (by rw [hcomp]; exact hp.contMDiff) le_rfl

theorem coveringDeckGroup_contMDiff
    {p : M → N} (hp : IsLocalDiffeomorph I J n p)
    (γ : coveringDeckGroup p) :
    ContMDiff I I n (fun x : M => γ • x) :=
  DifferentialGeometry.Topology.Covering.IsLocalDiffeomorph.contMDiff_of_comp_eq_self hp γ.property.1 (by
    funext x
    exact coveringDeckGroup_map γ x)

noncomputable def coveringDeckGroupDiffeomorph
    {p : M → N} (hp : IsLocalDiffeomorph I J n p)
    (γ : coveringDeckGroup p) : M ≃ₘ^n⟮I, I⟯ M where
  toEquiv := γ.1
  contMDiff_toFun := coveringDeckGroup_contMDiff hp γ
  contMDiff_invFun := by
    change ContMDiff I I n (fun x : M => γ⁻¹ • x)
    exact coveringDeckGroup_contMDiff hp γ⁻¹

@[simp] theorem coveringDeckGroupDiffeomorph_apply
    {p : M → N} (hp : IsLocalDiffeomorph I J n p)
    (γ : coveringDeckGroup p) (x : M) :
    coveringDeckGroupDiffeomorph hp γ x = γ • x :=
  rfl

@[simp] theorem coveringDeckGroupDiffeomorph_symm_apply
    {p : M → N} (hp : IsLocalDiffeomorph I J n p)
    (γ : coveringDeckGroup p) (x : M) :
    (coveringDeckGroupDiffeomorph hp γ).symm x = γ⁻¹ • x :=
  rfl

end DifferentialGeometry
