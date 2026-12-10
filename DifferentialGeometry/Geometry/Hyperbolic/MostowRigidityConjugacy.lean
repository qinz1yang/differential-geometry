module

public import DifferentialGeometry.Geometry.Hyperbolic.Rigidity.MostowPrasad

public section

set_option autoImplicit false

open MeasureTheory DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal

theorem mostow_rigidity_conjugacy_three (Γ Λ : Subgroup (PO 3 1))
    (disc_Γ : IsDiscrete (SetLike.coe Γ)) (disc_Λ : IsDiscrete (SetLike.coe Λ))
    [HasFundamentalDomain Γ (PO 3 1)] [HasFundamentalDomain Λ (PO 3 1)]
    (covol_Γ : covolume Γ (PO 3 1) ≠ ⊤) (covol_Λ : covolume Λ (PO 3 1) ≠ ⊤)
    (f : Γ ≃* Λ) :
    ∃ g : PO 3 1, Λ = Subgroup.map (MulAut.conj g).toMonoidHom Γ :=
  DifferentialGeometry.Geometry.Hyperbolic.Rigidity.mostow_rigidity_conjugacy 3 le_rfl Γ Λ disc_Γ disc_Λ covol_Γ covol_Λ f
