module

public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismAxisSign
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismActions

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.QuaternionPrism
open DifferentialGeometry.Geometry.QuaternionPrismAxisSign

namespace DifferentialGeometry.Geometry.QuaternionPrismQuotientAction

local notation "UQ" => unitary (Quaternion ℝ)

def prismQuotientGroupMap (n : ℕ) [NeZero n] :
    QuaternionGroup n →* (spaceForm n).group := by
  let H : Subgroup UQ := (hom n).range
  letI : Finite H := inferInstance
  exact (quaternionLeftSpaceFormEquiv H).toMonoidHom.comp
    (hom n).rangeRestrict

theorem prismQuotientGroupMap_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (prismQuotientGroupMap n) := by
  let H : Subgroup UQ := (hom n).range
  have : Finite H := inferInstance
  intro γ
  obtain ⟨h, hh⟩ := (quaternionLeftSpaceFormEquiv H).surjective γ
  obtain ⟨q, hq⟩ := (hom n).rangeRestrict_surjective h
  refine ⟨q, ?_⟩
  change (quaternionLeftSpaceFormEquiv H) ((hom n).rangeRestrict q) = γ
  rw [hq, hh]

theorem prismQuotientGroupMap_action (n : ℕ) [NeZero n]
    (q : QuaternionGroup n) :
    (prismQuotientGroupMap n q).val = quaternionLeftHom (value n q) := rfl

end DifferentialGeometry.Geometry.QuaternionPrismQuotientAction
