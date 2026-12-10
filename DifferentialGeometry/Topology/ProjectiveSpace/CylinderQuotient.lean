module

public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.Defs
import all DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import DifferentialGeometry.Topology.Manifold.Quotient
public import DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ProjectiveSpace

theorem cylinderAntipodal_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    CylinderQuotient.cylinderAntipodal x = (-x.1, x.2) := rfl

theorem cylinderDiagonal_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    CylinderQuotient.cylinderDiagonal x = (-x.1, -x.2) := rfl

theorem cylinderAntipodalGroupGenerator_smul
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    @SMul.smul CylinderQuotient.cylinderAntipodalGroup
        (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
        CylinderQuotient.cylinderAntipodalGroupMulAction.toSMul
        CylinderQuotient.cylinderAntipodalGroupGenerator x =
      CylinderQuotient.cylinderAntipodalDiffeomorph x :=
  rfl

theorem cylinderDiagonalGroupGenerator_smul
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    @SMul.smul CylinderQuotient.cylinderDiagonalGroup
        (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
        CylinderQuotient.cylinderDiagonalGroupMulAction.toSMul
        CylinderQuotient.cylinderDiagonalGroupGenerator x =
      CylinderQuotient.cylinderDiagonalDiffeomorph x :=
  rfl

theorem cylinderAntipodalQuotientMap_isQuotientCoveringMap :
    IsQuotientCoveringMap CylinderQuotient.cylinderAntipodalQuotientMap
      CylinderQuotient.cylinderAntipodalGroup := by
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem cylinderDiagonalQuotientMap_isQuotientCoveringMap :
    IsQuotientCoveringMap CylinderQuotient.cylinderDiagonalQuotientMap
      CylinderQuotient.cylinderDiagonalGroup := by
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem cylinderAntipodalQuotientMap_isCoveringMap :
    IsCoveringMap CylinderQuotient.cylinderAntipodalQuotientMap :=
  cylinderAntipodalQuotientMap_isQuotientCoveringMap.isCoveringMap

theorem cylinderDiagonalQuotientMap_isCoveringMap :
    IsCoveringMap CylinderQuotient.cylinderDiagonalQuotientMap :=
  cylinderDiagonalQuotientMap_isQuotientCoveringMap.isCoveringMap

theorem cylinderAntipodalQuotientMap_isLocalDiffeomorph :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(Real, Real))
      ((𝓡 2).prod 𝓘(Real, Real)) ∞ CylinderQuotient.cylinderAntipodalQuotientMap := by
  exact MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
    ((𝓡 2).prod 𝓘(Real, Real))

theorem cylinderDiagonalQuotientMap_isLocalDiffeomorph :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(Real, Real))
      ((𝓡 2).prod 𝓘(Real, Real)) ∞ CylinderQuotient.cylinderDiagonalQuotientMap := by
  exact MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
    ((𝓡 2).prod 𝓘(Real, Real))

theorem cylinderAntipodalQuotientMap_surjective :
    Function.Surjective CylinderQuotient.cylinderAntipodalQuotientMap :=
  cylinderAntipodalQuotientMap_isQuotientCoveringMap.surjective

theorem cylinderDiagonalQuotientMap_surjective :
    Function.Surjective CylinderQuotient.cylinderDiagonalQuotientMap :=
  cylinderDiagonalQuotientMap_isQuotientCoveringMap.surjective

theorem cylinderAntipodalQuotientMap_eq_iff_mem_orbit
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real} :
    CylinderQuotient.cylinderAntipodalQuotientMap x = CylinderQuotient.cylinderAntipodalQuotientMap y ↔
      x ∈ MulAction.orbit CylinderQuotient.cylinderAntipodalGroup y :=
  cylinderAntipodalQuotientMap_isQuotientCoveringMap.apply_eq_iff_mem_orbit

theorem cylinderDiagonalQuotientMap_eq_iff_mem_orbit
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real} :
    CylinderQuotient.cylinderDiagonalQuotientMap x = CylinderQuotient.cylinderDiagonalQuotientMap y ↔
      x ∈ MulAction.orbit CylinderQuotient.cylinderDiagonalGroup y :=
  cylinderDiagonalQuotientMap_isQuotientCoveringMap.apply_eq_iff_mem_orbit

theorem cylinderAntipodalQuotientMap_eq_iff
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real} :
    CylinderQuotient.cylinderAntipodalQuotientMap x = CylinderQuotient.cylinderAntipodalQuotientMap y ↔
      x = y ∨ x = CylinderQuotient.cylinderAntipodalDiffeomorph y := by
  rw [cylinderAntipodalQuotientMap_eq_iff_mem_orbit]
  constructor
  · rintro ⟨psi, rfl⟩
    rcases CylinderQuotient.cylinderAntipodalGroup_eq_one_or_generator psi with h | h
    · left
      change psi.1 y = y
      rw [h]
      rfl
    · right
      change psi.1 y = CylinderQuotient.cylinderAntipodalDiffeomorph y
      rw [h]
      rfl
  · rintro (rfl | h)
    · exact MulAction.mem_orbit_self _
    · rw [h]
      refine ⟨CylinderQuotient.cylinderAntipodalGroupGenerator, ?_⟩
      exact cylinderAntipodalGroupGenerator_smul y

theorem cylinderDiagonalQuotientMap_eq_iff
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real} :
    CylinderQuotient.cylinderDiagonalQuotientMap x = CylinderQuotient.cylinderDiagonalQuotientMap y ↔
      x = y ∨ x = CylinderQuotient.cylinderDiagonalDiffeomorph y := by
  rw [cylinderDiagonalQuotientMap_eq_iff_mem_orbit]
  constructor
  · rintro ⟨psi, rfl⟩
    rcases CylinderQuotient.cylinderDiagonalGroup_eq_one_or_generator psi with h | h
    · left
      change psi.1 y = y
      rw [h]
      rfl
    · right
      change psi.1 y = CylinderQuotient.cylinderDiagonalDiffeomorph y
      rw [h]
      rfl
  · rintro (rfl | h)
    · exact MulAction.mem_orbit_self _
    · rw [h]
      refine ⟨CylinderQuotient.cylinderDiagonalGroupGenerator, ?_⟩
      exact cylinderDiagonalGroupGenerator_smul y

theorem cylinderAntipodalQuotientMap_lift_unique {Y : Type*}
    (F : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → Y)
    (hinvariant : ∀ psi : CylinderQuotient.cylinderAntipodalGroup, ∀ x, F (psi.1 x) = F x) :
    ∃! Fbar : CylinderQuotient.CylinderAntipodalQuotient → Y,
      Fbar ∘ CylinderQuotient.cylinderAntipodalQuotientMap = F := by
  let Fbar : CylinderQuotient.CylinderAntipodalQuotient → Y :=
    Quotient.lift F (by
      intro x y hxy
      rcases hxy with ⟨psi, rfl⟩
      exact hinvariant psi y)
  refine ⟨Fbar, ?_, ?_⟩
  · funext x
    rfl
  · intro G hG
    funext q
    induction q using Quotient.inductionOn with
    | _ x => exact congrFun hG x

theorem cylinderDiagonalQuotientMap_lift_unique {Y : Type*}
    (F : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → Y)
    (hinvariant : ∀ psi : CylinderQuotient.cylinderDiagonalGroup, ∀ x, F (psi.1 x) = F x) :
    ∃! Fbar : CylinderQuotient.CylinderDiagonalQuotient → Y,
      Fbar ∘ CylinderQuotient.cylinderDiagonalQuotientMap = F := by
  let Fbar : CylinderQuotient.CylinderDiagonalQuotient → Y :=
    Quotient.lift F (by
      intro x y hxy
      rcases hxy with ⟨psi, rfl⟩
      exact hinvariant psi y)
  refine ⟨Fbar, ?_, ?_⟩
  · funext x
    rfl
  · intro G hG
    funext q
    induction q using Quotient.inductionOn with
    | _ x => exact congrFun hG x

end DifferentialGeometry.Topology.ProjectiveSpace

end
