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

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

theorem cylinderAntipodal_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderAntipodal x = (-x.1, x.2) := rfl

theorem cylinderDiagonal_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderDiagonal x = (-x.1, -x.2) := rfl

theorem cylinderAntipodalGroupGenerator_smul
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    @SMul.smul cylinderAntipodalGroup
        (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
        cylinderAntipodalGroupMulAction.toSMul
        cylinderAntipodalGroupGenerator x =
      cylinderAntipodalDiffeomorph x :=
  rfl

theorem cylinderDiagonalGroupGenerator_smul
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    @SMul.smul cylinderDiagonalGroup
        (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
        cylinderDiagonalGroupMulAction.toSMul
        cylinderDiagonalGroupGenerator x =
      cylinderDiagonalDiffeomorph x :=
  rfl

theorem cylinderAntipodalQuotientMap_isQuotientCoveringMap :
    IsQuotientCoveringMap cylinderAntipodalQuotientMap
      cylinderAntipodalGroup := by
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem cylinderDiagonalQuotientMap_isQuotientCoveringMap :
    IsQuotientCoveringMap cylinderDiagonalQuotientMap
      cylinderDiagonalGroup := by
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem cylinderAntipodalQuotientMap_isCoveringMap :
    IsCoveringMap cylinderAntipodalQuotientMap :=
  cylinderAntipodalQuotientMap_isQuotientCoveringMap.isCoveringMap

theorem cylinderDiagonalQuotientMap_isCoveringMap :
    IsCoveringMap cylinderDiagonalQuotientMap :=
  cylinderDiagonalQuotientMap_isQuotientCoveringMap.isCoveringMap

theorem cylinderAntipodalQuotientMap_isLocalDiffeomorph :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(Real, Real))
      ((𝓡 2).prod 𝓘(Real, Real)) ∞ cylinderAntipodalQuotientMap := by
  exact MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
    ((𝓡 2).prod 𝓘(Real, Real))

theorem cylinderDiagonalQuotientMap_isLocalDiffeomorph :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(Real, Real))
      ((𝓡 2).prod 𝓘(Real, Real)) ∞ cylinderDiagonalQuotientMap := by
  exact MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
    ((𝓡 2).prod 𝓘(Real, Real))

theorem cylinderAntipodalQuotientMap_surjective :
    Function.Surjective cylinderAntipodalQuotientMap :=
  cylinderAntipodalQuotientMap_isQuotientCoveringMap.surjective

theorem cylinderDiagonalQuotientMap_surjective :
    Function.Surjective cylinderDiagonalQuotientMap :=
  cylinderDiagonalQuotientMap_isQuotientCoveringMap.surjective

theorem cylinderAntipodalQuotientMap_eq_iff_mem_orbit
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real} :
    cylinderAntipodalQuotientMap x = cylinderAntipodalQuotientMap y ↔
      x ∈ MulAction.orbit cylinderAntipodalGroup y :=
  cylinderAntipodalQuotientMap_isQuotientCoveringMap.apply_eq_iff_mem_orbit

theorem cylinderDiagonalQuotientMap_eq_iff_mem_orbit
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real} :
    cylinderDiagonalQuotientMap x = cylinderDiagonalQuotientMap y ↔
      x ∈ MulAction.orbit cylinderDiagonalGroup y :=
  cylinderDiagonalQuotientMap_isQuotientCoveringMap.apply_eq_iff_mem_orbit

theorem cylinderAntipodalQuotientMap_eq_iff
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real} :
    cylinderAntipodalQuotientMap x = cylinderAntipodalQuotientMap y ↔
      x = y ∨ x = cylinderAntipodalDiffeomorph y := by
  rw [cylinderAntipodalQuotientMap_eq_iff_mem_orbit]
  constructor
  · rintro ⟨psi, rfl⟩
    rcases cylinderAntipodalGroup_eq_one_or_generator psi with h | h
    · left
      change psi.1 y = y
      rw [h]
      rfl
    · right
      change psi.1 y = cylinderAntipodalDiffeomorph y
      rw [h]
      rfl
  · rintro (rfl | h)
    · exact MulAction.mem_orbit_self _
    · rw [h]
      refine ⟨cylinderAntipodalGroupGenerator, ?_⟩
      exact cylinderAntipodalGroupGenerator_smul y

theorem cylinderDiagonalQuotientMap_eq_iff
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real} :
    cylinderDiagonalQuotientMap x = cylinderDiagonalQuotientMap y ↔
      x = y ∨ x = cylinderDiagonalDiffeomorph y := by
  rw [cylinderDiagonalQuotientMap_eq_iff_mem_orbit]
  constructor
  · rintro ⟨psi, rfl⟩
    rcases cylinderDiagonalGroup_eq_one_or_generator psi with h | h
    · left
      change psi.1 y = y
      rw [h]
      rfl
    · right
      change psi.1 y = cylinderDiagonalDiffeomorph y
      rw [h]
      rfl
  · rintro (rfl | h)
    · exact MulAction.mem_orbit_self _
    · rw [h]
      refine ⟨cylinderDiagonalGroupGenerator, ?_⟩
      exact cylinderDiagonalGroupGenerator_smul y

theorem cylinderAntipodalQuotientMap_lift_unique {Y : Type*}
    (F : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → Y)
    (hinvariant : ∀ psi : cylinderAntipodalGroup, ∀ x, F (psi.1 x) = F x) :
    ∃! Fbar : CylinderAntipodalQuotient → Y,
      Fbar ∘ cylinderAntipodalQuotientMap = F := by
  let Fbar : CylinderAntipodalQuotient → Y :=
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
    (hinvariant : ∀ psi : cylinderDiagonalGroup, ∀ x, F (psi.1 x) = F x) :
    ∃! Fbar : CylinderDiagonalQuotient → Y,
      Fbar ∘ cylinderDiagonalQuotientMap = F := by
  let Fbar : CylinderDiagonalQuotient → Y :=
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

end DifferentialGeometry.Geometry

end
