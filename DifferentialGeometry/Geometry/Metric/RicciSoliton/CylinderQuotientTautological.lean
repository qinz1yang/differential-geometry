module

public import DifferentialGeometry.Topology.ProjectiveSpace.Tautological
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient
public import DifferentialGeometry.Topology.Covering.NonSimplyConnectedQuotient

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open Filter Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

private theorem antipodalDiagonal_euclideanSpace_eq_cylinderDiagonal :
    antipodalDiagonal (EuclideanSpace Real (Fin 3)) =
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toEquiv := by
  apply Equiv.ext
  intro x
  rw [Diffeomorph.coe_toEquiv, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply]
  rfl

private noncomputable def cylinderDiagonalQuotientHomeomorphAntipodal :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₜ
      Quotient (MulAction.orbitRel
        (Subgroup.zpowers (antipodalDiagonal (EuclideanSpace Real (Fin 3))))
        (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)) :=
  Homeomorph.Quotient.congrRight (by
    intro x y
    have hcyl : MulAction.orbitRel DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup
        (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) x y ↔
        x = y ∨ x = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph y := by
      rw [MulAction.orbitRel_apply, ← DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_eq_iff_mem_orbit,
        DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_eq_iff]
    have hgen := antipodalDiagonalGroup_orbitRel_iff
      (EuclideanSpace Real (Fin 3)) x y
    rw [hcyl, hgen]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · right
        rw [h, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply, DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonal_apply]
        rfl
    · rintro (rfl | h)
      · exact Or.inl rfl
      · right
        rw [h]
        rw [antipodalDiagonal_euclideanSpace_eq_cylinderDiagonal]
        rfl)

private theorem cylinderDiagonalQuotientHomeomorphAntipodal_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderDiagonalQuotientHomeomorphAntipodal (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x) =
      Quotient.mk'' x := by
  rfl

private noncomputable def cylinderDiagonalTautologicalGeneralHomeomorph :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₜ
      RealProjectiveTautologicalSpace (EuclideanSpace Real (Fin 3)) :=
  (cylinderDiagonalQuotientHomeomorphAntipodal.trans
    (realProjectiveTautologicalQuotientHomeomorph
      (A := EuclideanSpace Real (Fin 3)))).trans
    realProjectiveTautologicalTotalSpaceHomeomorph

def cylinderDiagonalToTautological :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient → RealProjectiveTautologicalSpace (EuclideanSpace Real (Fin 3)) :=
  Quotient.lift realProjectiveTautologicalQuotientMap (by
    intro x y hxy
    have hq : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap y := Quotient.sound hxy
    apply realProjectiveTautologicalQuotientMap_eq_iff.mpr
    exact DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_eq_iff.mp hq)

private theorem cylinderDiagonalToTautological_eq_general :
    cylinderDiagonalToTautological = cylinderDiagonalTautologicalGeneralHomeomorph := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    change realProjectiveTautologicalQuotientMap x =
      cylinderDiagonalTautologicalGeneralHomeomorph (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x)
    rw [cylinderDiagonalTautologicalGeneralHomeomorph, Homeomorph.trans_apply,
      Homeomorph.trans_apply, cylinderDiagonalQuotientHomeomorphAntipodal_apply,
      realProjectiveTautologicalQuotientHomeomorph_mk, Homeomorph.apply_symm_apply]

def cylinderDiagonalTautologicalEquiv :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ RealProjectiveTautologicalSpace (EuclideanSpace Real (Fin 3)) :=
  Equiv.ofBijective cylinderDiagonalToTautological (by
    rw [cylinderDiagonalToTautological_eq_general]
    exact cylinderDiagonalTautologicalGeneralHomeomorph.bijective)

private theorem cylinderDiagonalTautologicalEquiv_eq_general :
    cylinderDiagonalTautologicalEquiv =
      cylinderDiagonalTautologicalGeneralHomeomorph.toEquiv := by
  apply Equiv.ext
  intro q
  exact congrFun cylinderDiagonalToTautological_eq_general q

noncomputable def cylinderDiagonalQuotientTautologicalHomeomorph :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₜ RealProjectiveTautologicalSpace (EuclideanSpace Real (Fin 3)) where
  toEquiv := cylinderDiagonalTautologicalEquiv
  continuous_toFun := by
    change Continuous cylinderDiagonalToTautological
    rw [cylinderDiagonalToTautological_eq_general]
    exact cylinderDiagonalTautologicalGeneralHomeomorph.continuous
  continuous_invFun := by
    change Continuous cylinderDiagonalTautologicalEquiv.symm
    rw [cylinderDiagonalTautologicalEquiv_eq_general]
    exact cylinderDiagonalTautologicalGeneralHomeomorph.continuous_invFun

@[simp] theorem cylinderDiagonalQuotientTautologicalHomeomorph_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderDiagonalQuotientTautologicalHomeomorph (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x) =
      realProjectiveTautologicalQuotientMap x := rfl

noncomputable def cylinderDiagonalQuotientTautologicalTotalSpaceHomeomorph :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₜ
      Bundle.TotalSpace Real (RealProjectiveTautologicalFiber (A := EuclideanSpace Real (Fin 3))) :=
  cylinderDiagonalQuotientTautologicalHomeomorph.trans realProjectiveTautologicalTotalSpaceHomeomorph.symm

@[simp] theorem cylinderDiagonalQuotientTautologicalTotalSpaceHomeomorph_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderDiagonalQuotientTautologicalTotalSpaceHomeomorph (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x) =
      ⟨realProjectivePlaneQuotientMap x.1,
        ⟨x.2 • (x.1 : EuclideanSpace Real (Fin 3)), Submodule.mem_span_singleton.mpr ⟨x.2, rfl⟩⟩⟩ := rfl

end DifferentialGeometry.Geometry
