module

public import DifferentialGeometry.Topology.VectorBundle.ProjectiveSpace.Tautological
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient
public import DifferentialGeometry.Topology.Covering.NonSimplyConnectedQuotient

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open Filter Topology

namespace DifferentialGeometry.Geometry

private instance euclideanThreeFinrankFact :
    Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) := ⟨by simp⟩

private theorem antipodalDiagonal_euclideanSpace_eq_cylinderDiagonal :
    antipodalDiagonal (EuclideanSpace Real (Fin 3)) =
      cylinderDiagonalDiffeomorph.toEquiv := by
  apply Equiv.ext
  intro x
  rw [Diffeomorph.coe_toEquiv, cylinderDiagonalDiffeomorph_apply]
  rfl

private noncomputable def cylinderDiagonalQuotientHomeomorphAntipodal :
    CylinderDiagonalQuotient ≃ₜ
      Quotient (MulAction.orbitRel
        (Subgroup.zpowers (antipodalDiagonal (EuclideanSpace Real (Fin 3))))
        (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)) :=
  Homeomorph.Quotient.congrRight (by
    intro x y
    have hcyl : MulAction.orbitRel cylinderDiagonalGroup
        (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) x y ↔
        x = y ∨ x = cylinderDiagonalDiffeomorph y := by
      rw [MulAction.orbitRel_apply, ← cylinderDiagonalQuotientMap_eq_iff_mem_orbit,
        cylinderDiagonalQuotientMap_eq_iff]
    have hgen := antipodalDiagonalGroup_orbitRel_iff
      (EuclideanSpace Real (Fin 3)) x y
    rw [hcyl, hgen]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · right
        rw [h, cylinderDiagonalDiffeomorph_apply, cylinderDiagonal_apply]
        rfl
    · rintro (rfl | h)
      · exact Or.inl rfl
      · right
        rw [h]
        rw [antipodalDiagonal_euclideanSpace_eq_cylinderDiagonal]
        rfl)

private theorem cylinderDiagonalQuotientHomeomorphAntipodal_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderDiagonalQuotientHomeomorphAntipodal (cylinderDiagonalQuotientMap x) =
      Quotient.mk'' x := by
  rfl

private noncomputable def cylinderDiagonalTautologicalGeneralHomeomorph :
    CylinderDiagonalQuotient ≃ₜ
      RealProjectiveTautologicalSpace (EuclideanSpace Real (Fin 3)) :=
  (cylinderDiagonalQuotientHomeomorphAntipodal.trans
    (realProjectiveTautologicalQuotientHomeomorph
      (A := EuclideanSpace Real (Fin 3)))).trans
    realProjectiveTautologicalTotalSpaceHomeomorph

def cylinderDiagonalToTautological :
    CylinderDiagonalQuotient → RealProjectiveTautologicalSpace (EuclideanSpace Real (Fin 3)) :=
  Quotient.lift realProjectiveTautologicalQuotientMap (by
    intro x y hxy
    have hq : cylinderDiagonalQuotientMap x = cylinderDiagonalQuotientMap y := Quotient.sound hxy
    apply realProjectiveTautologicalQuotientMap_eq_iff.mpr
    exact cylinderDiagonalQuotientMap_eq_iff.mp hq)

private theorem cylinderDiagonalToTautological_eq_general :
    cylinderDiagonalToTautological = cylinderDiagonalTautologicalGeneralHomeomorph := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    change realProjectiveTautologicalQuotientMap x =
      cylinderDiagonalTautologicalGeneralHomeomorph (cylinderDiagonalQuotientMap x)
    rw [cylinderDiagonalTautologicalGeneralHomeomorph, Homeomorph.trans_apply,
      Homeomorph.trans_apply, cylinderDiagonalQuotientHomeomorphAntipodal_apply,
      realProjectiveTautologicalQuotientHomeomorph_mk, Homeomorph.apply_symm_apply]

theorem cylinderDiagonalToTautological_bijective :
    Function.Bijective cylinderDiagonalToTautological := by
  rw [cylinderDiagonalToTautological_eq_general]
  exact cylinderDiagonalTautologicalGeneralHomeomorph.bijective

def cylinderDiagonalTautologicalEquiv :
    CylinderDiagonalQuotient ≃ RealProjectiveTautologicalSpace (EuclideanSpace Real (Fin 3)) :=
  Equiv.ofBijective cylinderDiagonalToTautological cylinderDiagonalToTautological_bijective

private theorem cylinderDiagonalTautologicalEquiv_eq_general :
    cylinderDiagonalTautologicalEquiv =
      cylinderDiagonalTautologicalGeneralHomeomorph.toEquiv := by
  apply Equiv.ext
  intro q
  exact congrFun cylinderDiagonalToTautological_eq_general q

theorem cylinderDiagonalToTautological_continuous :
    Continuous cylinderDiagonalToTautological := by
  rw [cylinderDiagonalToTautological_eq_general]
  exact cylinderDiagonalTautologicalGeneralHomeomorph.continuous

theorem cylinderDiagonalTautologicalEquiv_symm_continuous :
    Continuous cylinderDiagonalTautologicalEquiv.symm := by
  rw [cylinderDiagonalTautologicalEquiv_eq_general]
  exact cylinderDiagonalTautologicalGeneralHomeomorph.continuous_invFun

noncomputable def cylinderDiagonalQuotientTautologicalHomeomorph :
    CylinderDiagonalQuotient ≃ₜ RealProjectiveTautologicalSpace (EuclideanSpace Real (Fin 3)) where
  toEquiv := cylinderDiagonalTautologicalEquiv
  continuous_toFun := cylinderDiagonalToTautological_continuous
  continuous_invFun := cylinderDiagonalTautologicalEquiv_symm_continuous

@[simp] theorem cylinderDiagonalQuotientTautologicalHomeomorph_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderDiagonalQuotientTautologicalHomeomorph (cylinderDiagonalQuotientMap x) =
      realProjectiveTautologicalQuotientMap x := rfl

noncomputable def cylinderDiagonalQuotientTautologicalTotalSpaceHomeomorph :
    CylinderDiagonalQuotient ≃ₜ
      Bundle.TotalSpace Real (RealProjectiveTautologicalFiber (A := EuclideanSpace Real (Fin 3))) :=
  cylinderDiagonalQuotientTautologicalHomeomorph.trans realProjectiveTautologicalTotalSpaceHomeomorph.symm

@[simp] theorem cylinderDiagonalQuotientTautologicalTotalSpaceHomeomorph_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderDiagonalQuotientTautologicalTotalSpaceHomeomorph (cylinderDiagonalQuotientMap x) =
      ⟨realProjectivePlaneQuotientMap x.1,
        ⟨x.2 • (x.1 : EuclideanSpace Real (Fin 3)), Submodule.mem_span_singleton.mpr ⟨x.2, rfl⟩⟩⟩ := rfl

end DifferentialGeometry.Geometry
