module

public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient
public import DifferentialGeometry.Topology.Quotient.OpenMap

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology.ProjectiveSpace

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Cylinder" => SphereTwo × ℝ

abbrev cylinderDiagonalSetoid : Setoid Cylinder :=
  MulAction.orbitRel CylinderQuotient.cylinderDiagonalGroup Cylinder

abbrev CylinderDiagonalQuotient := CylinderQuotient.CylinderDiagonalQuotient

namespace CylinderDiagonalQuotient

def proj : Cylinder → CylinderDiagonalQuotient := CylinderQuotient.cylinderDiagonalQuotientMap

theorem proj_eq_iff (p q : Cylinder) : proj p = proj q ↔ q = p ∨ q = (-p.1, -p.2) := by
  change CylinderQuotient.cylinderDiagonalQuotientMap p = CylinderQuotient.cylinderDiagonalQuotientMap q ↔ _
  rw [eq_comm, ProjectiveSpace.cylinderDiagonalQuotientMap_eq_iff]
  rfl

theorem continuous_proj : Continuous proj :=
  ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff.continuous

theorem surjective_proj : Function.Surjective proj :=
  ProjectiveSpace.cylinderDiagonalQuotientMap_surjective

theorem isOpenMap_proj : IsOpenMap proj :=
  ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph.isOpenMap

theorem exists_homeomorph {M : Type*} [TopologicalSpace M]
    (pi : Cylinder → M) (hcontinuous : Continuous pi) (hopen : IsOpenMap pi)
    (hsurjective : Function.Surjective pi)
    (hfibres : ∀ p q : Cylinder, pi p = pi q ↔ q = p ∨ q = (-p.1, -p.2)) :
    ∃ d : CylinderDiagonalQuotient ≃ₜ M, ∀ p : Cylinder, d (proj p) = pi p := by
  obtain ⟨e, he⟩ :=
    DifferentialGeometry.Topology.exists_homeomorph_quotient_of_isOpenMap_sameFibers
      cylinderDiagonalSetoid pi hcontinuous hopen hsurjective (by
        intro p q
        have hproj : cylinderDiagonalSetoid p q ↔ proj p = proj q :=
          ⟨Quotient.sound, Quotient.exact⟩
        exact (hfibres p q).trans ((proj_eq_iff p q).symm.trans hproj.symm))
  exact ⟨e, he⟩

end CylinderDiagonalQuotient

end DifferentialGeometry.Topology.ProjectiveSpace

end
