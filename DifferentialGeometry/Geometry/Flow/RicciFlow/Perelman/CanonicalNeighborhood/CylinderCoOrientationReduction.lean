module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapChainCoOrientation
public import DifferentialGeometry.Geometry.Neck.CylinderCoOrientation

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

section FiberPreserving

theorem cylinderIdentity_fiberPreserving : CylinderFiberPreserving Geometry.Neck.cylinderIdentity := fun _ _ => rfl

theorem cylinderAxialShift_fiberPreserving (c : ℝ) :
    CylinderFiberPreserving (cylinderAxialShift c) :=
  (Geometry.Neck.cylinderAxialShift_cooriented c).1

end FiberPreserving

section Distinctness

theorem cylinderAxialShift_ne_cylinderAxialShift {c d : ℝ} (hcd : c ≠ d) :
    cylinderAxialShift c ≠ cylinderAxialShift d := by
  intro h
  have hfun : (cylinderAxialShift c : Cylinder → Cylinder) =
      (cylinderAxialShift d : Cylinder → Cylinder) :=
    congrArg (fun Φ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞ => (Φ : Cylinder → Cylinder)) h
  obtain ⟨y⟩ : Nonempty Cylinder :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp [Sphere]⟩, 0)⟩
  have hy := congrFun hfun y
  have h2 : y.2 + c = y.2 + d := by
    have := congrArg Prod.snd hy
    simpa [cylinderAxialShift] using this
  exact hcd (by linarith)

theorem cylinderIdentity_ne_cylinderAxialShift {c : ℝ} (hc : c ≠ 0) :
    (Geometry.Neck.cylinderIdentity : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞) ≠ cylinderAxialShift c := by
  intro h
  have hfun : (Geometry.Neck.cylinderIdentity : Cylinder → Cylinder) =
      (cylinderAxialShift c : Cylinder → Cylinder) :=
    congrArg (fun Φ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞ => (Φ : Cylinder → Cylinder)) h
  obtain ⟨y⟩ : Nonempty Cylinder :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp [Sphere]⟩, 0)⟩
  have hy := congrFun hfun y
  have h2 : y.2 + c = y.2 := by
    have := congrArg Prod.snd hy
    simpa [Geometry.Neck.cylinderIdentity, cylinderAxialShift] using this
  exact hc (by linarith)

theorem cylinderAxialShift_trans_cooriented (c d : ℝ) :
    CylinderCoOriented ((cylinderAxialShift c).trans (cylinderAxialShift d)) :=
  (Geometry.Neck.cylinderAxialShift_cooriented c).trans (Geometry.Neck.cylinderAxialShift_cooriented d)

end Distinctness

end DifferentialGeometry.Geometry.Neck
